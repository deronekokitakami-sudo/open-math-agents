import base64, itertools, json, math, os, sys, time, zlib
from fractions import Fraction
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np

# ---------------------------------------------------------------- rounding (README section 4)
# Model: IEEE binary64, round to nearest, gradual underflow (checked by check_arithmetic). For every operation fl(x op y) = (x op y)(1 + d) + e
# with |d| <= u, |e| <= 2^-1075, e = 0 for + and -. All rounding bounds below are computed by the program, as exact rationals (Fraction)
# that are rounded up to a double (ceil_float), or as doubles in which every operation is moved up by one unit (up).
UNIT = 65536
u = Fraction(1, 2 ** 53)                                  # unit roundoff
TINY = 2.0 ** -1000                                       # added once per primitive for all underflow terms (inner dimensions < 2^20)
INF = float("inf")


def ceil_float(x):
    """the smallest double >= the rational number x"""
    x = Fraction(x)
    f = float(x)                                          # correctly rounded
    if Fraction(f) < x:
        f = math.nextafter(f, INF)
    assert Fraction(f) >= x
    return f


def gamma(n):
    """gamma_n = n u / (1 - n u): |fl(sum of n-fold rounded terms) - exact| <= gamma_n * sum of |terms| (Higham, Lemma 3.1, Theorem 3.5)"""
    assert 0 <= n < 2 ** 20
    return n * u / (1 - n * u)


def up(x):
    """x = the result of ONE rounded operation on exact operands; the next double above it is >= the exact result"""
    return np.nextafter(x, INF)


def upper_sum(c, n):
    """c = computed sum of products of NONNEGATIVE doubles, at most n roundings per term (any order, fma allowed).
    Then c >= (1 - u)^n exact - n 2^-1075 (1 + u)^n, so exact <= (c + n 2^-1074) / (1 - u)^n <= the returned value."""
    assert n < 2 ** 20
    return up(up(c + n * 2.0 ** -1074) * ceil_float(1 / (1 - u) ** n))


def check_arithmetic():
    """the arithmetic model of the rounding bounds: binary64, round to nearest (ties to even), gradual underflow, also in BLAS"""
    assert np.finfo(np.float64).eps == 2.0 ** -52 and np.dtype(np.float64).itemsize == 8
    one = np.float64(1.0)
    assert one + 2.0 ** -53 == 1 and one + 3 * 2.0 ** -54 == 1 + 2.0 ** -52     # nearest: not up, not down, not toward zero
    assert one - 2.0 ** -54 == 1 and one - 3 * 2.0 ** -55 == 1 - 2.0 ** -53
    assert np.float64(2.0 ** -1022) * 0.25 == 2.0 ** -1024 > 0                    # no flush to zero
    assert np.float64(2.0 ** -1074) * 2 == 2.0 ** -1073 and np.float64(2.0 ** -1074) + 2.0 ** -1074 == 2.0 ** -1073   # subnormal inputs kept
    a, b = np.full((64, 64), 2.0 ** -1022), np.full((64, 64), 2.0 ** -12)
    assert (a @ b == 2.0 ** -1028).all() and (np.matmul(a[None], b[None]) == 2.0 ** -1028).all()   # BLAS: no flush to zero
    c = np.zeros((64, 64)); c[:, 0], c[:, 1] = 1.0, 3 * 2.0 ** -54
    d = np.zeros((64, 64)); d[0], d[1] = 1.0, 1.0
    assert (c @ d == 1 + 2.0 ** -52).all() and (np.matmul(c[None], d[None]) == 1 + 2.0 ** -52).all()   # BLAS: round to nearest
    e = np.array([1.0, -1.0, 2.0 ** -1074])
    assert (up(e) > e).all() and up(np.float64(0.0)) == 2.0 ** -1074


MASK = np.arange(65536)                                   # a set of sites of a 4x4 layer; site x + 4 y = bit x + 4 y
NEAR = [sum(1 << j for j in range(16) if abs(i % 4 - j % 4) + abs(i // 4 - j // 4) == 1) for i in range(16)]
SIZE = sum(MASK >> i & 1 for i in range(16))
SIDE = [[0, 1, 2, 3], [3, 7, 11, 15], [12, 13, 14, 15], [0, 4, 8, 12]]      # the sites of a layer along the side exits 1..4
ROW = np.array([sum((MASK >> i & 1) << k for k, i in enumerate(s)) for s in SIDE])
REV = np.array([int(format(r, "04b")[::-1], 2) for r in range(16)])
CLASS = np.unique(np.minimum(np.arange(16), REV))         # rows up to reversal: 10 classes
LAYERS = [MASK >> 4 * h & 15 for h in range(4)]           # the rows of a side trace, layer by layer
REFUSED = np.isin(MASK, [0, 1, 8, 9])                     # side traces that are not accepted: nothing, or corners of the first layer
STATES = np.array(list(itertools.product(range(3), repeat=5)))              # 0 closed, 1 open, 2 active


# ---------------------------------------------------------------- symmetries of the square
def symmetries():
    maps, sides = [], []
    for flip in range(2):
        for turn in range(4):
            image = []
            for i in range(16):
                x, y = i % 4, i // 4
                if flip:
                    x = 3 - x
                for _ in range(turn):
                    x, y = 3 - y, x
                image.append(x + 4 * y)
            maps.append(sum((MASK >> i & 1) << image[i] for i in range(16)))
            sides.append([next(b for b in range(4) if {image[i] for i in SIDE[a]} == set(SIDE[b])) for a in range(4)])
    return np.array(maps), np.array(sides)


MAPS, SIDES = symmetries()
FIRST = MAPS.min(axis=0)
ORBITS = np.unique(FIRST)[1:]                             # one representative of each class of nonempty masks
CLASS_OF = np.searchsorted(ORBITS, FIRST)


def symmetric(e):
    """largest value over the 8 images of each mask (exact)"""
    return np.max([e[m] for m in MAPS], axis=0)


def label_orbits(n):
    """representatives of range(n)^4 under the action on the four sides; for each label: position of the representative, symmetry"""
    labels = np.array(list(itertools.product(range(n), repeat=4)))
    weight = n ** np.arange(3, -1, -1)
    images = []
    for s in SIDES:
        moved = np.empty_like(labels)
        moved[:, s] = labels
        images.append(moved @ weight)
    images = np.array(images)
    chosen = np.unique(images.min(axis=0))
    return labels, chosen, np.searchsorted(chosen, images.min(axis=0)), images.argmin(axis=0)


# ---------------------------------------------------------------- one layer: (T g)(I) = E g(R | I)
def layer_terms():
    ternary = np.array([sum(3 ** x for x in range(4) if m >> x & 1) for m in range(16)])
    around = np.zeros(65536, dtype=np.int64)
    for i in range(16):
        around |= np.where(MASK >> i & 1, NEAR[i], 0)
    source, sign, avoid, outside = [], [], [], []
    for r in range(65536):
        rest, subsets, near = r, [(0, 1)], int(around[r])
        while rest:
            part, new = 0, rest & -rest
            while new:
                part |= new
                grown = 0
                while new:
                    low = new & -new
                    grown |= NEAR[low.bit_length() - 1]
                    new ^= low
                new = grown & r & ~part
            subsets += [(a | part, -s) for a, s in subsets]
            rest &= ~part
        far = 65535 & ~(r | near)
        for a, s in subsets:
            source.append(r), sign.append(s), avoid.append(a), outside.append(far)
    source, sign, avoid, outside = (np.array(v, dtype=np.int64) for v in (source, sign, avoid, outside))
    code = [ternary[avoid >> 4 * y & 15] + 2 * ternary[outside >> 4 * y & 15] for y in range(4)]
    return source, sign, code, SIZE[around & ~MASK]


class Plan:
    """order of the summation: for every code of row 2 and every code of row 1 a full table (codes of row 0) x (codes of row 3)"""
    def __init__(self):
        source, sign, code, self.closed = layer_terms()
        slot, self.blocks, size = np.empty(len(source), dtype=np.int64), [], 0
        for c2 in np.unique(code[2]):
            in2 = np.flatnonzero(code[2] == c2)
            list3, parts = np.unique(code[3][in2]), []
            for c1 in np.unique(code[1][in2]):
                at = in2[code[1][in2] == c1]
                list0 = np.unique(code[0][at])
                slot[at] = size + np.searchsorted(list0, code[0][at]) * len(list3) + np.searchsorted(list3, code[3][at])
                parts.append((c1, list0, size, size + len(list0) * len(list3)))
                size += len(list0) * len(list3)
            self.blocks.append((c2, list3, parts))
        order = np.argsort(slot, kind="stable")
        self.source, self.sign, slot = source[order], sign[order], slot[order]
        start = np.flatnonzero(np.r_[True, slot[1:] != slot[:-1]])
        self.size = size
        repeats = np.diff(np.r_[start, len(slot)])
        # for every number m of terms per slot: the slots, and the positions of their terms as an array [slot, m]
        self.groups = []
        for m in np.unique(repeats):
            first, step = start[repeats == m], max(1, 8192 // m)
            for a in range(0, len(first), step):
                self.groups.append((slot[first[a:a + step]], first[a:a + step, None] + np.arange(m)))
        assert sum(at.size for _, at in self.groups) == len(slot)
        # roundings on the way of one term (README 4.1): 1 stored weight, 4 stored row factors, the sum of the terms of its slot
        # (inner dimension = number of terms of the slot), and the four matrix products with the row factors (largest inner dimensions)
        self.base = 5 + max(len(part[1]) for _, _, parts in self.blocks for part in parts) \
            + max(len(parts) for _, _, parts in self.blocks) + max(len(l3) for _, l3, _ in self.blocks) + len(self.blocks)
        self.depth = self.base + np.repeat(repeats, repeats)  # per term, in the order of self.source


class Layer:
    def __init__(self, plan, p):
        """p: a Fraction. Weights p^|R| (1-p)^|dR| and row factors (1-p)^k are the correctly rounded doubles of the exact numbers"""
        self.plan = plan
        size, closed = SIZE[plan.source], plan.closed[plan.source]
        pairs, inverse = np.unique(size * 17 + closed, return_inverse=True)
        inverse = inverse.ravel()
        exact = [p ** int(k // 17) * (1 - p) ** int(k % 17) for k in pairs]
        stored = np.array([float(x) for x in exact])
        assert all(abs(Fraction(s) - x) <= u * x for s, x in zip(stored, exact))
        weight = stored[inverse]
        # |T^ g - T g| <= sum_terms gamma_(depth of the term) w |g(R)| (row factors <= 1) + TINY <= kappa max|g| + TINY  (Higham, Lemma 3.1)
        kinds, counts = np.unique(inverse * 2 ** 20 + plan.depth, return_counts=True)
        assert plan.depth.max() < 2 ** 20
        self.kappa = ceil_float(sum(int(c) * exact[int(k) >> 20] * gamma(int(k) & 2 ** 20 - 1) for k, c in zip(kinds, counts)))
        signed = weight * plan.sign
        self.sums = [(slots, plan.source[at], signed[at][:, None, :]) for slots, at in plan.groups]
        factor = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(0)], [Fraction(1), 1 - p]]   # [code][site in I]
        row = np.empty((16, 81))
        for bits in range(16):
            for c in range(81):
                x = Fraction(1)
                for k in range(4):
                    x *= factor[c // 3 ** k % 3][bits >> k & 1]
                row[bits, c] = float(x)
                assert abs(Fraction(row[bits, c]) - x) <= u * x and row[bits, c] <= 1
        self.row = r = row
        self.steps = [([(r[:, l0].copy(), a, b) for _, l0, a, b in parts], r[:, [c1 for c1, *_ in parts]].copy(), r[:, l3].copy()) for _, l3, parts in plan.blocks]
        self.last = r[:, [c2 for c2, *_ in plan.blocks]].copy()

    def __call__(self, g, batch=32):
        """replaces the columns of g by their images"""
        plan = self.plan
        z, high = np.zeros((plan.size, batch)), np.empty((len(plan.blocks), 4096 * batch))
        for a in range(0, g.shape[1], batch):
            part = np.ascontiguousarray(g[:, a:a + batch])
            k = part.shape[1]
            if k < batch:
                z, high = np.zeros((plan.size, k)), np.empty((len(plan.blocks), 4096 * k))
            for slots, source, weight in self.sums:
                z[slots] = part[source[:, 0]] * weight[:, 0] if source.shape[1] == 1 else np.matmul(weight, part[source])[:, 0]
            for i, (parts, m1, m3) in enumerate(self.steps):
                n3 = m3.shape[1]
                low = np.empty((len(parts), 16 * n3 * k))
                for j, (m0, a0, b0) in enumerate(parts):
                    np.matmul(m0, z[a0:b0].reshape(m0.shape[1], -1), out=low[j].reshape(16, -1))
                both = (m1 @ low).reshape(256, n3, k)
                high[i] = np.matmul(m3, both).reshape(256, 16, k).transpose(1, 0, 2).ravel()        # [row 3, rows 1 and 0]
            g[:, a:a + batch] = (self.last @ high).reshape(16, 16, 256, k).transpose(1, 0, 2, 3).reshape(65536, k)
        return g

    def bound(self, g, e):
        """g: computed input (all columns), e: bound of its error at every mask (the same for all columns). The error of the computed
        T g is at most T e + kappa (max e + max|g|) + 2 TINY <= max(T^ e, 0) + 2 kappa max e + kappa max|g| + 3 TINY"""
        spread = np.maximum(self(e[:, None].copy())[:, 0], 0.0)
        c = ceil_float(self.kappa * (2 * Fraction(float(e.max())) + Fraction(float(np.abs(g).max()))) + 3 * Fraction(TINY))
        return up(spread + c)


# ---------------------------------------------------------------- joint law of the five exits
def contract(g, matrices, orbits, wanted, block=64):
    """sum over the inner labels of the four sides; g[R, label orbit] -> [R, wanted labels]. Four matrix products of inner dimension n"""
    labels, _, position, element = orbits
    m, n = matrices.shape[1:]
    count = g.shape[1]
    lines = np.unique(wanted // m ** 3)                   # the labels of side 1 that occur in wanted
    k = len(lines)
    cell = np.searchsorted(lines, wanted // m ** 3) * m ** 3 + wanted % m ** 3
    pick = element * count + position
    assert pick.min() >= 0 and pick.max() < 8 * count
    out, source, t = np.empty((65536, len(wanted))), np.empty((8 * count, block)), np.empty((n ** 4, block))
    for a in range(0, 65536, block):
        r = slice(a, a + block)
        for j in range(8):
            source[j * count:(j + 1) * count] = g[MAPS[j][r]].T
        source.take(pick, axis=0, out=t)
        c = [matrices[ROW[s][r]] for s in range(4)]
        v = np.matmul(c[0][:, lines], t.T.reshape(block, n, -1))                         # side 1
        v = np.matmul(v.reshape(block, -1, n), c[3].swapaxes(1, 2))                      # side 4
        v = np.matmul(c[1][:, None], v.reshape(block, k, n, n * m))                      # side 2
        v = np.matmul(c[2][:, None], v.reshape(block, k * m, n, m)).reshape(block, -1)   # side 3
        out[r] = v[:, cell]
    return out


def growth(matrices):
    """upper bound, for every mask R, of the product over the four sides of the largest absolute row sum of the matrix of the side"""
    sums = [ceil_float(max(sum(abs(Fraction(float(x))) for x in line) for line in matrices[r])) for r in range(16)]
    sums = np.array(sums)[ROW]
    out = sums[0]
    for s in (1, 2, 3):
        out = up(out * sums[s])
    return out


def moments(layer, front, cores):
    """E[v(ahead trace) f_i(side 1) f_j(side 2) f_k(side 3) f_l(side 4) | I] for v in front, f in the three side functions (1, e, b);
    for every front a bound of the error at every class of masks (README section 4)"""
    first, second, third, fourth = cores
    n = fourth.shape[1]
    inner, outer = label_orbits(n), label_orbits(3)
    lead = inner[0][inner[1]]
    table = np.empty((len(front), 81, len(ORBITS)))
    errors = np.empty((len(front), len(ORBITS)))
    grow = {2: growth(third), 1: growth(second), 0: growth(first)}
    top = max(abs(Fraction(float(x))) for x in fourth.ravel()) ** 4     # |product of four stored numbers of the last layer|
    for i, v in enumerate(front):
        vmax = Fraction(float(np.abs(v).max()))
        only_empty = not v[1:].any()                      # then the function is a multiple of 1{R = empty} for every label
        if only_empty:
            g = np.zeros((65536, 1))
            g[0] = v[0]
            x = layer(g)
            g = x * np.prod([fourth[0, lead[:, s]] for s in range(4)], axis=0)
            # |x^ P^ (rounded) - (T delta) P| <= top (gamma_4 max|x^| + kappa |v(0)| + TINY) + TINY
            e = ceil_float(top * (gamma(4) * Fraction(float(np.abs(x).max())) + Fraction(layer.kappa) * abs(Fraction(float(v[0]))) + Fraction(TINY)) + Fraction(TINY))
        else:
            g = np.ones((65536, len(lead))) * v[:, None]
            for s in range(4):
                g *= fourth[ROW[s]][:, lead[:, s]]
            e = ceil_float(gamma(4) * vmax * top + Fraction(TINY))   # four rounded products
        e = np.full(65536, e)
        for h, core in ((3, None), (2, third), (1, second), (0, first)):
            if core is not None:
                e = symmetric(e)                          # the contraction reads g at the images of R
                c = ceil_float(gamma(4 * core.shape[2]) * Fraction(float(np.abs(g).max())))
                g = contract(g, core, inner, inner[1] if h else outer[1])
                e = up(up(grow[h] * up(e + c)) + TINY)    # |C| e + gamma_4n |C| |g| + TINY, |C| <= growth
            if h < 3 or not only_empty:
                e_new = layer.bound(g, e)
                layer(g)
                e = e_new
        e = symmetric(e)
        for y in range(81):
            table[i, y] = g[MAPS[outer[3][y]][ORBITS], outer[2][y]]
        errors[i] = e[ORBITS]
    assert np.isfinite(table).all() and np.isfinite(errors).all()
    return table.reshape(-1, len(ORBITS)), errors


def contexts():
    """the different functions f(S, V, E) on the 243 states"""
    pairs = list(itertools.combinations(range(5), 2))
    live, active = (STATES > 0) @ (1 << np.arange(5)), (STATES == 2) @ (1 << np.arange(5))
    found = []
    for graph in range(1024):
        joined = [0] * 5
        for e, (i, j) in enumerate(pairs):
            if graph >> e & 1:
                joined[i] |= 1 << j
                joined[j] |= 1 << i
        reached = active | np.arange(32)[:, None] & live
        for _ in range(4):
            for j in range(5):
                reached = reached | np.where(reached >> j & 1, joined[j] & live, 0)
        hit = (reached[None] & np.arange(1, 32)[:, None, None]) != 0
        found.append(np.unique(np.packbits(hit.reshape(-1, 243), axis=1), axis=0))
    return np.unpackbits(np.unique(np.concatenate(found), axis=0), axis=1)[:, :243].astype(np.float64)


# ---------------------------------------------------------------- one link of the chain
def read(text):
    raw = zlib.decompress(base64.b85decode(text))
    d = raw[0]
    gate = np.cumsum(np.frombuffer(raw, "<i2", len(ORBITS), 1).astype(np.int64)) % UNIT
    x = np.frombuffer(raw, "<f8", offset=1 + 2 * len(ORBITS))
    cores, at = [], 1
    for shape in ((d,), (d, d), (d, d), (d,)):
        c = np.empty((16,) + shape)
        size = int(np.prod(shape))
        for r in CLASS:
            c[r] = c[REV[r]] = x[at:at + size].reshape(shape)
            at += size
        cores.append(c)
    return gate, float(x[0]), cores


def side_functions(gate, shift, t):
    """matrix products for the side functions 1, e (refused), b = 1 - P(active). Inner labels: 1; all further layers empty; one further
    layer occupied (with the weight that makes b = 1 - A + 1e-9 for traces with one layer); the matrices t.
    How the stored numbers were found does not matter: check_labels proves what is needed about the function b they define."""
    d = t[3].shape[1]
    full = np.zeros(65536)
    full[1:] = gate[CLASS_OF[1:]] / UNIT
    value = t[0][LAYERS[0]]
    for h in (1, 2):
        value = np.einsum("na,nab->nb", value, t[h][LAYERS[h]])
    value = (value * t[3][LAYERS[3]]).sum(axis=1)
    if np.abs(value[REFUSED] - value[0]).max() < 1e-12:   # simple form: b = shift + T + (1 - shift - T(0)) e, without the label 2
        cores, n = simple_form(shift, t, value[0], d), 2 + d
        return check_labels(cores, full, gate, n)
    label = np.where(REFUSED, 0.0, full)
    alone = [1.0 - label[np.arange(16) << 4 * h] - shift - value[np.arange(16) << 4 * h] for h in range(4)]
    for h in range(4):
        alone[h][~REFUSED[np.arange(16) << 4 * h]] += 1e-9
    n = 3 + d
    fourth = np.zeros((16, n))
    fourth[:, 0], fourth[0, 1], fourth[1:, 2], fourth[:, 3:] = 1, 1, alone[3][1:], t[3]
    middle = []
    for h in (1, 2):
        m = np.zeros((16, n, n))
        m[:, 0, 0], m[0, 1, 1], m[0, 2, 2], m[1:, 2, 1], m[:, 3:, 3:] = 1, 1, 1, alone[h][1:], t[h]
        middle.append(m)
    first = np.zeros((16, 3, n))
    first[:, 0, 0], first[[0, 1, 8, 9], 1, 1] = 1, 1
    first[:, 2, 0], first[:, 2, 3:], first[0, 2, 2], first[:, 2, 1] = shift, t[0], 1, alone[0]
    return check_labels([first, middle[0], middle[1], fourth], full, gate, n)


def simple_form(shift, t, at_empty, d):
    n = 2 + d
    first, fourth = np.zeros((16, 3, n)), np.zeros((16, n))
    first[:, 0, 0], first[[0, 1, 8, 9], 1, 1] = 1, 1
    first[:, 2, 0], first[:, 2, 2:], first[[0, 1, 8, 9], 2, 1] = shift, t[0], 1.0 - shift - at_empty
    fourth[:, 0], fourth[0, 1], fourth[:, 2:] = 1, 1, t[3]
    middle = []
    for h in (1, 2):
        m = np.zeros((16, n, n))
        m[:, 0, 0], m[0, 1, 1], m[:, 2:, 2:] = 1, 1, t[h]
        middle.append(m)
    return [first, middle[0], middle[1], fourth]


def exact_b(cores, trace):
    """the three side functions at one trace, in exact rational arithmetic"""
    rows = [trace >> 4 * h & 15 for h in range(4)]
    vec = [Fraction(float(x)) for x in cores[3][rows[3]]]
    for h in (2, 1, 0):
        mat = cores[h][rows[h]]
        vec = [sum(Fraction(float(mat[a, b])) * vec[b] for b in range(len(vec))) for a in range(mat.shape[0])]
    return vec


def check_labels(cores, full, gate, n):
    """proves: the side functions 0 and 1 are 1 and e exactly; b is strictly between 1 - A(O) and 1 for accepted traces;
    returns the exact defect max |1 - b| over the four refused traces"""
    first, second, third, fourth = cores
    assert all(np.array_equal(c, c[REV]) for c in cores)  # the symmetry that label_orbits uses
    assert gate.min() >= 0 and gate.max() < UNIT and gate[-1] > 0      # 0 <= A < 1, A(full) > 0 (gate in units of 1/65536)
    # structure of the labels 0 (always 1) and 1 (refused traces only): exact
    e0 = np.zeros(n); e0[0] = 1
    e1 = np.zeros(n); e1[1] = 1
    corner = np.isin(np.arange(16), [0, 1, 8, 9])
    assert all(np.array_equal(first[r, 0], e0) and np.array_equal(first[r, 1], e1 * corner[r]) for r in range(16))
    for c in (second, third):
        assert all(np.array_equal(c[r, 0], e0) and np.array_equal(c[r, 1], e1 * (r == 0)) for r in range(16))
    assert np.array_equal(fourth[:, 0], np.ones(16)) and np.array_equal(fourth[:, 1], (np.arange(16) == 0) * 1.0)
    # b on all traces, with a rigorous bound of the rounding of this check: three products of inner dimension n
    got, size = fourth[LAYERS[3]], np.abs(fourth)[LAYERS[3]]
    for h in (2, 1, 0):
        got = np.einsum("nab,nb->na", cores[h][LAYERS[h]], got)
        size = np.einsum("nab,nb->na", np.abs(cores[h])[LAYERS[h]], size)
    wrong = up(up(upper_sum(size[:, 2], 3 * n) * ceil_float(gamma(3 * n))) + TINY)   # >= |got - b|
    b = got[:, 2]
    ok = ~REFUSED
    # by monotonicity of rounding: fl(x + y) < 1 implies x + y < 1, fl(x - y) > c implies x - y > c (c a double)
    assert ((b + wrong)[ok] < 1).all()                    # b < 1: the label 1 - b is positive
    assert ((b - wrong)[ok] > (1 - full)[ok]).all()       # b > 1 - A: the label is below A (1 - A is exact)
    defect = max(abs(1 - exact_b(cores, int(o))[2]) for o in np.flatnonzero(REFUSED))
    return cores, full, defect


def change_matrix(q):
    """the 243 x 243 matrix from the products of (1, e, b) to the states (closed, open, active): entries +-q^k, correctly rounded"""
    sign1 = np.array([[0, -1, 1], [0, 1, 0], [1, 0, -1]])
    power1 = np.array([[0, 1, 0], [0, 1, 0], [0, 0, 0]])
    sign, power = sign1, power1
    for _ in range(4):
        sign = np.kron(sign, sign1)
        power = (power[:, None, :, None] + power1[None, :, None, :]).reshape(len(power) * 3, -1)
    exact = [q ** k for k in range(6)]
    return sign * np.array([float(x) for x in exact])[power], sign, power, exact


def link(layer, p, q, table, events):
    """proves the condition (C) for all masks and contexts; returns the smallest difference, the largest error bound, the smallest surplus"""
    gate, shift, t = table
    cores, full, defect = side_functions(gate, shift, t)
    values, error = moments(layer, [np.ones(65536), (MASK == 0) * 1.0, 1.0 - full], cores)
    change, sign, power, exact = change_matrix(q)
    rows = events @ change                                # rows of the linear combination of the 243 expectations
    # bounds per context (README 4.5), every float operation moved up
    g243 = ceil_float(gamma(243))
    per_front = upper_sum(np.abs(rows).reshape(len(rows), 3, 81).sum(axis=2), 81)           # >= sum over a front of |rows|
    line = np.array([ceil_float(sum(abs(s) * exact[k] for s, k in zip(sign[z], power[z]))) for z in range(243)])
    gross = upper_sum(events @ line, 243)                 # >= sum_y (events |change exact|)[x, y]
    # |rows - exact rows| <= gamma_243 events |change| + u events |exact change| <= gamma_245 gross (|change| <= (1 + u) |exact|)
    drows = up(gross * ceil_float(gamma(245)))
    weight = up(per_front + drows[:, None])               # >= sum over a front of |exact rows|
    # E f(t^a), E f(t^o): exact as integers / 2^80 (q = j / 65536), split into two parts below 2^40, then one rounding
    j = int(q * UNIT)
    assert Fraction(j, UNIT) == q

    def law(a, b, c):
        num = [a ** int((s == 0).sum()) * b ** int((s == 1).sum()) * c ** int((s == 2).sum()) for s in STATES]
        assert max(num) < 2 ** 80
        hi = events @ np.array([float(x >> 40) for x in num])
        lo = events @ np.array([float(x & (2 ** 40 - 1)) for x in num])                    # exact: integers below 2^53
        return hi * 2.0 ** -40 + lo * 2.0 ** -80          # one rounding
    idle, busy = law(UNIT - j, j, 0), law(UNIT - j, 0, j)
    vmax = float(np.abs(values).max())
    vtrue = ceil_float(Fraction(vmax) + Fraction(float(error.max())))
    total_rows = up(up(up(per_front[:, 0] + per_front[:, 1]) + per_front[:, 2]))
    sides = up(up(busy) + up(idle))
    # E1 gamma_243 sum|rows||values|, E3 gamma_245 gross vtrue, E4 u (busy + idle), E5 8 u (sum|rows| vmax + busy + idle), E6 the defect
    e1 = up(total_rows * ceil_float(gamma(243) * Fraction(vmax)))
    e3 = up(gross * ceil_float(gamma(245) * Fraction(vtrue)))
    e45 = up(up(up(total_rows * vmax) + sides) * ceil_float(9 * u))
    e6 = ceil_float((1 + 2 * defect) ** 4 - 1)
    constant = up(up(up(up(e1 + e3) + e45) + e6) + 4 * TINY)
    # allowance = weight . error + constant, computed as ONE product of nonnegative numbers with 4 terms: scaled up by (1 - u)^-4
    scale = ceil_float(1 / (1 - u) ** 4)
    left = np.concatenate([up(weight * scale), up(up(constant * scale) + 2.0 ** -1070)[:, None]], axis=1)
    right = np.concatenate([error, np.ones((1, error.shape[1]))])
    margin = surplus = INF
    bound = 0.0
    for a in range(0, len(ORBITS), 512):
        g = gate[a:a + 512] / UNIT                        # exact
        gain = rows @ values[:, a:a + 512] - np.outer(busy, g) - np.outer(idle, 1 - g)
        allowance = left @ right[:, a:a + 512]            # >= the exact weight . error + constant (README 4.6)
        margin, bound = min(margin, float(gain.min())), max(bound, float(allowance.max()))
        surplus = min(surplus, float((gain - allowance).min()))          # > 0 iff gain > allowance (monotone rounding)
    return margin, bound, surplus, float(error.max()), float(e6)


def main():
    began = time.time()
    check_arithmetic()
    tables = {name: read(text) for name, text in TABLES.items()}
    events, plan = contexts(), Plan()
    print(f"{len(ORBITS)} classes of masks, {len(events)} contexts, {len(plan.source)} terms, at most {plan.depth.max()} roundings per term, {time.time() - began:.0f} s", flush=True)
    proved = START
    assert proved > UNIT // 2
    for p, q, name in LINKS:
        assert p < q and q >= proved
        margin, bound, surplus, worst, defect = link(Layer(plan, Fraction(p, UNIT)), Fraction(p, UNIT), Fraction(q, UNIT), tables[name], events)
        assert np.isfinite([margin, bound, surplus]).all() and surplus > 0
        proved = p
        print(f"theta({q}/{UNIT}) > 0 implies theta({p}/{UNIT}) > 0: smallest difference {margin:.3e}, allowance at most {bound:.2e} "
              f"(values {worst:.1e}, defect {defect:.0e}), smallest surplus {surplus:.3e}, {time.time() - began:.0f} s", flush=True)
    assert Fraction(proved, UNIT) <= Fraction(CLAIM)
    print(json.dumps({"interval": ["1/5", CLAIM]}))


START = 32834                                             # p_c <= 1/2, so theta(32834/65536) > 0
CLAIM = "1001/2500"
LINKS = [(30147, 32834, 'd'), (28180, 30147, 'd'), (26837, 28180, 'c'), (26490, 26837, 'b'), (26352, 26490, 'a'), (26312, 26352, 'a'), (26263, 26312, 'e'), (26246, 26263, 'f'), (26240, 26246, 'g')]
TABLES = {
    "a": (
        r"c-lPrb$AuK`~44RawnPDyDjeSR*E}?;_mM5?r?B8Kyi21gS)%C6^EiNR+sH#$&>fzxxT;t0~hShMDDfLYf)%anQhvYtTnZ1{CLKeDZjJE2Axap%LvNtyh;>OGk$yUMlFo&&`)T$U^#q#P%7tXw9Pr+"
        r"N(uR8ywrv#9nW;ZrjB#|X~C-L&>E(+ra??6UXg@<_(!q<n7}pBo!l0?@r!R6LmIGn7;b!Ex>6b%co%7>p%i%i`PoM0FU}VIIP*)pfmQ_SnNwA)9D`1HaaySMLwN>Gc@o(pX5w9D3LT7Q;se$mSRh*B"
        r"<mY!YG}Th!CImwS9Ct5ve5Z?ChqY(eg6^U#y)Gu;N}d(0y|NkC<WJzB=#2mPE-)`T1d&Q75sg>cF1$l2_waF+A=c{P(chwT3@1gMv(qPMw8cuTSK4j$TvCUOLF^n^AK2n(hF`<d<dKf7=2rEPYiZDO"
        r"6i;J}j#?I8nvP35$^8B;T01-j2Jjg2MkuiG`Go8aGFR*8i3-+vf0ZR4%#d4YuP$`;3p&s5vZFsjf;W?a^q$#9oh&NT!roolWjqstbWWe3s&F@^Z15Ci30-AIsSch@hWgiNxx_D0T+gg3d@0%V_o@0#"
        r"i6HOAUb2{HCUwnxbUXTst6JsAGI0tIy!jy4bu!nH$@?qhuDGkxm|vL><H1^47Y$h{daCTlq6{5bV{+YO+IM9cR7uPg)RjDiPI|DqRp|j?zoJ7D(J4CHdaQ==4<tTqvg5hPPeYCNYEizG+)Ajft;8MS"
        r"gxE-4iubsr_bctKaNN>vP0ook*#0y=^JgVYo#grLe9b4YUP)hrkD{Gyw!6La91mp$QWCTVFc}sZ59uS66IyxVSY;drL-a{>CvxL2iTj*OMKl>@d}oFEKr+jFUFCch8Klo=d3Y7#a8IEe{lZ=C>|~4B"
        r"hBbXB8H|qN8rBzBBxd7Um!{{QrTlfSNE@Fi$!_PEl(I3XKB-A^nn7wl<p8w*btpp;FQGmO{Bb<7I<kQ01lyrZfq45PnI|&B^k>U*bW%P#tGT*ntZJ9j<|G!$93%>9qg<JSbJ{D^tG?<ai#3WhK*ON3"
        r"zrVUj84Tr&Q4~-Sco?0K@iuRxHqk#iURb$UcJEW?TRVhp@Nd>WT8C&|-)LCDkCK6MP8ynpXf4EXc`KYW7Z0#6`XBr@sDo={rtkI&P4zZH<s5s{Ux(bZi)g8Tb_Z9YO~_g6F8hQ=z`|7Gc#8MJD#OY4"
        r"qdHLY>#R)UL`k)%vC-kP0yH{>2My<qSieA&=C{t$JSm^FXr&+IlXo^>#NjHwCG;Z-0cN)&W5hk2IWa3bp<Qxi4rypNQkxmC`8c(SJ9AKFTW9&w4?9ZW{xH#OLW7Y5V!RVrs8Rri8U{(0&&vC|Nk}se"
        r"?0sO6CahU>i~F?WmA!@j@>?pho6>cjOKhXuXFa<(=`POUYWfk93EjsPtYl~*Hev0>$}CrKnB%<rT!<!KvYH7YL9@tcveOu=hA6>sF}`JR8B~xZ>#MZ^yei>oAJqi;=h^r)a!IVi!SUXpZoItOB(;4="
        r"HDs`Mo)6BVd??MT4<WsL*|n!i2`FW3rMb~wd?%SYPTN!IEpM#jyVO=fppV*?KY}oQA+#{cv)*ViK5pHBd7>MJ*lO@q+wZ#-oWO^v9si8XI9Q2Olic2*t2~-s`ALJGldq(mwOW0FW<tNz+75sv(8p*l"
        r"Z{z~TKSu@cLW@`pGf8`E7o$VdHaTaCFuF$Hq>kdxAUeUPw!~%0EWUsq67%s`?|qhv*5Us4ci1DkU^V7fh=D4pKfDK=_4s&JDy3ZTAJIuptJ7J52S~%@S=t!+{pXDlOhY=R-l6I+<vt!^6s8nSz$4;2"
        r"ItPhYbfF%q-Lj99R-WRHJA67Rs()ksc_et#4zeWl5H?vUWQAyf*96wks;DbIV@-fLq5|IcLe11)WONk&btp@F+}9DGo+m>b57n{+&JaE2tg{GtON@Z21}WFzM`BjzZMy~Ql72Mklo-wq1hP4f+B@h9"
        r"e>ybrbyO!Sgp{+6((&Rm9`myUKB4XKya?{c_p8N{n`Y>N{!{n3P6n0ad)UKYEuFvMB6({JQfHx1^3>B!b7D*m2KKNP=qj!nn-KIy%w=vpv*UpMjHY@L9ryV&dfwk%+hU(184{MMtCd1zoPCxK7RN!+"
        r"8?a%hEetSUkfowEz7z8s7k4c4v=4d3@2R=}{LWZasjc;JEe+nwi>V8Lzi}=ikBHmYs(wX<N!!%2j=#7oIT9$T?nWlA`a3nKC>qGh8XvTq_FnoYt*tXmMAN!~e%e|44e68=seVuxS!%DK6U8cM>7B)*"
        r"&_>v2`pHhw1cxV-SFWlJJ!^s*alyJJ)d~qgWz|r(=`6v$R7?IObD%Cs(9f|tXfxb&-&Bt)!=R#`MjN4dI5vK~v#Iz=vEEfXWe=o_+$|kPc^~Tce^PJQRY+pm4)zn>f_hec+Fmet;{Q%-qeu9(*_132"
        r"<?;RK(4d>_UTP(0dH6sE=x5ZCs6A=<`&7sZenS1=d*Iw^J!5y=OVmP26%ud8&`P2k_*0*g!e%oSqxxiwH%uF&G$JnphuLj00H%K-8P4)&s)g5CCOgkBkb(HOrwgfRC({z*8@vq6X2sAGh%?&Ja$-Ba"
        r"5Zl+e8KTH~+zM47z4ayR8e~tpt^TW2Cyng8w7R$sRlVogV)O&rn3HKC=@x0JpV?02lF6N0OoNGb4LGcf{PZWoSY?M=%G)#OG{4B!q}UqAjY&7-5u1o!!Lq~|&g0@G9idm!zSs@uZr62IO}POxtOz<p"
        r"42BYMyPQ3wrtGx0K`t?gHSu0`RN$B$*B`)bU${C%c?6gB-}JMHgrCVZrG8t{>^|g(=B?@Sz-IN4?I+>-MA)N8(Pn5ej5T9PZ4nL&{<@X9YIXl-=YM=MTbdXfya7F94ZU@o|MD_yTU@B4KQti7iez2U"
        r"1*q?Op$6et@aZL4X|x==q~$;_X_UdVM7ua0?ds^LCTRxrt!j*&LUJUhv-QedxNVoD!$lXU<3sE}`R*9`?)IWGOiJF5R<Pr~Q;ufbO|4Wd=(5Pkwt1^KD)Ni8M9L{uD4#(wf6)Xn4~Bd1u!71)c%g5k"
        r"k3}C?7(d6+UJRyp^)2c*JB^(7Ow;agC*2dMqrS6mk;iGp*)_BXwpxEkOHmWD2By)%sD;$k5mH^`hUDuWni5o$t`KV-Sv}FgCm8?rOpT@8t$7ZY@`li)Q9+l<eCa+P)fq}*=oP;}*{l9FJ2)@dBU#nd"
        r"u;3`Mh3yTLcf7MDyCg1zv*ei=z)p)lu->yyJ*<oZ-AX1`#X`I%B^|DiGR8c00}8+*_eQM-?h9rhADf4+;IC=t#6N5U-XY!LgWZ4>!Y|yDmFy(gK0*hGfzUM2l#N7p@HexCq@@nH@W+F}6KQT*7-}fx"
        r"00n+9l?+c2YHeJRq}cQ5H8Bg<@;+wiXa~+=r@|r8A3t^7W*!s;C6rB~6OOVE;rq(LPnhI&-1qx~i;HpU(zw<ccPsbR@19*jQT!F#5VwLFWRiVaRg~i7a$0#ud1y_-jX1Ury@TfQrIg)lu;tNQ(p6rh"
        r"&vu>@&*?P1oc7(WLw_el;X0CpFVYQS7v%R{W)aF2SYp+bbI=bqCv;Z|t0}(m&hES$E0K01C{+w&b-c$NRk%)F=~r+GvdwJAvY@k&?k%JCQ?A2l{S*BvX2ImtW8yv?W2o8(yBzK3{j9y?wdj_>O!b-l"
        r"hs<=BQSQJnyA16j-}5VQkw!@3nP5hdTA~7!_}LSGQgivc1U=-(*}3>_A+ac@n&LU*+{^p2UujV=fE2Lqv-#*T_|qzBeX$L{^Z~3r+66h&B2W@l&Ej&>tI)0K>*ef?rMdMh>JOWf@kxc%d&(;yygD5t"
        r"XLF^u1bc|)1F>ABtEdGTQ%<8DY`*WQqa|0^KdDuM9*8n*lDDIyGJi-Lq})-1@pnivQfRtZ08Z}*R$kc#H}ripO5T4PcRMkJ-j;Lz*-j^8J@d4CJcRBK)KlNscO_f=|L1&*^^3F+HQ=LvCM}Ly!qESl"
        r"^E~kG+Y2104u>y%FWaU+RPT`j$u-DC!tAGPm2|pVZlZO?agvR~SY5Oj#w6`Rg#9$DXu_^09ebK%jMVgWeYKiu$C4sxMetAf%p21=(oK8#^RQ^C=(g5p(o>X$^=bWaJlr*ts43>d0pB@EUCV$O^XN0t"
        r"9=4}#5tC_2oFKiS6MqWJ@gk3+tc9L-Jn14=-asEo!%zgQH#d=R5dx)BY)nWITu1J1oH3J50nOV}Sp&Q6Uu2Ld2RD2tXe4R{KJy@HD=D~Y`g^(?^?|lZOOXSX+2K$bcUt>A|4MkCVO~Od_Rf4|@I<pR"
        r"8|2^bEQ!0(B|q9`t|i(y>iW#!4px|U!1zi=TQTe((V8T@+m@{ivYp$KE@sMYmvXjo4RtEuBl~?3+G@0cypJ0l5@kPEQ$3Y}`dE$B;=UH@N>r5$H&j+i#6zoR4M~O!g;GPZ)!-|G9;Mz>CIr7ve3-?w"
        r"-Ol+*vK6tu#%sr2MWs{XiUyx1y(spFIYue>Nu7jG!s%EWXd1lGx}la$*q>o3FQvWrt_hlN^-~9=Kg5qnIA6`CiGn1jD^BgMbRxseFxFM1z`B?^N~|+?YWYkp?Z=KZ-&Nss#wK^nSlaI6nC`s|0kR|z"
        r"qHRD^$(Xbuj$wEs3Gr`L`=Q3<W$GlEibs5gbA^>%y^z`>_?8{6cJhvLF0-DpQvMuDI7u*FG+exgEWR_WElPsX#y(n9oPg)AGH04ELL3j3UF5R&l;eq=ne7o#P&Kwi##rRg{-pN^?#V}~!_!l>)sjt0"
        r"1oEom5GM0dDmrZ*L!<oDv=jC;`qML=?LxO9pV^ysl3H*0aUv<}T;{o#p|cpQHIFeeH^bDiO!kZ1!lNEeEWj$!9p+GNqSBwZ5_>o)IY^cTKC2~_Qp8G*N7q?RvyLN1y6Uf#3_-_4E_OI@PJ3f7q9xLf"
        r"NNPF6U(uc780>W0tgG@#s&xjPE#`tV{+5C?mzxGp=M~jFiSI%tp#kc7*@e6ESQhP$fS%-&?q^fv860xu(?YOH#st>0rgH7OU5iCL?Wp(Ap4xqA19yMNXFih(f3kW<CgcWh0p$t&YqgQ2Hx}~ybvh6&"
        r"fNZ9NwiYd+U-aV)M@43Bmn%o`QhSE#vx|{p`dpSMKER{I=gw}tGpp<mb`-PYX^?#bs+dh_88HKvecganXSAnAhUUDlR@eIsxwUXt_mG0ztsYC=Dv7_OwOqY~ij(A&N{;WiKbfLuRcE4f*qo$DnyYL)"
        r"a<sB*vTrHtf|B_H_Qzkx(a3hu)vkg#lyu?8=?Jk8{_)(B3Gy6VW>4By`~#N~rlK6$FwfVZV|E)gMIR_;sS)maK^twP7WTErVdQ}1{D61}%{)WZ_R4o?t!H6xWFGuY`^E>b{Q-~Gz<x#VxD;n2o<;}x"
        r"7ie|u4K$no6?z1bRvkHO<6x}+2Q4AbsElcllA;x~kN@cC!5K5fYH06WrT(;&WV+XZ?XeVW^{9VwP$qGPUGa5Mim64subn@6FSa&i44FgrTNb;D-a~=31=<6gfjEri(&-Pv)0CsgP0yR9w9LFLZJ2)C"
        r"u~m$qlk~Hyv{v#ky#$Vd?YsqDBK<DZ+maDw2{gC3?4Y%wU`hZjVLv6oOyqy*rPQ230TIH^dCSQ)9-?WUhVpxhn;xplEXd>i&e|%Q;jMJ_pQ1Nha4iy@X#r!dYTBR4NzY&{iTlX+Kq1v-A10N3Kc(wM"
        r"OHc19s({}=i`GF+VS#yoG!faL{M%hhrl36{8$TdBdw^^V)YF2M!DPhWi6Ni(R5h=Eq4Se<l@+jZ5yg5$yNPqqJ^85MTDslE?xSt?Y|}K{oRklwu~Nu_BZ*^z6n=%Z^c{A*v)ZsO{(h{r<nmafI}MfW"
        r"wem}2{Lr~tp}dqM$h#b!cP!wa?JHV-*GiH|HW;7PFQ_hwN}29R!c$16z(92u3LytmI*F0$nLur)*ILemF^oTF?|f$*=~iQw$9qo6LweeWXfLrFDtmXZbLcJ%lC#xNGBf_O3T1Q5693q>wWPpcF-CiC"
        r"_qF3xhyM!hLAL9ESvASmMck%(ObH_W14~(m%<L)Y3;7$i&A;D~X4Pj0taQ6Co9!#_NVb552Odev&SUkWwWYH(_gl0GS`A-}T(qR<0rh{331*_2`VIYotiFm`nq7m=5Itdut227a>U#P)d+`qJynCbi"
        r"TzLca^unwFS_S#ibj{5pBww#ozuF0;jqd>+fQG^t^OMY@a!~r$4xCNP>U$iN&SO}0>7mV4hbNDuk5w#lx`Xs4%go>Gf}D1q)<!yG07mPx*j%(7DyLUN59oUXX^7{cog`Ox5G|>yuUEY?gA?87l#B4#"
        r"E+E~i1%&!6dJBz!Kk}`EMM>C@m_vzWm%Xi=Q+PP*Y-Ez{@3`looJfmq_KwBBVV#kWg`y>J%9BBo?M~>gKcx%}f@|)PGU;#2q))ehk`tb>+9z(2eSu19ynU9$``)2xk}^J%zB1`E2gcCqsE)j`ol<|n"
        r"uqbhwsHZ;RhwVG8fXw!jdOUq8mcpjwcaDMlCB5fwuXVO3((d*Y7;gR|<wRZB^Lw%~ReP`G<IPmvpBo)h8w=a^uzv1F(3t!-m$ByP3bb*(R(;BEh|@z^K6z*JQ`d>U%%?xnCfNt*Y4bY&LTdy%YoqNE"
        r"w5E5eavzS_rDzY?1Kar&NjTHsqxq9G5>?@AVkOj5ErIUYC)r7(k@&>6^HcU{R@0xTe1mi&j((H$HOl*tWl*-leSI6fA^JmAS2T~O{y;}<q&<q}vfJ@U8tYF{huYPt68KM^<4P-z)RA2(Z{Q!A3AKja"
        r"<}nf~^1+6rWUU{cFQ3{9{(3>>_C`r)4j32zQ~AuY2GSibcpMGZx1s8+hHrr57~fC3y2^q9ovfU!gIswPcQZ9X*#m=(8`1^aL$mZy)Qh$@hp7emEfQjN70G11uBzGi3Npp>ud)cz?RR8~C=8!{d*~j?"
        r"QYEbo^1cwflP-tZBL5$4DxXY8na{;0I@>o{uCFdF=8KiIInbO>lSFeU;OoFLD!m}ws7YVQd3xd=FD%m9P}R(QHCgO^r^fR`q?&$)X?zf=;J<|0N}t+7ddU91CQwweXHGa__9sn6JXWvP$?%?R;v<7@"
        r"x`MD3v|g0r1Dp+0a<a!}tRtXsQa>>^=su}R3k9BPy_I!@{t0%JVOOlpY8LYw|ET^}E?HEyQeTldVi{W}vXBm*yXt(|_On|q+E1oS_Si^gUo_M1<S41%5hEPi>^Am2ZJO^pxh`pUEox65x#F}sxDUDE"
        r"FRM038A;`&&FVCK!-`^i>_qzu`z@|pW7t=3S@O|(LYs@L5bYnu+Ms*z)EFQWb`dz<su`WQ01t5<a=i_j%Tw(Qj<sp?X=6IxSgzGpW|RC$)13doJ@Ury)cmLgIgvb1xYZ5t+)8Gt`c&Rf{ed1^ds&1h"
        r"D{eu~*?(oLzYV|KOm(4Tm|<?Ft;A;V{hHydDaP3MwLktf+C001Jx<H(&j$aJf_ekB56VGY=~FaasZ3)0zgT7Yok!EB@+@j&CCZx0>RR9J9kPEuw`#F*fe+}nB$}zx?^eJ=UkO$o?SuP9Rq1yl;qjZk"
        r"&cEIt8McU?+8ysd_^uY~Y7kOZ>`+T2x1urDY;C{No2&>FB1_3+eVtlB!9*myWK*mf4u#*K>E<tyOo!_OwPd>k&6e7Nyc4hK1#tj&dH=B4%5CWrZRi5oT{gwPR@->D2d(GH?1eEJA@zX!s&gR!mtFC+"
        r"BEO7>Y_jy_Q=S`Ys`3T=f%>c}+6*}D4Q*u<*M8eIX&#=!8`3F(jp|3)8@70ELod6sY+1eGO5h&tj|R&||DLoHVPO1tsg3o12reLos^h%tlms=qJ9ls@&!BEjeMYvENOO>i6*v4zQ60q~OrEJnwzT_j"
        r"E^QKWFwN|s8Fpj(&X^(=Qmp?}lkE`da5MY?3h-uhsqA%yyp5S3Ed<q4=vbNmZ4z54HB{t%@0`ga*;c(ay1+c{HqL&$DO>A3i8<6Wx=0t>3Gdu})w9yIGw75RK{Ft`XN>HR`}EV&Tm9s@^_gd*3j<wb"
        r"n|wrsF9!V!E35?4PiFrKe<W>)nn5@7BxxnG!{xUfoWn^ZAEmYOXH=eQ)lfLUpk_!jNhAA|nt)0Xp@%?QQbIQMd6IY3_-1MaI>N5Zs#|5m0JdD|Z{MSN((96m;sTv7_COWi1y)eG3R7f1?<OhdcsytY"
        r"m1lNQb&)wyR8`ONWA<fM!dIFsFgr3p7r^B$tF}^Z!D0QgY^ZbLb#f=x6Zf{y(BixozfLLYW)Gwfy!W899ZH)@7mbr$yet|Hqs-T&tf&k$sSK{pm#UwA{k6U#JFlX)^9>@xe8|S3XV6q{h!J_O4`TJu"
        r"UZ|6LPRwT+VXS?H7BOFQo!&&l?b-B;XRq=a;-nAvm2Lm1w>Ud4Nzre*NptDO1Cx%Z*`(LsX5EasY%M=&&tnt)J|zae8tIb27DHBVG|MOR@1lN?-W7vkhU+~~rcIP#_Gqbrc6>Q~CkEQ#v`*lF?8VEi"
        r"KeCn9g5Q$GvPhR7AYHzUbou+A!?kmP`$3JwEw(qXQVCYw-qlVouf#~|4syXRB=6+2>`HDd;J7iAEs`0gCuU|Ztm;~69!hsv&qW8S84J`LJc`UubHgdoiSCwX_QuzQg(=hFz7<0zODA5CJeR%qFLf;8"
        r"Pib=tp=esg7p)DJejeie4u%;+Gowk+!)~t3hLXkv`a?8;hG}i7*BGp3;P=U3Zpk-P(f=^a7m%#pg|JJe#b8ki`sv+ieN+K%ne$~r+4$?<!YT@MbSCqxEJxrwn!p0yn~ul)1uf#uM#ft$WcP`LGkRrw"
        r"5xN_xv>ECL<I=~`x#n!O5Pw2enq!3^$Mk%1Pn$_D&oSBBL-`LfLzIBVzMJ&AoabiNZuxEsqf^hLU^c|>*Z$$NX<;*3?4tvGOSC~!bDe!j$_{96E~YM-Oi|u`EU(fRDjE&w8&L*wdd3S~CKITc_)1d7"
        r"PLjD)TR;7OxirjwLEcfcOuz1eKtGvFC1oz1GyBS1io>DN+2M-X(RbTfQnrP5t`hX9Sy3ylbRo<1#xPS-_)zsSVq|c_VYMj<vA44h))D@YDT->BXEoj7WC4FjCyArb&v%|BN^<>XwwE1lEM!j^itf{{"
        r"#%<Xi%FqV>p=7*~$eN&37-pSS3^*Pb!Gh66c$xf#Wy8#_#D3c$ypHTeVE>@keV^g4)k7-gA6OQMr(v=;<S-E}D><)ILIq_FOY{zu?45z#@^2+)j85uFq>yicb+`(-5J+Ov(K{I6n~ihWVXTEzT7Q(q"
        r"PNfh0-=Ln|jdm3i<QdjtYtTB`B(l+ZqAjHUjn_trwzR(9N=>j+NxFX=E=a!V3s_;v|E<h9%15{xsLU*}9X7cPl2OTOC)0CQ269kjv@cQ~I3yKX&dMosrW0)SpQhQ+5XfYHCZ#2DE&sM$OYyZ2t|)S-"
        r"!vbTJe(Ew$@u1&)8OxWxmaMZXsXp`-W*IS38*%!-Y?JhUHN~V!W|)>up5Gs9iD*UV>x)(3?@0sKNBG6V=?2jmdfQ&fyj`p}vWFD{lIUkkeI1<3d3CnSEP|Rdr+1@cF#krcdfn1Fi?P~L!5(YAvKIE}"
        r"XC&=*0g^tLE;m-Hh<_!`cp{G@e*>9SkG+HJ^8PDT^o<OYGuA-wOB<j{u*qCT+DMMt_;-;y$0wY>`4slu{}sJsXFNlkw|O~M*O!NEG^fbZT`$?OA-*krB`+I*#=t6<)S|IkYVZU3X*Lv$Hq|T0`S_3Q"
        r"_br4&b~KqLiohA)LAn#w2ix31`U`;M<T<R0@3LctWW-g5DKfJ9-iDH;Ptg^=^7tIwHlEVls4x65J1LXlgg&3@lBth+`iiX7EuWA1VN%@w%<qu2z&B>tv&mKeMagRWtv#f-q|i=*Fj^YrffeQ`srh95"
        r"=vNttqJ{K|+C33Mf4HWSU)C#`ATOY?*#IX)XQMK!h?c|E#I4MNNc%F4vwZw34WQX}A3D(e2X6AFbetFjbL_k5A825GlP6Xlo}~NGG7@hVVE1??^23(`$4xg)6$|AV=T%mNsYlW~a(4Xk-m~E8_Ana3"
        r"2lI(i@ssQ#bfIq}w6K#&Gnuvx^f5FaY5*(EZKS-&40}>%D2UDvR935sZDfz%L4KKGl5>{9Y~!kO77805sV1j!u&*axV)vte%@$+?`qwT)xBJ(_3i~hVDk{NDYoa`r6!QpaAhJMZkA^CdXyYC|z<<MC"
        r"{S;&~chk3$Hkw&(G!cl=OL9(KsP3Ld@+<S~@-)A_4<3tIwjkF7D^P#fXq_f?MIPuD2&V*vN~O&pVbW8##MV*c0t1{#WMid_IMkZ$@=b8u;|FL=dTG+e?k<yIIcza2<HPXWctC5(Rn<&cMcZ4O)QbEy"
        r"sbwz{X+$xQT9_{+4_ybr=5De~a?d{dwVaz3)@m|bnD}LKK2|s2*Ou^Ubd&W%MADnSZrX5OmPUJzLT+mXwWOP@w(}?*VT@5)=68MwOAn!%8KUNwg#QoM`BpMU-@>x+P9)mf6V}+f$UvdNBVGYzfG=hT"
        r"IWOPw-o%NlRiLlq5#K^*=@ZaTdcgNXJIZ_0<-WVn#=1>w$Q`^g&M1>$qfDbLs4T2@WtZ*6sfO}MQpai`&XW83Syq_$l<l$yMA=)(I3e(UYXQm&HLQMePGj)cv`h4@{~v88uTGbnw?sGk)0a)|hte~F"
        r"2{7BNPh&-Km~VMdO_*dL`arHUyXP($XIx|jc|X$EPT<qXM13U7$!id|e}}x2AJ$OPP3FL(KqAS70{E3#MNZgrT;;`kN%Z3#6O{xq)*D7@(RTiKT2bW~sph>vggu${6WK^NqnOf^bTf0Z`r;RqcEyrM"
        r"fj8<PG?<h#^5cI=FaKb*5~@b#`m0L4|D>hGEBVHXC{C_#Bh4y~z?APtLrRE`>Nd}7WvKR_D=IjRk5{K#Wk^f^3>ZN)y_*_~ykMn$mJGa+4l`DYFZ5HOhxXC#OnaLvfSIKvO=hwh(+N^>S(28kFFj3y"
        r"M)0R>on8a!Y>)edvxTJW@&2-;zOj+DkZq>Ad0Y7k@qyZ`AleQsU6<$rJ+t=8u0o@%*StNg7dWaulyjWNe;hVhMQAV473$ip&`79lewVpf6|N_p!NW)&J-gZ;8F0mTk3PT)b11DNd-HWq4YJgjD%;c>"
        r"xM0>&5}}q}klmIUImP!@reA9sDrP}DJDcR6tfqtJ65YX_R7e5Y4>mcU@P;fZum<Z;)acKKp-m9!pDX&%QTiU$u;a)mBN5GnhLVYgNX;HeS}EQAqa>TJg46fj%#K!k8|`ULfjm|<WjUnkOX+*j0j{M_"
        r"Qr-4@QpEno)5y<24mHs}Kt7vc@ULAF)rIBeW>Q}SLy^BR<bZKmJ&tOTJ%K}b9Qh~ESe31SjP&Iv_3b0F6&`>%b2EA*)1)`8Bxb`sS9fwwf5);R7c?_xDM4gzU<OMTPvDsUBV@4p%KiQet?dxGm-j|K"
        r"x!?Y9$Mu$PW6}PP$Yc@X1aHIkS;yhF-U5Gu8+uLFU2;E9f3Mm$(AQ=IQH2)M$H*N#mun7(*49zf6MW_^(ntEsvg89S9~#OTJ7vU+Ft(Yu;g4y}z%zJb{Gk~o339WwvRE?u7Md*DLn(KC`b8h5rrA-X"
        r"lKo2N-TgooHO}5c{Qi;fpLI_vq9ClZ%b<!d-CRN%2?ctk{Zs<*P;bP7WXd-+XQQQX*)&O2(F8Vo(jm&g?4{TQWh|r|gM<1xdQwb+?EdXAMmD5!qK$M}MP^hz^B&1Bo$6WoY*dA965IGbI^1}zY=a5L"
        r"37KN8VNjr{NGFT+Al1p&koo2Y6b{9uqji^lz`eux6gtzqEH+aw@4)NPRaRq|V+qt9ni&=7Jy8rMxq?;3H<Et#7k-?C>6aL{N00&*gG+XPlmkwheWbs~;iNY!9Y>Tna@pU8<fCs<Ugcj>!aJ2s7a2$+"
        r"tDO=?{N^9pLfi+JZ!l^`{+e9rL~LFdX@vUj(`w=xwB}W0YkX|<rFldo)Q&Gtqp(2ZNGX34I7>c@Tc{4%>uXFF+h1u1aTAJ}Pf;R_G*{7@@~m>Xr<0+mI?70n88?(r@{wmmf1zdIk0kg>w2W8{ik%Z3"
        r"fV)N&nnR3%px+v<rIkcPR8TAUcR^S3QZKH4L!Y3E|E{=BcPYtsSvpj2ryP)~ElU3pt)RGjuAH+5W({<Vt>T>}70vQYVXe_=xMm%fO|QFd(5$kBRu25NbJ6nr7cWX3=(GKr<nU#rLnLdj;%!g|>8=-L"
        r"m&yk>6H8*9gF4K2L2D+W_-Q6QBghTYW{+iC+aI`vfy~u6vUO+=bV-k<1wglp(h_Drso-ZQMdtSg?==YG1?e35>{I4@Nkv($FH*}TVTQ*oMoR+DYfNI}dB^|#d^GR{)*2aENi+{unNyXmFjBuuLC(=)"
        r"cRSh766`M|O*&S9M2lGaBq<gc3p=f+a#o5$7h5_nOfuJ!CW1j~+;7~2fZ<}p(NCys5ap3nQ47h}<6ysQ2y@AM&TZFFUcxFpmEIDoV6ZoW){uX@ndgxV)870|3dk1q)%73lfudo6UIGV`OZr3>icY~}"
        r"?+>_Qx1eq0EqyaLp|$Ydr1FkiKr?ST+%TA=`c0B7oXQE<p<kuv#AF!m-wdNIQxZXQ=x<}xTdL|7$tTJ}ulSydn~g=Ec@b7La2uz>Wuq}0^S_@D`OiuU9;*cN=j6AZU6}wE|BrhM!w~O3{4VWn{Sj|y"
        r"Cef9TqsSy^6pXYhD^sAR(O)*$+K}ca{DEwLDYE@#L%O|?jQ2eyeWhxy^6D}T@0im`W1-{qsg>}1=_maHdDIi)9KS<X>RWMtGz;8%27DAo7;pdg|E<97i^e(lBXYv*DJ*gk1@lcLmv0GV<L}5sxvFB;"
        r"G07tht&K9j6{zOxhDJ&jscZJ7sk{qsOs51kKyPyj{UaJebIYN0g@#6D`dHrHQnx`GDk@(^s!GQ`OyY#F2b1=JX7J8hNjl1>t&(ca3Kz}pQq8~ctUt5W#%Ke%Wo{uwm2)`SmzylK7SW<IV>g(W@MOLp"
        r"vZJy1yUS9Rl0y1wc1VPgLS`hsh4We2$Qra5U-1u@u0F=BLa~@9-L;;w1h==xLxSjrFC{k8?utCLjJ^&3f->?x#>+-lFfdKjq_Tj^Q@v(<mv`9Lx=x0Q>@eTGKsrVac8dp*E@mM#8H(H8l)3OtUrbY^"
        r"XO0S3(tSJf82*XqBHdn1F8ZF30kXjy<yBEBI3#bPnegMBX|oh39TKRgRuTuu5<|hG&>SdXI3*hz`fu6Qd%!P$PwbSpK&`T598zS@?qwXd?@NNp1^-wpqzatYQqn^hIMstuDEVewqx<<c_z~C*n~;Lq"
        r"NER%s41xr`ha{--fc5-}u(y*Mb|kzM0eb@39%uq5r3ZJBy=T2V_sp=<>?L#IH(s1niOoTGq(_}WE1;02OX6(+*lKN`A+w}ky!L8R2W{aX50>*%3>B7l+t#b%TQJp_Ow+|gC~b_!O+{mvY7IgIVJ)gG"
        r"N&wPNpc+ue8Y5S2;;a5C&`>EaQ)7kg6A@sDf+Cab%{kRz)SYbB^WpvQ*0?G=ax3`mpDqH#kFxU>B*u7%>cJvwm1I^E-|}{q$-5j%SiwpMm~0fK59Rs>>xq0XAxP!D$a$+I$^@Sz)ixGCa9!7Kr6bv-"
        r"*JTTY33CjB|M&a^W0zFj4r4e~rCxUUTi}9nMjKmRm?+;lkc>8Z<B>9{PFOQ!qpE84mCYg+m-n?mM_{uVL<4*XG_kIuPf~NMtiN)X(+!i{5GuR~6jrkFVPt^a3%-b8UXPp#l!a)?ryWH+zF=oTI(}hR"
        r"B@M+3tVit+0?|etWS=5~0^igCs!a0xUeGXQ2t-;x;k6k_d&<4KQ;JGX97l)P-<52nM_>;tfnGvTU^sateE6eX3#|dm$VDqi0?YYZ2@Vo|_D=HQ3SX?sZH-PBbzq>o9$Lmmc^uA>JRiGk9+Mu{LQkUk"
        r"(KxuGCv#QOcRe-5zC^}Ztx+SGY#t`<WhW!)9oRw1+3omVxT7DZ&&5zE5=fD1`VX(M+rv2XG^r>GKzRCAZ6t3;qeTVi;=93u`AE`Iq~J_{A80XrCylcmq=mjt_U98Y#(#m#L-DwxJss|usj_`khhu4v"
        r"SZzrP2kjop8EB-((j+kzrUsJWwm6Q3om<X#bMqXjB->52_c2eSoh3Wn^#!Zh`AVr(9fx^*;x#?bNAt<FwiTiD2VL(jNvSL($>}&q%IN2rlMf=Vt+FU1oG^RHHXDn_q+g*|c{B{-qoAPCj$V~(*%mke"
        r"@5M}f%`OQW%}Jz+2;h;%SZ<TYg34Y$lojArNGtIS*MEN?=&{JAJ`H?;Eu@ZQTMx=Yj(B6}PNgl}HySEY(o6c%L1H{KNxP>O;YDaI`=OEyp8{Q3PIMS@2AYy|@d=->>qvKLY$iw+3x~#WDM}R6yx$$M"
        r"yb-Hzp2c4f$Xraqb%-}W)qUt4q<Tw1d$?z0q_<HJ95yP$2$@@}%*SXwd^WR6QfUFiwLvtXb@fK7#$!kZz5ta)C!vA4N_h<FfxL|UumAh2DQ<k)V&smvg1=islt!WvG_Z@HZcxX(D^I*Qto~&v7uBjL"
        r"pSZyW`zJsVl8#>gPYeF{VkBLwWZ^$aq~2JW1$V4?GEY)KM^8P}gq`A(CDk7{w<@dQw0?$WmJD)C=lm<lDBX4y8DzCVVQ|h|Ak|^u45^vLMi%hZ*7}P$-kgoq58)eV7chM%egmH*wJt?dVV<8r0sff`"
        r"HYba$^fAi950OE7W>_R0=coA!HG>A$e`Ks6P{^yIW&AsxWaMLO`2_wStz-R%ic89TYz|e%%6Xnev22++^#)2tzJ=tnlleIkD;OU`R+|Hq0RqEhyNb-GBW8cnR{X*L{Is=-Xe^zo-@p#yM#IoHaQI5m"
        r"Axb)aD`{jQY_U=#%~yu9o-p=?XCq*TDa#<lSU{gj|EwfQh@o}3i(L}cfrFB2stG4Vr#7Q!{U_CNBASe|d!Tg?tvm5usEo>?(U95q7W?u4{?*|ax`G!QzwsdX{6f}t)JYQcNx7~p@WxYEddCyv89m2;"
        r"Lk;^0`YO9#4GSxyAeYfel2COxC-3<<&Tb!ok77EWVD(cPOMNf1Goqrf!yG54+>0HOSvIiA$je{S`hg?(0T^gB>IYN(vW3&3N?EB;L(e2<`>VB&OqJ&o>GO(6T0~6drRXQKtkMzoiBGc4jM16cAiH>O"
        r"-kSVl)kGnXYPOMU{etJaQuqaWE%20G5iev9$Zz$NH&WTK<>}Q&RZ&&QWK`qJ$v1PXxIxaNvb;Arp})s7<=a}w##9(aTEoaN@e}{&>yH-migcP;LT3F$j;Lk6K?$M=jF&sF26GKTp36CS8i-Iz@~)(_"
        r"?c?J}vM9hSkPT*UrMG;>A-gd0;$LPtsprRdO-v)lXmN|KGOpt6q&u2{jzNOYP0~;b{%uA{aw=~nl1{R*Mx;MvL-@aBv^_*Q2-4}qNEi}GhM(d9er^{>jbWO3Kx#P)+(<b}2l)$V(YzMb_++X1S9($W"
        r"9v+BhvK>~|O?=lJO!}dl*k$*YoqUKjTi)zv^SmU791!a|EB2Fe#vs;;w<ESaS0?==h%sv_OQDR25gma9f|XmC+Lz$6SdPK2CH0#R7RjC(Cf#`fsVsAhB}S`n#e33NpMx*LBs5Zb=Y+rt;U+pN%omfV"
        r"Ml`AgIh1j71`c|j(rEq>LadfbcbFtnW!AsaO}>=~k(GBQN3Ci|llj_O=EEmE*7b-)1%9&TVkntu4V5=J+HfoLAWqbg#4^<=%a@QU79tZ+5t+?*tZC9qcUj9(HmGj(l8OEqZ}9q|xH*~L<i}ySoN7fT"
        r"ax<&25&<2>PZ0tUdOoEP??<}ZgW!Y6#cRs$TwCcUVx(slLN5H$EH9n>5q|Rbu=+||A`gw+_$n+wB~X9a`PP#pbO~QEFG}ahqI42LklAyae&=tXrmZT2VU@Tk%0Xn{2>8Sl{IATJLU79*MyiW69O^nr"
        r"n0|w`5beoPd8hs1ov~Gk1TKWA3t9F1xUgi-A!r5OZub%y;ixrAu6+$^E?n65xS_l`n%?0@AS;iO`kQOTpq4ONoEN!ec4t>s<Hq(hcp>`Y!&V)oi9DCHHbD-!V78ER^9^@Me$H~B(&VrnjAd^^Ve&q!"
        r"1y+iy#DgmHE+ol#AlI5n8702s#=gR|)c=y%Qk9CZTRaywKB0pcNi<ZPmm+7ZP<c{esI9n<r+JEzAG%G~iYQ5IVW=$RH`hx=2P22fky1t--i?g1UP%(F!pq4Un<!QC+?t6jybkpf4{(}q0X#F`lORcm"
        r"9_y=YWoN8dlpAJ?yCMOXH!8|(oNY%yj3~oH$OkiA>g>7HM0WHQ>t+aPEzaR3Z)XI}5l*$Vy^8Ea2`GdJ??pOLX$Ui|`><H)DMrEM)F_qk@-)(Zprk+^ksBR_Vu1+qL%hcU>B<wJ5UM2GP?dz2tfcpi"
        r";}mbq8uNEZA*}*g)hMwOy@gVGGe|OgWCtP;$_I!MaM?VIR>E`CO47S4tvxNNcUF_^bn=;(Lua6t*@NobAwQu9((xHfA?L(p9Lej;X4BNpBiYv@%F8^woqArT?sgc#WAO~BHm`dU+s&JhPv#nB5p)rm"
        r"Pz(5|KL(5z;iXm+R188<2RRj)ybb&gt*&e!ZLHHWr<+MV-UCa_ksa^25r?;!gUCU24DYe#iM+B=UqiLw5gIAE_m5`~nPFsN3wc(e+C}9wzcKqM!=Z{$P$igU?7~Itby6RraVERJ{QMj{3<U#{H~t-0"
        r"N>$klE}$)+1xv*PxtA^h>Fgp>&TS<qhpNavu-{uS&`<3uPLf1>K2$JP(%dM&Y(gUN6JL`oy#gJ=TkSq_@13kg(%mkgmXd{HJq5^L;}|{7Uqea$L9~RnRwqegS0&{WeGe{XuYo8r7Q5|+LW9k=DruU?"
        r"Zjgli{z!NuGC*m&8*VG2@Iil3eKy-K@{k=?Q;0Mg(UMZZ#o&vT-6CW&nu?EEQ-uf5vNlS(zla9PDM0@Hu-;@;@P3eD{g!=gvE@OfVTO1t)f8%s!-MS(@LM#%8KpiyO8U+tsnaR%{sw;eZIdHHnDmxX"
        r"2Q?)=pH03aKXzM-AV_H^YC(@Qsz&e=<UhL{tt{!ScR-h?djd0FSdwTqIeB^Dnw$AYYp3{lx*YG&i?ZV)4(eNH&GDoYdW4tQbtU_~2YFhOS>L3;A@TZdR)WtUxA{srhrdWR(F%g}C)i`%gOg$do+jt4"
        r"7|gKiL9(1O4Su;&rEm5H2S0>IOVV%T`9<&XL?~#TCWC}e@=l7r0sLY(zGhXG&QSoh7tvVv9S&f%yqHUf-3Pi!@^~*A%Q@;`SFr>PMRRa#%fP#>NR$JXpaC+G+w0U^MUU`Xkk8god8lHIm8~#AX4h0>"
        r"KJI7_mUq|@mzKBx6Cbe)AP@G7HZm<|rrx0M<;`DLmdI|iCa@3E#6*1BE&xSPRmuLJe3>M3*AZ<<YbD0WLEWMTd^1BWC+Ufn;H-8CoVS)kBx)kP_G2Jay5$vq6sjt7tdcU{pW)K_3h9v(;gRT#72Z(x"
        r"=ySFTrl=y<JUlP}o=Rp6wVTTMxs8to()AP?DIUWms}zKq?+8W=sqoyICQo++>WQ0M-|#1El-zS4aTkv=UYJpY${zaD!f?*=z;tm({KfmMd3JU9Dk{s_?IoVzm$I>a!dTACDLg54Ijqn#uqW`$$_r(z"
        r"zi>;QpM|?y7LK$lKxy2=+mIHMx+x25%|mb&^_D(9#3&%!YXS0)^hX3A%^2zP6g0W(hj@VR1IY*v%yIG*x{0UwyZHt`vr{m_yMEr(Quulrqr?dy5B*!nS`>x1qMK+09-O{ecBOITi5*LdNgqoK+>|Y8"
        r"h3v2q@^mWUwcaC=C+b0FzErl@ulSW`i{!$)Fv6N52`o)!YCB_?++#azTiK)@+lza+muoz|FSF{VWPs;b(<j1P(Gy3@Gt7t&8V%r~_=OwUmE~C<$3x?esegDnd9B<RTcBZ}BI%6w;8W;d)C3oDWn%+)"
        r"UJ_$3lPQ)_vh^CcDkk8vJP)`;e%#bwfi#Er_Fze|_izPoHTr@tfUQ;q(nGw$1B`}JWwmi3+k-99UYx-zTs7%49to$F@iI56=-uI&Xermlg@R*@Vz3@Jv5U!7?Zwrv|ILu59a6d}Rhi<+sdm7h<Q~W1"
        r"2-xL+$OIoj+WTWjWw>FNB2Cc+JU)4j)`YH+eWil(Q>yh5EX6P4@~S<kpLYcdC%Sg36SzT2nQ63@_yT?OCZrg8fsqvr?a;s26}Q>ZMyPB>V5nLVttBf0j3PzHV~j{rSUHUEyS}ovd^1Tkd(pgNEg<6$"
        r"{1CgPxBn}%wkMvD^q4*16G*bMS@eK){!o$+-NKJhCo~9`@k|r#=p&;8YmffIGv6!n4*kX-&FVzRH*eIp^P*&!eNwtWL1-6v4WGp(eBAB|Sx`NE$om^YA)~zvx5P($&&5tMLDy*?bR60SCXsLGDE?yv"
        r"6B7-`mUk@m$X;LA8YibylApc|(#2qW)v5+LQE9v`c@C{f!uVIb2CK$7UW+_2v&b&n8FuP#WRF>ar&|-D0&0m@_)3d+q_dGgzl!V7RIf>9qFs2e`3iQ*ovzo{a6@|G2~tz$M-gK=yplQPwW`Qz4a3I*"
        r"YeZHk68Hpb@pH-lb?^*dZ`vPrnHOOjYK@0lMWHY*=3fg5vb_w%rSQwZD)GOcR^_A_QDsQ7W}%7rp1B@&plaA<aNZZDSb51baR<BgPLe~KVAEo9y&>5Alb6*MFVH?xz@DuLJce&oPU7CYk(dXU>@C<9"
        r"p{Ns%NI%F*lDbw=@)ga%Iqh~(2On{DM^{KR|BmiLf2)mh9?#@Ml?gc7%ptbHXtY^+SS~vQ8i1oj6;u-M^BorT$$z2(8X~jl5L$r8n7818R7eBU&nL-eR3%g7#J9Hp$azk+GC>f^f-if@$R<2fHt$W="
        r"PqYvxa-=lDb@)c<M5XN(_`4`3KegJ-0rkWZR2(m|Qn65ilCq)2WFK-UyYLn}vsfihg2{bMaW|$JNOOJzPr)ON%{)5^phnVzuiJmccpQW>qDnZ_8YkR%k;sfn;I774c!{goEpZmy+!rNoLrJs|b(1Gh"
        r"L6nxi_ldH&usI4o+0$?>+`<@&qoiy7l@#$ww7^*qLYeR#bG&5483LmW*l!=ewd{)6R0<|-C#RHyQn!mxJDeeqfy_lu(PZ4io`7c{L)65X%}S`8bj7TwJPy@$5sWUwY&#rki%0T1zFVoNnQY4U?MgU1"
        r"0+a`b>FIc#D26}S-Nhx;5SQX(#B01nFq9duHy`5p!V;OW)6{@UzPW_T;V1TdG*_I&eeAq4zk(1~Hdqft2+EEN@OlWNQh2^y8eb8)<a#h3Zf2FdJ6>4IWBy10R?!H7<fl@UV#ZAzP&%U_N?Yarkv-Yw"
        r"4!IbC{_iU-qDt=Wt^F|*!aoL`cZ|O<DtvaJU(ePh=Y@YplP-LFz53el1>qUzG~OJ(|4O#$M>h-!7ytK_8ZmoRa?<VDTdwuq-_6_R^nc;8BQHj^`>;9uf|~JclLIru%ldZzdU$-!|M&R?U$5;hIC%ZF"
        r"THjf=Y>{tn&gzwvrOwbpH!~_#Utv#7#DMHKzvf=}C*phQiA{4aI~~y?PuDEDA3wO+zl1YXt@$RR=JDHu<~+F?p-0VqzoW^I2=YB}VZxWFi1LAUAD-sD9?`Akq48k@Hr#Zcc~^P!_<J{(Z=Y1If3Y7C"
        r"#};Q=)TK>qMCgCF>i7J5`DU{<XOoU(y?pcZnGUSMmFE$E<{#>_V$suxxute4qnqL)7FEpFU=*4g{{POW)9+XH_ot5upWe0gkNk@khL0PurKHt8JUr&Vsr`m_J$Q3YOa5bY_ty~_{_c&Om+9Qi9+7jG"
        r"Wf%7%+Kw*&aC6T;5k0@YF7_mGV)){^seeY-ZXX_~G5k^4z9X+STc{0rQEuk{_n!avYrTAnC+_ndyr!;ouUo%s>9v{uGrb0f4hUCU9nLv6|L$w8$KO0yvj5|Vtjk7EK0fwS#K_Mr$3m$c5v}Sq-Sa!~"
        r"Nkrpv4GUISc{}3!vAAEGyTnG6TYG&e>^&1P`u>M1ecndhd~%+5dR6TF%~q4I6jj^CMzq^?=hTmqQ^Q+5Ua&5IvrX5!eR?`k>)GMj|GPI55xgz1cU}1V?8U18BzJCh=p9w4VY!bHO@~Lq<K!DRo$IIl"
        r"?UVQ`qUTfn+3{N2Zbnwn*Up@JAi}YxLd3Ex>m#n`OkZ7j@9vwkT9->%*z#k<;CFuyPkkI0(X8+b{G6V;IsKzqka^xlw0-co+PRw_B5qebn|1KmpAiEKO-#Mvd3du#`$zr9rEHCuKI6~MKFK>Hx~OOG"
        r"|9N)*<_jffXp_;eBYJzIo8&!^5HYC%s~6Q^Wkknr2ZuSz-;Rj5AMgHI<NnQ}JDzv0oG~h*t@3i#I`{90BZCr;U;6*`T;=~z=v^2sx)RdDo2-RMmdH|*gD43hk`QGn$(|*uu@>PH*|V>qF|v;tU%QMf"
        r"Gh<)IzGRCorI6PT?|c7%^ZA_fe4g_xN6XN#6W<KWhq2u-rSLe1gNhQH^s53+^~0QnGBVn%g(_)}@*Jo4U{~!Y<=Iw<IA2T$I`3%%u+2JpMsEao{R*(?1s$Z;_KGWx1)%tCuEU(V)3A73DuVrS7hGP="
        r"iYK^I0edKd#oGlTC*6Q`VHGDx*R(5Pk!*#x0`L5Sm>W>b&6-CoJqRA~NUgdke1(r*`9|TVgORBCwA;w(6hyJbNS<IM!bs?eea;30FrwmBAq^uS$fIlZ<Prh3!I!2V2WU`iwBX9+7KS9;YnJ|s8UT*K"
        r"Q&D{!HITu@XnpBwB<AtsSH*Y*Z=wXfexLoZKunp?y*^nv+`s%=II^%m=SLzsbS1YtdhY}b7OwlBaLtD*Ywp$PXB5yW@34s<cnhdr`{m_s2Q<FfCQ0@S2mS~3Vv1`ysCG&5ovl|QYU0AD8_0Zvc2~2;"
        r"`HxZPz1qbM3Z@(uaMnuQ#1drXFKo2FdJEw?`EToXE&$qStqaWfg!1f#tyY)@A?3ha+;&A9I?%r68Gu^AD%FCePOTeq$4++ZS|lQ!j9d@vhDP90=3ZBQ)eLgwgIbp>T3|L_dA;i*9W1OBC-0`0!}rd5"
        r">3}{e@X<oka)T$~YQI5tg5V@Da@RcwqE8|d`WDBEVJyP1#mh?7HG(O==OQbq1|p@$R|oAr!@5VS`Xp`u99L&u@HOud7pb>CoT(Qq7p8k2btS=F>xcQ;zv^HkIDRBWrVq~YL`2HUSE8jvr(Yol1^}F~"
        r"#Xm(pAx440K&O*bcoA#P@WZhdoRof9{HHGh(reWHOs0yE>~l=#24)yMmw42NcKJk;S?NtWTnYkZi>Fv$sQ>$iI|^e8rzpvo`V|#>>##7)kX~B24j~oeuh(T&^g0Kfuaf`7W?c&cZmZXHq?(}It70F|"
        r"wPpw~Fhd(YgHWD&NiK+zg>dCwTzwXqK>JBjtn}H%N9?1dzDh5+Ch?VW`L@DWd4USy`vpjqL=B>A4T7UXq_NIr96Ct47E-v{3x;p)Iikk=&_sdc)9(dY$fr11&e0<SGJh(r&fe*S0U_K<QL+Q#`SA3)"
        r"%>5~N<}ed4&SVePN-yeLtcJnqO2&1gkKI5%wR~!9rxoUA&yI$ZNa#nj$<_WVA5d1@vFC@SvVi-Y<VC5PMo4(KMKhd!3)Swp4XXbnXp6Zq3%L~_PUqC08^)!O7H`fO1P!2_GDFh+9t0#U+x>3?Ct!ch"
        r"+L~BK3flZ;MUENngS#f%b1G9AXx!VB98=y7ta@?Ah3D|_T`6((4NorYaFwU<`L_XyQB_bTt_587*{TH6#{eWSN{_zeprMh$2yg#l;7r3AaA$;~I+Qa!EjABTW^dxUwnyP^0<pP`+K+G(fB#gi3rF)5"
        r"g|w9!3Y@HI#I^I1VAEOri4Si-oTR?KK6R@CVn%wHJJ((#j2G8nAukbHE6v9VL%Tj$%emGV-wo3h1x;=;9>|h`c1yRR3`sYa7S=M4fT3Dj_4K|vR1#dUe*ZEJkkJDHoyJmlm@)lDGcE-MCCliZ$JfF?"
        r"KHprM&vn4$UD@v)diBseoG-$DbQgzVEgMelY-reX@90=r9t0=(X<Z0d08M@KB!X}ojA@X)tO7ry##r||4jkEt@Oh^xq~QxhgU8jk8};zK%%)83X*~qe_17<lQeiNEM<G5x1*wWpm`-nW!0ngc+)PEu"
        r"(8^+V&G2v|$TQpvo%qoT>5nFgXcl<nE_k@LGMxr766aaFm(o$@Z$DwRhR?v9iu2}4YJw+Qjj|bynMh;AFtzhx3<PghqpGvrU=}O8m*+$^uxCULf5Y~`lj^lx?*V;Gp-4K1Qa};$|2p=kfj`FMdMJil"
        r")1j*jLWsu;AJy4!C855#t*%cd)o|2lttNrg3iFXgXYf_^z%o1jqfDY5{M+UTqsJ1FH>1K*XkP`i$7dAC9c+blb_P}t{RUwDvzVqe@&&w96PU+3Gtdc*fwZint<cFp$RRwd1xGhLR!_Vc>}@B`HyIG%"
        r"|9|Ve+B465Cx+-<$uBQHk%CEMGub(?Kb3gE9pcjddPu~rUv$-oYC_C>PIpuqx?qt<J&Y}76t173sXt?)!nH9{tzSeL)D<sdu-MOtW1_?vD?@>h0n?f2T|Qa!h>fhVWx}Dx_r|W46EJ1@MqAiEo+z}H"
        r"@SQdkOH|$-r|8RtVz&Rc50R`XTe9$sNPUO3k78~Fb$VGs>2N)o{*?QoV5$zW6H}h%70f~jPF#kWTniR!+r0ZNo8UjCx32^nQ;|S7!r@i3VWy24&mT1lJ6qh_2JO?}-$h|gv~5M3x)uLqew>C^%^JdH"
        r"_#wbje6eTuk|DcH>K9V(L`)|Vw!%Nvp;1TQfCi5N2oc7ePcQ6;8m)~H)%Z-LF!MXYcZmk?mv6fAk{h5%E2ddHx*4_o{SFs*DIW21d0kWKoP?(gXL@VRx}n;Y<g|=!gCp0E*eTs;LW-9<+E>4}qoQ`~"
        r"yixrWM7@5L(5TP^HMzPffio3g|D^o8=U^(DQaHwz&sUAiMM|p!u@fMbD`HWSI}f4R8rFVqBVhj&(|FR68f2b2qb}z575>)MI=#7@>l&nwgm7O;L-V#@=uA6!BxAIgjP-X$wD9lq(u#CAWnKSAB`Xec"
        r"KA2}w>c-%WI<H0~OF2BxJ1!I`5(y>v(AV6U&nV%I`i;I5Q=qi!%AZrx1%KZViT!oB8Agjo&&LiEP~ht}+~?gpOd}$Wot7DgJ7Xh@3Wumbo{BGAt7?JyW5V(&3@wQK>iOXwA^~AeZ^S!Q(7{D3^yGKR"
        r"IRL$QUN)~{G(5xL;6e(AH(DDKeO6>}I9s8zEmsXicYQQ%v&MkTOHANNEkq7-hL)jUqR^*!?23D3J7{POpNqrC!Ul4odhMM8LI;I4oa-|z%so|8xKfA6_|S8@cCAP-FyO4vg;A)}*cX(s)D4cDBmIqU"
        r"$j~01++5w)grfCuNT;a_MVDmm;S(7Hi7#IjQdGL(A%qw&VT*x~%Tjz_sun#=Xx<~xS_-Y2&KfVnx*=hs=A1Hd5k_C>UmcjOMcIOerN0Fl;V0W|bsxrA=!zrp8d}yN?)S3XeP5?RG60YGqrwsX&*qTd"
        r"#~fhEJoF^lv;lGp{zzD}w}G;Vkg44W6|}L;^K6F6@NMBB<*RQVaxcOQGBVUb1zUcZqX-4`|Ff$1HFgxz-@9|a8ZHI%fQx!93Kb}=Bg&Z5xd^?`#ki4f^uP?lov9QZ0J`!&_Oz#OL1%*`b8}BHs(M+h"
        r"`H+we+ZQp;jczp9S6z}Wh+hT{o#Yh^;W3dR*xPC+@f?xye|qJ6?`2QYEiC5rH8RaM1dGvV(y(c$s6to$mAAyIiJ%^AIX1PMQ#Cx+kG@#Rf(@G@Rl7(!>~yoGcsqna3uqXqNyovHp)gT`Z!Ge?bbxb3"
        r"ya&QXk2BnQNQYaJ6XlK3#bCk_q1ri?iCj-9ebakJK(Bo7{%$|n1HawaS}(^8K>yJXHQe{Az@Wnzv%FY?JoqYKJ?u(G6=8+x=T3Bj%w}J35!)i5hSuS$s1${yKO^K^4}v@=1u{Xq7uMc%sf(88!9#X^"
        r"`HsbLxNpvDL#W3i7See_4JiZ)WrUuvF;al(#v(~*E)VvIB+3zKlMs<az0QU!gKKF`5=7@uh{2iFLNg&BRi~A%ULNcMCF3F4mmDJy)ZmE^53B}3`zs~~ILc5tC;ivzN)0NWwUg(6Kn3Ma{lDg$2Vh$i"
        r"Uvo)24U}C%JKxJTqvnNBLl&hvcoQ#*U9andn|}^HzTmk8;jF3o@lvk;`o?xH$*S>qEb)OiofmKRoLCQ*tZJ82h~~?eB@~~=fNZIWQMq6P5EXq~d-zKL`&&V4QHBaRBK&p%0Uts0fq3MWdmM0OPnsSy"
        r"3<l~2L(5EO1gFL1KS?`L;fD{Ce3a)9NL3CTc-@!<Q*z3`*LTv8e9xwKQA-{aMOhgsU#G#yymHn%k#2B#$;L;RF9pN(OM`#LNGM%cC|}bn4&<&s%`?yFfXV}E{092-;I^o9^X`NbCQ$8_|1m~a;@Ll}"
        r"+phB&#M?R9d@V~6|K`V|v--1lBU6BLjm-B!Bn|!Md=S=)_XP><();%f+TqqsIn(5hJ`i|&^Qzsk_h9mKdEv&@3gnq0T^OvB3?AgE*Y;g4FyvPezG^lFXUS(YOcFi-TsTG>sm(@b$K4sVxP4)VI-CFa"
        r"Vmtg3SmfWz)(^+EB<|$q<AJGl&QK)09ObE`36*Roz@T~P?TRx^;8Op`^6vT^)E+VQ6MO0kuYt$f&a)NWOEX3H>#NY{m@TG2rxp^TrF)s0mZ5a^rzQVx59#mw!rFtYK$|j=Zgk{=URbU{{<~VZd2qXS"
        r"N`D5fzsVKr)JlZrN~4Zp>0ET^a8A)Zws)ZB#1{1Ad=vN`33_3cL5G<~42kw9(;#UN`ScU#bcFpmWI1LS1;vhk*)*~?fpK!Q=+d=8h?sJ)+UrG!-o&1P<z4;iW@k${(Le*1I}<Fu*)t&4D$p)tMgeUL"
        r"hPSF!vv4hPkpZtkf#a1aitO}Vp9&tmbM*Z<aCTx}U*YHk)ltS1qq}oqKdRjwq=sSRLrqwLVHfnh^|6%{AA@)Bin+#y0>2z>aA}fLV1r+_-eRVKmB(qpPC+v0JqGK-=3&@N&w7sc>4KMS=kK+MPQrI7"
        r"1MXA8JrHgDM=^$-244pal3EG|V0J~|V3{Zd{$_WR4!$!9`>eG_d)5ZQq~n^`{x2QieBqJt4VFPbTDQM-kazoDeOlDUgK_vBCEz7pNCn<Y7>Br?cBt{QP8NC53k$!?^0r+lz`<fHD4sM4&uovo86EC{"
        r"&JoA3`I7@6*r~B!TzL=<-oujJ+PlF1VrQEt?>HP}mCiEe>xQZlVgmg$6+Hai8FRRMA=M_*Ro#OEv|gg#6V*{rmg%ou%%K6R;b8XUr!M%R$eCkJpn<rj=t{p51^x@oz~#6"
    ),
    "b": (
        r"c-nNkWpErj*Dk8olGHt8I}S60!<;xAhnbm~VTYNSnVFfH<1q6MGn;X!QM!7+x~EQkZ`JW1S5Kz9rKJa56>`4hD_6rzZ?#tZZQ3je%`=?{ZWw=p=2O178Er=PMy(9V@0v`)j213GJb~pmdS}ak_XS<E"
        r"28S**|8e2i==4jSgRTsLt|7<G^;-Ib@}xS8VIGke8v2s8#kevQ6y@j@@dWSw_%dV}TTM^t!(IE77cemOj{7zM+3oM39#FEu);EvR-*BqA-vC&KIsq*tlW^mNZCXGXPcAwYSvT<m+8OWJJoFJBnd@k{"
        r"C<}=XPKIvM;%OJM7w08Osd?R1S>vR<t^_=ufGElqi2IN+b*(yH;gHY1O9zV~aMKg4a`Xx|D^0{mP@G3F9Y48E(jOP^+&RC_%)Evibze@dn>JOL+H=oH)+fOXTFg$855_R98y1i~KD{eH|4GZF(%_Y-"
        r"JlkYm(F|t*z30h7I_bI9A$UDB;o0a5kssDPJ(pn)siE!lwhQ^ouc^D@Kc>l}98v$I#0Tx*>D39}`v+<4U$|jwY8mAq9P%mJzj!Z1>UG&u)CoHN7#`G6DM6RmrL`2N5Jdq)3lcf$JH3w@?OY`@qcW%$"
        r"aXOfb-jc(@1#YW7-Hj-uvAdGF;xYboeMgoA;<#pcH>9~J@@pf$C#AcFpK7yG_J_<Ar`5tgHwUd}lSwOkhnlFIfnM>;T{B4l8XMWw{mKlO^XEg52l;4oJ50;ULuf>DwCjQBNPijo)DZrJbcsu&9>Ejg"
        r"fOtrr2oE;A-{@c^HxzTGk`v-7?(!)-G)|eLCVB=1Me-}`eq70rqbP=@rapA<;3HVy#5!6Z*bFU9jXg${A;FVFt&dwk0pmE`iPFQz_{y$1A}uXtmQdY%H3{}*(vtZxlGAv|2=7Ubr_Q08f}y$-LDq`1"
        r"_^$q(3`BQvdK<`0u?`Qt&@$^{WkOKj<h^O1Ik#N{k~+IblHugF*;fryp2No9FG4=^Y3gvjr+crxg)R2RvSZ3Nc;<xCNumrKdJ>;GSb5|+<S|3iIjgi;@qtjmXKGJVb_A!|zt!))%`nSp!|I~tur!cc"
        r"U85|4MB^|Oq8^m~JR_u<@USDsN7q5SJ1gNk>%Q!?W|acEcGmtwe|Yo27xA5RmN-dgb*5EOZqV#OBtrbc3qLu^D|ZIZ!_Yg9M_cBti?+Fx<RPKEof(=Doi%6)sZBoGx7jze0)8iT)BfT|(9&$l4x(Q0"
        r"=IewsO+_^|pLxUeuU(Y|Cv6Jqz!x!9FYkI|C(|QIzgWC757LSUWQt($()WOVMJ3_4J)QIy-*K6^8=|lFD3u52ch;%F=52mk9h~wxIK5L}ZR+W*X2kQMt~HaoP*Hg9>&q%AHKBxAhDOV0ef%rj6?lEN"
        r"NWZRqwa?Sho*S-<&cAedptbhRo<>*r7Sc^97Zh?@la}H+_UWHU8uT5z?M$SWIEk%iT{5i2jnxwVwn5`XNp>jyp^L*YaIAtXvr-(Y#P4ypL?+o{8LSoWMGAXf)3b^OeR*wiMjXZ4;+nW?i^pVIYR=$l"
        r"XcUd|*VeXiM%Np2abMFzrzn1`T9-*ybOp~({zPB#W$?jht`-tiNi8#&Rp;@Lq*uU$ow=kZ+KDgO7h$p(jtBhi2XX51z~G?v;sjk4{XR`6B^SHlZ{{i^dQ<i{GAIjK0+*dV^gYsX?^KiR#6@9<Rfirx"
        r"FL1X%mxH&WHzd_w$NKStWUYs3XGK>c%(AQ-Pll@rRE<}Bc(%~UX|Whr4SXkFbOg_G9>6v+1b6>+HO*5rfZh%)(Ju0LBqC*yTNeQ`G_XS5!*`Od$%oYh#fvN2n@L`@9}f?7qJ@+TxSZ92V6+f-jvwt>"
        r"AS#irRxItnUqH^lUKT3;!a#E~ZN(2jC+{h8Uhejavkw-E9@sK+kcwz1K5LJLNun-}dY&s?8*x@`@H-*H2pq45dcFmB6EoQb!;9CataTrU#c;vQ#EM82Ka-f<6~p~7!P773U#SYG&4(<4HzF7HP8iG&"
        r"G(vfY7ddWnR4m0Yf5zbP+EMS|;CDPgZzjGB8IDqE179)MVLq2ui2CJvKoT)_7SJuo#*YI{*;B>B%}qb)if-f8zuyM!M}9KTTBcU!4alrOHZ4TdCO?fZR*oC+C|=Oncmh5or@BL|!n3U5^1c;#u6-Ql"
        r"iaxmE?-0o38s~i+Tt{SNv!cS&mQ*IP72a;{T;c&u8$CbhG#L+N?32`sJh*!5C3OYP2_wvQ^e%de-$b1b&X4NQww9l@=6T3U&ljzaXi7SmMOYJ_2$Pa_s}qzLcqIP|$HaKtT;D`app`h)J_egaXWT8J"
        r"no^Rj^4YGNychkG=mZr*v*}CUT<tI~LJKD^)EZ+2dRo6oUvv&1_MfDamHT*#xr5Y28}Q%wrtYDl33+2?VGVgSMEl<|i(A0V2edZ70Ry}}=t=p#{>}kdCEte4EF>Haz_aY}FiX_N;&U^1KbkT1ihCzs"
        r"3YDyDbUexnC!;QfY~Y#MH+{C2)tN!_2S%{JNP%WfI2j?;wUXxq)V3+hfI{JK;3CVbq=9SZ8}dWE#dE(Vr`gPlt8H+4XF8oD`a^Y`U*C*h^QxqexQe@4J0$Ba;~w@GXeO56dVkzOkHLl{r9BeZXMQ0X"
        r"geO(h^2ie|%QKSEVh3)d-zNjmC49^N2))HD+})E*hscx9sB{){a0$K;pHr59`Vu-*$*4{DrU~B2^RrorOI=}5ob)iavB_vRZWNy{XrH)3M;TG-IDP>lJ^9rJa+2en0PGS?ahI3|LDl(c);)Q7aGVHc"
        r"|M;G`*78xLqE!h~{jge8S&K7UyND_J;T=gAwUbUe^3*@a^_Zt82aE}95T6Ja&7aCms~N3^TH}D-7-ov1cu-6*_N&MJbAy)gIqY!kv5<}EB}2Y#?tT0o(W9@qR={j>$BJQ{&^~-OwSiUuU&7qXDScoN"
        r"&Y7AK6=pNd5!wf*Hu;eH!&O+Gw%1t5rtuN5B(a-%P%&Yrv!3h`Rq&R;eL5Sp!mXVKutwy;hm#JXWR}-o&s~g%ODvrVIxa$JfBy;X98X8)B}p&G=OC*!jRNY5pZOQFk7zKyYCVTIQ3p?nOXsdD=FxRV"
        r"7j+n)1TTC|v`k_eG&i@<vAi+(QfIQ;=p}CBT!bYeKh9{jBsoz@oNQ-@=^_a4z1EuD3?55t@m}raOA~a66^Ux3m8GSf_o@r8h24oUu0iA)3^O;ec}i_ajN76#R43ctwYvNRS(b9$%>|+N%p7VsA4A$F"
        r"?tme%7wsoM#XDRtu!YW0lJR|~G`S$Q;Y%qaU?dE(4$x~d^%V2ZWo{e-zl_py9{=J(-lOtKiAq`CgiPUGp&Xv$FQt6PgcGR<%W!XVBI%9R;Bodjm@oR{J|8B8{2{kt4eq8CgWUR6R+NlOdBJ{5Oa>&!"
        r"FN-xe#%~f`GP0QS3-*d}IJ^HTxq}YktjZcO2uC{C@xRKYPc_LYSB=2qkPPCFnmwv<+A~T`t&F!r@FgBcCq)0CjcGHdm=>Z`BsBSks|(zRqvl|?3mw4aVyh^sTEd>;dg;8Txl-~69TT1DS7VDhk)Mb7"
        r"1QSmqTP04Hi&Q+;pGPgCEWtmVqp(jj#FgTQC@a*y{)`gQyIG5*alz5TM@RTBy0-Bl#O3*h`;l(eah4Xv;=cZMYBpsl&S<S6Txx#fl)WM+%VEyc&N!#YDqjoNzfwal8Qs`0J_OqNDk}!mcO0@tA_SXZ"
        r"v?6MVZM&MpdLDfD_hj5oTjJM(Px3mfT+G-sF=#t0?AzteCXSMtsg&#`zpO`W3EGT*rkv2y;+uGw^@sFFQ*f))2vnb4F>`9o`Bxa0>T!)1@i51%&Zh8L&@6Ge`bpUY9e4$DQ0i8Pz&Pos-SAAOGi;D7"
        r"yO?|)DXPcU%UzPI^nKFzplc$UjPq}hK3RyoPpYDY;qg$<YC?lhFTB@3kR_l|_@MP2ymDTl{yL&AeP`rQCrDP^@nzStia9Xf970F)=FrD8liiYjvBsJ7KR8ck=8*1M2K(%s66YcK(|0c(plySDoT&|r"
        r"iW;RXek{2_KG@~dwFr^<snfKvI3LMmE?_m#WoQ+*5A|YutrOZeXEyyeRde?d`)F1}sLz}tw0cr4oRd7}tLS*K3jX@Xu%GAvWV7?qmf{aCl{^#YCkw2)EFjK6m_Lgeu3Upt#!Grve8YW`SBkr|A%5hP"
        r"r*%1p2DphgM7ax<oHDer=m)X-C0ZP{hSAnB(n%D=%@Yek1gVXyp-WKQyhDHDQof<e9hl}6rJY45sP9K?F=_^J)*`Z6n97-y;%pyU27Q#8;u`iki}6q;-!h)(CcFz3(NnUN;jM!!+Z|cvz#n&e97;xf"
        r"pOwCth;eQ3tqo~!=TU!IJ&3Stvs0oV^nXJ#hoM73edAuG`(cl8y-3X%R2<q79QdX_Kz(3IOtUnHoTut#Z||V}b}*|PxTdZ~ZK1MNkPerPrrqN?L<<ch49}E-w+g<W_)cjMG9}iX@ugGFeK~%n+Mg-r"
        r"c=tzT3%MGV9PA}`NRPl<ZI`kbO2qvucDgd?=|h^>iE6f(&7mWBPVK7iNKmwmS?kmkoPp-$0XAHA#A>PiwV_HE=w_Fs>%}u%>}L~YQ;<lANSD=V;-2q6ChEHjCR9!9a{6h5`~j#>GwaK=P3S3%Om<xJ"
        r"@n*OmNMV~%b|{+CkvGyZ`VR%QvoooMlhTE3a(=M!zK(9U)1Qvj3o28{F{>#nEdW;dv#O0`dzo!5Aw$J_Jm_WqbYsLW*B9kFRP{G??{nVLLMR;9{Mk5d3|geADfvRG^6l!Q<Y}%mcq2I#Sg4Ld*<f?x"
        r"D|alf%Gw4@ZK0E!#(KZV^E(cCta@~#^sy%I&XITSC!Wip^+lZ4^;@wF{qP3Yj^s0GsK}#TiJijc(N0#pHecC8ZpGrD8YGcq(c5bkl!6eJ=tqUsIP;k+(kZ}xBt!=75#v}zy{hYkqf#yT6`oGk@}g{m"
        r"cnHKZNF6L&Wg)u(y(;y!Zp<5HrdGjoH@G|Bp}vnfn`SI}twyJ$3$Dx`vHhN*u#L<xda098Arh6cNpd$C+UO72XtW)Nd!~sxEKz^29deG+MXAZId;BR~5a_3Eb5@bBz7mQ;TH9MCe*3{Ue{0rX&VGn>"
        r"QtDM@eD=fD(4At1_AKRXa1SR@edF{Yk@`>eN2DbiVkZPu<LB5h{|1*&V)U!+g(Pzw%`T3?!cUj*QFnfC{?MZQr?$)c3e9r$NGYAhasJUxCVnMFXuO5BNYsZUC){yS*hA78Gt?QVI2jkm#a8v5(aW9J"
        r"*}y(0GztE|qu9W}BUd)3F?*O&9S<cnxWamhcktd*NEL{XbJihRM;w9KF_X|*?Tlw*@LcDry2WTG64hy`2|>f0!RjjC2zh5m^AYn32X=ejsXdh}BwioJ9*ch=H2ERF#VY7iU0Iwkrlf9mhw+B&w;#JQ"
        r"IDhFn|9h!Q?d`?1q}T<PKb#dr=i!f8n`RYLAWif??&`c3^NTxh-Ye9bQcG%xp^*B$3{2Gu2O@$w&!SfL_g7Y_lf09Hp2;@9B;gpjOGeoP)mtbHshp&_VsT?~%1B`I&}Vp>a0WGJW34?}iZhW8Pp;!$"
        r"B`(tRMj`FDQ;7zW>*4HVA>T-6h&8azdx(W9S0TMbN*^&8@+V*=o^|opb$8-5*yF^TL8)Q@%jvt|s=-a#+S^m!``v8D0G)+7-uh}c<q1qRy!4A$3U<mAv4=i164g&mUYgeXQ~SWH(~0^5^_3Gx4*BBI"
        r"ML1y>le*dqmIa>B>S!F)x1va8Q4>zRJgqzk+A5Nq2=^wtJ}sc%(y}NA$ge-G)7<9q>T-WEsY?0O-&T8a*UH11idbkCze6l_y>bdW-?TVSepf!ckX#LPRwYx(_}Bu$U!1(^d0$QUF8e6^;J?9IAU|w0"
        r"56~P^$!C1*izfvgR=znGT|>RgP)ql4e#WWoYLfDtRHAjv4%#m?jl4=o>rM}s$oIg%>K@dH>`7=KzN<C#PwqQ*BD-of;}z8U{)X-w_HH)S`&j8n$~!h~C0@f;FH$cfQ!@V$ttbw|;@_*#Ug@ySoXgrG"
        r"y`4zbjyYwWp4vkH7rd3!Fj}e=Pzf?5b)0rxsZUY^@l2DL*_%9+S5>nHD$6%)V^i&?&NY_gyX3lRcV#aE&ykD#untR9oq$*Vwk#jI1*^^85><;};@1ixDSWT`7v&*SeMhzD&RjZLe*QA09V(|T^Kf?r"
        r"KhD6TX+IS=`KC`{Ipp0Hl4iNS^CdKo?x<I!hu!t%V13aBC~f7E4CxBne@5c9+63S1;Lp5~dflH_xuCZ7+zvXylUaCjZL)(jwwkL~kpsn&pJ*p>S(3*1#O9#q&^<XE<zx%YiQ0FkFI|=L-BnL)q&sxb"
        r"-Z+J6gy*r60Ee7GbgY;N`+aTL1GE{A$hUSCZD4Y2KBbA8+ZXNb!Z)yB(~WL1=I!LJ!P_wATaI&)`sR366kUN#-f`+;<rNSkH&f7BNbBh-_R{{+>0e5xPv?!*?(({{vc5%q;CRU}|5tPf21}=JE4}wn"
        r";0mpT215bsJE<YUVPx!3aZJ6;XE}vbg=5m*h+q%I6<8KO)ZKs=Vod^1wBpW9TFyBLMXX{pkK}C0-}4nqOI0lAoVqlS5#`mYh)+%z^+4(<m`4s;@vJdQf)y!^v|zdFmBw6_O-_A%;$jiWHW|%a&71(8"
        r"VjbXR*qy+0t$}la?(!~DELiM}maJI-Pko)(T67S$T199j(Hri?mPU`&qG-F5P90)a5H-|=e6jP0UH2<EGdXP5VDH6w`0OpJW>ucTKSmrqCsxAvl)JnZTdqIT>N=OG->%5t&|!f-T1{sbT@yGW=h)pY"
        r"Mazgma3=78hM>ui(@G>cMFUtGH_BC?zo75MWa#W0q<(YWkeZ?#RExHhI_lQI0{11U8mIK_Xf-?Ni+8Q#Ub;4=Jyalh?UAgFoc7$*vns-`A+s4ORd5DON-mBLQ`LH{VvgxotEnhQD;Y!8fb)dB@vKuW"
        r"!D}ZQ9VVJVAAc&{kA^~u^_sL3MIj;KB<jL~0)t)M_$^w&x+nfpzb{Fv#~0EqK0|pXPx1wg7UN)x?-<J}b4Y?Qhu#xyp@3(AOrNGPO!Yc1i0*Buz2!0Ft)5nmb#{@9{_AKO9JfD`7NQK4)rZmos5XqT"
        r"wvlQgEhL|>5?Yu};>ChfQwrd_!OH}2S5WSRX>7JN-<=*eqfX4hU^ksd_Xaw;hAZz$-`~4kOV}JcRC{JV<ZU&CXWJuHl9Ws4&1AM%v?2#Q)wK=EDDpw3k@kW^{qGfn2B8*CwClEhK_K@;CzsRI_0w0J"
        r"_Au&b>(FXKQpdVF;~k`KV3XPqH6=7IRNIah+m+P0&I6~O`co{jpR)SCq2#cgk5v;XFgWm-wUT-?!#pMR?*dGIsfQNFhI8EgBV}RmAb#H|?mm$8if*D=%?z$a%1z>l%@_0rLTLNId<`j!$maO5VwCm>"
        r"HregfZAKS<T8%^NY^tvHl);P1N~ad<A_7pwGg7rt7^!5%(wgEi4E>cOsFa9sn!82^LS5aR{7$mA#a{#NlZ*OEwI^y#!cq*`OGc6*fu?F%nLoZHcjeR7j><Os9SgCqID#D&o9*>X)xV)!<gs;M>Rlu>"
        r"^3P<Y&^wr9&Xjt$8Opy5399LP7rIP*(@Oa^;ufxSshQGb7wI%7ZYMoyQ`aSBJ1M4jBF|-3P_?2;4RR@_s#?Q-;QHZYVArj0q5%Wrr}o&{Ni!xcCI5<|?4<YrX?!izRf-M+?ag$Gbj&8v&9y_`Ho=p4"
        r"dv%fd4;rM#r}hl0&wsLX-lb%VSyG*VG?La^L8CY$S*>ql<<TR^oK%eI#t!X{)M3Uy@fB3nsdnC}Ks}xSRCcD*eqsr9(X&XsT?_fG?6jWLq=;|bT=%`ZLxRLR^|N=6(pPJq`X=~2pQs*4OhbQ>x{^1+"
        r"N(qvZu-erWhLTHqSM{kp<u^$aQ9s%3o@*bR)pWHvRJ@@Z^-kIor#)?*njfbjn6IU?#Bx~T-N`^X4^ORzw7(b#C1blN`_wMpDM7tuZmMTgLfO^Yo>+Gs*=v#SC9X^ojWetfdIiNjPt?0gJRH@#u{`Jq"
        r"jPUdkk+hzXUwi1(p!@CnygSXJ-%ul+U^>SiC-Xvgy9{k7y}wrA4XrD^KdY5YYKaJ_{K|2kAVYbQ_R^nKY456na`56>mZU~Bn^Q#dq5d-2RD>1enRLmyGVdITx}r{_b(|GUv$KmEY`0R$$;zrHPm|f*"
        r"%_d9tJ?hJ$mQ<3VwmpwFldZ0A^h~Y1vfo**Hn9eXUFuFg&&jE-_6;EQt&<F)I2hpDpmtXL(9$Tw9*R@&DE<tafy+CTrQ@}EC}XIUbCQ<vSy09qN2|(bF4kSFm~^QURwkNT^Z-4!3C_Z8wVVHg)?Rp>"
        r"?dlEResaqyp^ipCQuH3U3YlWuViD*Kv`joIezPjj&<SC`&8xgMyN_x+PiQUg1;s@k%9h$ztbn|}>Ff+T2iL61w7Se@t>dz3S<p7=N5SS=Hk~hWzA@V$A`{sfvl06uF2OW!O|`J{5_%ZA%>8TOX39-o"
        r"mvvSmoGbK-U7mlY|B9;4Jo-9tSoY#>c5zxtp84d!BN~dPNYo|#kIG;Ba6^mGX9S0fLTZG*QyHgr@s$nw!Iv_e_?xV8mZ?6Jo)j^&LKV`}yvr6z4|^FqoNcwwXd!$YooL?|+v!OoMb(`QbbC@Ma#ZHR"
        r"4PrHP@b6~Tlq0agE<}e)C7vArlXVYdcaPwCSWep%rP+R8S636M=fk~O<m@W3G-xl>bUG*};H?o!KZ+61Cuti!YQ9vH92f1tV|YgTuijYw<=iIYz2{-3lU+8EcHlPl(b}jR%(rexhbjnb{w`DJ1(Mw#"
        r"_)vB{@E5&ceSEFlXLw#V&)bsJu=le`vXl2Un&UXo%(@ccD`0nWB&}h^s)UEoj#fWWpSCh)%RRj#V?8&O+mMbIqN7A>xa&*H?xL}f!Tv!yi_)+(@v>xJjDL!&7k^BDo3Dh2e((`jW4@Zc@Bw}SX{~oO"
        r"L5zonzN;)uSq49hrSz#>^#o6UQHxr}KsD8QMqJJZ9!);$q0*Oj5}*H?bmHUoThdIF0w*w3Hqu%!+1es~DHO85ZwRHed%nIwIYc^ja>@ic$U3c+Ro0VmV+7nFWAyjxbySPwjLD}hAYX043fOCS2{n!K"
        r"-d@C}rcNdQ@SJRj_y(VR+2r}^u-n>3Yl|I_C1C{0!h*~)T9h-2UiTj&dCj(J15{W}?XFUR)YBg@6~)7y__}I&{LWs^o;q>PCiX(Swkxu5e@1fIJ}4P;7z*n(SqXFoUYZSQPB95e#MDueSa)BXYdG)A"
        r">IJ@$KIR?u45~(E>!<K2(o}DwPDR1woo^S8wimE8Rz}(%{kH3|)`2V}i?fe56}zE<Zyj5Q?m}Iw8!a!U!j8W~UHxUY{G*>ypE%{{tiUqdmCQ5#u-wQ8>8uq>DCw#%V*&9TKBd&6xs*S4UAEM&OLmJN"
        r"wu|l5k4uIIte%n^v!Pf3vvg=ZJTmjjX4)H0e9q|V>CX_7SIktgK2>?He)T*Hdd}md{=6f-?HwvoGLp(BmE2fq{A8P@_Vf7m?3i^x^GoHpY0s2v%WwG9-x8@)Q$oobzJM+hbD@?aq?+WnGfO9E0v}^~"
        r"tK6699?e&?fmUv`mkse2bT{T@S(vW`$zn}oRV9O8*{hX1(8vIpcIQH=<g>K8>8RhG0yLbz=OyWEeVpvvpGmOq9E8hHyNeDGs~@3tP<QBRJtDPbj%xVVP!oOo<sRO!F@c|`s_OPCL5KJPcG}m0w71@{"
        r"HRwJ}G`eFS^fX4ZK4=@fNV!SZm|RVEa?n#&MbVu8);FquoG6mde*qRax#@7x94h+*bT1kPcdaj^gD4KZ`0s45uaUc#%!o})uNcVodmp(Pa>RoDO>mU-@?0!4S_UVr-pXF+XuO~vnW@uy+lp><i?KmY"
        r"EQS#0J|}dk9w9sCRnk0g4NZq}l6P%n3QZ1-r-e~HXk{IgoX-dyeszHY?6$sNyD3`JoT-<|`Try&L`ksK4HqI{E@P$9byyS2StZg_YVmFR7ca-C(!n`QkEP}zN2N;+ke=V)c_g!Iuw6hhqARczRe3<p"
        r"Tcg++-hg!RhmlcMV-_n@RShRhxd{i1xAc;j10=C6D~sDY=V(dZgx{noqPa7ea^C|8lenxV^L3nlg=Rw|<cdF$e4;8mNnEMam+fo4T2#CzMFRC?XP7T@&Q+*pK2@UOsZpE}v<|-ersBTNQF_jrL;gYC"
        r"oiQ{la32OcB_tzyKs$S!Ot5FISW;0`hYcP#8ca5t>DU^cg$yzNz%w&Ns?Ac!X<KMFoHh>7<6;ObNj*zSC|#Y2)Usc}UD460PrK@?&`OznJfw`M2fn~Os-O<gz`98Ch%kU3N7Sjh5|qG)v9CrFI>a*j"
        r"ZP#&``O~KiB!!&|(iyJ90INCv40FtEtg>8H)r223o6WRLJTuMV%ogGFu+dj4>>c7x{RBz83Y{Z5%f9mo4VQW01?eue`(^xi_AD^jHHzP*BkYed%T)8f&|2~_w2|*S{IWh%Lrj42P9bF$<TFRnN1~zZ"
        r"n;qy)bBrpS=Q3GD@sA|E;b&fF1!?MA45OUyq?1hdk-Rjj4126)5-$u^$G&180x_;LJen3aMx#nBx4)NbEk8(^Ux#dVMpg+;g|+5wiO#0xb?KQM;Y~^ps#*W2q5K|6XIB@pRT}A3%GZ(M{zY)g`9KDU"
        r"!Z5>LC~-;bt)#V3VSAFB^$d8lzI=xCmGjaY`}yZ<EqGJfOy3Q)ti|+;Xa!wt8})}GW_=nd%EA~Aqj}9NvL$UHb)5J7EXiuzWrj1FEDY?CXL8QoLz+t;7^;`1Sx{csVErR~Ar%jKT#02eL)`O}O7x9)"
        r"AX!fD`1`s_D;~1Mi|AM9BWo+#kYKZ{vXG>;MziuFH|d;GigwalX#LSa^34dx56FA}d$lwgM}&VY*=JQ}*@cT-vdf^nq<|SivG@urzAR3YQMA$gp1(?h_9A6#$VdKLtz{1+ul<MM7}>5rP-9RTk}0{L"
        r">y{Hk^O$o)1vXg!sGW88&@5IYJTSv$ntWrerh_Eo5@NBI&#MPD<K@(<Mn%+D{gc`@s2KmnQvE|@2Gv;;WPxG6RWeDpSkH2y=P)}Z4a;vV){Z+f=^^_n-$9=Sa%%gW26U7Er$q5E+Dgoa+)fLrv$|Q3"
        r"RuO&RV%%$dm>Bv@wJ$19Mw#DazFc9Qr=?|Y&gPv!s+#ZFH{m8Tt%gbg@?M|JE=iA!^#zj(_7>@4$Dy2)4&8>wW*e%Bh2V=Tt_)WXd8-DU<~!MN{Uk0=o*LKL5a|Qy1LMUJ>Ne78ADvP(pXo!#rKXgj"
        r"T_tDN#pQ7~;w9NR^Nr}hYWp_0O7VDFz&-$RRvqO!Y%$)`7h)zPC;w3Ym8z>ak9atpqEAyFIe*Cxs}l@z%1EtkZoMZJL^#~}Q;N1R%W9|5L=vGt#AgW8&#L24J@U!dReGl*6XgfEU~NSL(pyJqesL1C"
        r")J>$LQC&@oN=SuVrqm}H^iM2GAW}XMN?u#XWpg|ar5rbU2usZYR23^BQ|fi@uwj8OsGnLvtmlW=KlTq8WAw*qNnc|P>mqZ1*_0;QSEmWxZdDL7=ym<0+(9~dHCVdcDYQuDTTI(XeOVH(s(DaT-h&M@"
        r"e~S5R9xualv4;Un7Ms;ruuOu_tS-uBXl+E(C@~$zq%NbgjQ8qGnKIKmS9vMgU7w&naDI>lfz2?{R%P~Y3KN~8G6z<(9+1kS7_3gxm9mnfJ7s2h1DZ8UYU^aH4h<7y!SEC#^UN;nfp`Rtr71t4nW3`%"
        r"Vh^nMKZj~|W13e?fiaFFdy`{oG*~KC)|8oOIa?)WbC2Zb-~as8!9*;ROw&A2MO322jFD=b^O7{OHlx9iXuXguEdo<~&7_vqvrY)P6CTbN(=PUC=wxfkd@zlP^qOc1=Tb(i(au}R_6IzPJkhhL-<$*F"
        r"uT>g$Iyq$W8)I#j`kofXzbxUtp;Vyt1B=Ko`U4eK?vcsf&uoNfLNeRElwstORfE+O7L4!@KnuwkD-&Kvl6fvvmyGn~V1-30ROjU-o2Hw`s7tnpK-4U1VV826obZnVgM1M8&=iu<KaccwDzf^*2T|s~"
        r"r~nDGe$ZlaRy|U$krAjOYC;B>uarUL5qF_H<WnFIiL~xW%-n)6c1H98CYsYFX12lRUwQErttd+3Th%jivKz=4W2O2Rr6uS5*F<`DR(aw~pdm&t<pcDWtQ{dH!|2rh+-B6OfYPc{c_o>OUVGlM7U&PG"
        r"vu`LVVCk(`C^`yv0{5KWG#7u)hf_DY<YcA`eVru3Cctdo63v7N%OEvGeK-}{0RQ2`)IYwmt{UPZ&!G139wpPQ0qS$v*6Qm&a1D}AI>vg5l9|cnSY!C$45P7T8_D3e=$Z6y>`Q?}>F49*v!`0$WGeb-"
        r"<&|%03*S6m(VA~$PmRZ{JFmz)vNU=|Qr{fF3Zc``$y%U1flwn8;}S>jQ@7EM$|EN)ePUndHR(HX%Sj>^13O@ZorX3SEugYf7WIK}>m{ioyT#QgH*6t?j4tXBl!N><LKO~~?F}+t?|@$^cUgiwXWg!+"
        r"FjC&A&n}9a@Wi`>78Sc-DbFf1OsG|yrjaeGbm}wQ6{RB~Morv^bTwYGqUbkN^kpL(ob|Mh*bc|6E$9wxvYN{?o(QMC#mE@5J9{b~!c{Ay@)PP9Y1k3550d<kB{yo*JaP_oB{!A=vp{mABb1LGtaMe!"
        r"qq}?xJ0JLsi;$t_E;dp&+D-l=G6m035}dSjt&vaJ4GZlow6ACeZ@oQu7FNdoF2WcURrxh~$wX)?v~+4I`ytjiN}tKxG&At$f7;(C+5R%2kFxv4`9fu9ZV9J(Md`|mtP7Iu`QS!kYkWiMi5-}t9uix5"
        r"MpoX4#C_2*IAj#UUm?3$m{maYV4Pn8!wI63tQMjUy@3)X@0R<n$j`FUAyPvE)@k$)gxGILTbY>8`g)*N{2s;De)@w~<;!V^ejjp5tp5-rA(x$Ave;uxr8nhzzNFTs?UiVmLNZCkjwOG^cV{>G8yF9V"
        r"?Wd%nRHU(z&DCL=wN|n@7)t($Qk$TE$sFq)DW|-{-TbXcSNjFcD%HB3^%)P~|3YT89G6YahVPU6dJNkm`jPkMVf-5>SWU=AbO1LEj6fz-v?fv?KQ2$JwQ>lTceX*a7>`fJUea!e9`u=h8RsDHqz;aj"
        r"m^>30F6L0T@?B1Kf*FmLLU9{OEJwhn)EnfSHHe+$5hSCP3+)Hy^jA*7V&e^s5u<_VpQZZN;m>$(8W6AKKEwSXw1Yg!ol;ZU!7!N>tBX9)IBAX2f?|EQT15OH)y-V^A9NDF8F}y**k@E`wa`Ks8<>m}"
        r"95;Py^(N!cFWIxxn)Bs~`inZy+Fpfv!z=3{X(`XOr<b7KWV@-d)jTbkqW=rKkR!WatW{ZA4I7NT^s~(AyY&*v57~aQIOpJrc<-DbmG#ju+kQ@($Wxpo=Uxr^SQ{i#f?;{wd^R6>V2XJWMMAU{LCZ>("
        r"Jg~}0Hck+Ap|-D;<iRx9Dz$AMgrRiuZ0~vt;uI)vUZu&BFYk=yxT>5;3%fsB0~=8x(Hi#X7f~-rZ||4=Bo8zS?1%PBUg;X6omAOuOc5$Ge@y%&H3Y39b&U%6JuEguSaCE7Mh8ZSnv^I3=P}u7K9gy<"
        r"z5R@IlxeuSZ#xYU7r|#`R%Sp^b11zb8c03)z<&~gqMeOosU3!@z%Fa4R15|yQ!Xk?NCRUvn<h$<a%MjKpXVPpPb#~hjd_j&Y7fN&LonvgNH)6&nSgX>2gzqn!@Xs4U1U#}$ragKNK>J~DPK#e<9)1V"
        r"G>)&7`+9(0%Q+0R6Hz}XW7eYQr9zF+%P4+lFRAY=fDa<cnM|7Lo#42=SE4;FY<EIYK3H!JC*i`2Cp_yA?BSQxs*X;Q0v$B0jFh~~&#Eiypo5*0tg+t7%ytcE;wJ5qbA{G(d`e3a7a(eW+2Xbb_K{~I"
        r"7hH3yN~Jn$_NMv70@(QLTCkt@Qa?#Y6TXhxH>VXHDF(yk)S4)s-SF&ix8&p4Oe<1qSe#ymWk)-qzwwDTr;YW4>NCe8b?oM7v{c*}QeU1=MDiiFj*lea{0$5-1idTP!{tDJ5+feqf1DXm#`2H?q7jTu"
        r"&f;ptx6s!Tc`tmq)kNvm5h63(|5MNPg2&MZPCXK>dstue19ZQiEI^^)c8<V8t30hK`ofQ-Ftq@GN)|f<mA~*uuf+a}{g6S=ORkC+ILgT^yN7D|NkQ3ediYNBdaS+7PPP0aRo!_?x{Ca==_N_k+{4@O"
        r"ThwhgQ&vi5?WNIDiMJa6`AgCRJ)@f7>?DWn;<ELOvDT3~!UgA&DLcZ0NmITBo*7%{8M&6K`WyIHY{grh*3iW|MZ!d0iL~~-4!tExL3#fTrtsmUmh2a4UbhdvCnl?XbvOA+-szb%8#N=Dec|kkG8Lwo"
        r"ZKV?xwU5zGVmAy=DyzBpAezbfq!c1!^)oC3`T~aovq*|?@G7T<On6|Gp@pTwlc*qEP95$Y;eNrluq5*{{)K9g>w!?1LYC>n)%_@#^z^lZX)xPtM<1dJ(8KHrJ!QJ+V!c53V29O}HW1^XLCPwznEuoc"
        r"tMN_&n(Qn`MbR&r`?f0rmg}P#M%SQmprMjYBE1@k6kqTedy-N~jDiAAUNj#plhT5+jphB74wuv_BbUgh#`||b4}z5U=o{n<ybzb^e#Pq)p=FHr$}w1Lm!uO#8@TAHiFUCayfZJs##u*{o6yAo79ul9"
        r"CnKKcqiNB1sg@P(mZ&pKvTjLs<cA80g8SJF|8cFO_?Pct>5S+24tfR0^=sHgW*OVrQgi@Zfl{FGJhY@WSahW?k<W=HE~6SulZtc3dXL6Qr}|6!i;}R?tD(`nJS%AqXES&w?xUJa-1*T0*$>AlJ7Adc"
        r"h;q>nF6nKR6xmh%_DAj~-$j&jgtWEBD;=djb#}_58Zg4zO6p0S<UeM(%A-p(m+>9fBZ@KzJ%gFPk#vHR6;_y`$^{r?mzQb2C#>+yWOsNI^2x5ET!kyfD|%b%=VRF<7&?n9IE7>$9wt*wQBe+pl2*$6"
        r"nqBKJa?qwuS9BMa8~JbmDxnf+3oP<kIJayz=gArL1=lcxp|fmE9%~nx1<6(tsVk~Mgts6XLKd3YB>pp#w9Z@fUd)y4DoEK1_l@oJqU?J0<vBmc9{XQ-CpO~R_86tIymO=zj9Nf%>zG7&PWTZuSn;!|"
        r"=m*co-Ul9I3pC{)v;s&VQnaFzl(hT>Ic(&V*gj?dCc{K=2=OP0H`1TG@R4+{RY{o%JH;!RFtZsx{+eV%j<bL?v#X$raLHOE*NWjo$|tU}UV0(*yiA_AXq44kx?jAJ5uby4sDgBiNFxV-OpaRpgdo>Z"
        r"DBmo5nT^ND)5vR|M9rYGy^nO4+%4%Jh(_{Bw3ankdVObJpWd;)qd%fKG?Y7+snM)U?~4*JRBxpO@ztb~^P3+daRT^2(%BlNv=MGtE^(d{j#>jHpA#_o{>ar&gtGePC)|qkMAIb3hx@~+jWWVX>z!<@"
        r"x@2f0Isd821=ZI48for~Q9eOk5iK?Y(({ua;vPQj6p#v9)%s0}i0be)!JsMr71~2SgT^@%B<JTE)o?JmBO1!=@mkLhE3BQQANqmcIBi64sA12NC%aQ>U3Hm2!c$L*Uoz=lV&Qxt`Q|K?PQM3ES@o1F"
        r"kXL+?op@s)yYdVFw4>piIEp_=<*Oteaj5L6ouI5_R+#iLGp2#|N@S+7`c|9(lhH7#ox%DXQH4^4^1Bi_zt8|EsPvb9lEs^aJ>eSpWOY;)!f+8Q=Q+!W;U9?*K4&GFWrw4((q9)ye-QXyiblukHPr~Q"
        r"lQgvlNp2N0UHBA4iR$tsi<@creWKYF$auu~2D0A%M{4OLd!^(Q*c(VEp+GucQ4%Xt#0mZh!tMQti}sM)F0KrPrs9k2^1t=s3h-^DnzI643(FZz_E^o7_R^2nIk{0b$>o7k$>Z_5zZtY=B0y%DWpFYq"
        r"MFk~pC;4BI0Q!jMSl7`E$g4CG6<~rV4ST_fOr&X*wXj%R5M3Zl{{TL*9`|*!pe8Wi+DnQ{@0y;HK#uC!)LLSp^rZswc^k|l%0+O5Egki|9*sR#V=@FC!;_uXq6*BnhocTM`&1X%V5B#Ucx1jf#ovSO"
        r"Jd&=`(T+wFVSqR$^VIG@0p%1f<m`pVVk(|uw^XXgxomNeoa|I<p2Q8nkoY2M7SxlpHwxmD@~I`{vtI<}3P<WrR=$!PF`uHQkXz|3C_MJ{rMbmQNVU=`-C&!zE5e|=k;)Gc7jp4lWRYDIWrs4Tu86^L"
        r"o-Smq(Tpt-h%~TE$iDE~+$$L!jF|M14@Q2zR%QT&OhQ@t0J6azESYv#=Ac5b33U*$c!vK3Y_>8|&WFHb`@M9;Wp*s81CzuRkq&+uS@<y0#~B3QL>gX?Y`0n{t%V1lcQPP=+g4ptTfD=KUxfuv6#uBU"
        r"{hAy=si=YM;u;&TjDRM#1zVL?l1*z8BeWQ293AL<P{K&4$c(<i#lR%;Rap3&ROMYz02L4eA$?34b)~nLdkf#nit{h1Dv1e<QlE+4$VKkz<KT!{mF_{sAwBOXHp#QSBoppC6d}ey;pENqk$zQuF8k~g"
        r"UP88MVeX{yoXT%((6ho~JDi*lpYa%8L8jrN5*u^DEAq+A7f8hHzSREKT!qn6?K*iLvlV<Q*=y~T_-G-5<w?&sOi<8%+{11t6}A*=AW^Zz`^-O4D<`_s9QJvs^FGN(11vFH>U=LV4fM0Nk>ltY9%E0G"
        r"PyK7%LIdF?>Mgyoqjwt#H+!+syaD-U=ap#QV+~g}Kyiu19#Gc2fw6M~-iXCG)^0BfKtHFr)LaGCk?81>*oj5*ax%jmgL&e*Y-y>102tx`p5k<evM5Xxfr7q^fxBumkw6|gXCTISOS7ZwXbJ4lHQ6VZ"
        r"kk#lBp6IlbdoN}$Mk66oPOucT_O>PaO`Y!GKtlLS*^~>~OGqzqT6BVg`YjC3b$BM0;`dItC<8Mbg6aa1-5`Tht<&&SR086R$904c*9$z=U$gC^1sP(Gg$CvVS`-zKb318AS(V5Rv<^>~+L1%DXcMX`"
        r"-`-iGV443F^t2jK4_^d#?Qc>od)W?Z3**Es$)>Ny3f$0{0>4EM9A&qXTD4uCU|I-5|M{P8dA{UzR}jtFJEb<7PA2(l(^!-X9@*z1n^IQ{fF(%-)WSTTEO184=CcL-fl}m+OrnWS9yA3qp@O0w<nt`|"
        r"|I)VdOY{hCVT@*nM0Vn`r%NyGfZ}mKX9!fZ8CixZ$$XqWB|Y72m@Jr|Cnx!3SYYL&E-@C4>WTP;?SsSO9PY=<%lY<_+=&zU<-8iEmZoFSa)@&t;(k(@Pk73)vpgqBuo9&ICCikx-M9^YF(0q9%cF9T"
        r"7u6RCmie3Nz0`u@B6(*og-qrnnaS%(buZ?qb~!Q(ZNu5@{4m*Gf+AoA>L?xA(I1%a=tiClUYnq<;F4{nhWI7ZK}mBL4wt(7O#CCi)=nzHDkqmz5?$05iTH4$o86a6`bwEALZGbv5|YF!yxM691yK=^"
        r"35NL3>uJ@pVjk(D>@z#iRGEwRTEePHdZ2?i+75?R_C;8Rs{Ti7^+fY5J;XmiZKadlh4hwg{9HeV!<_AKPfWspC4%z6R;M`FB22D1t-b{ANM5K;Ux}YTxP!jmsK#ar9TwVcz+<MT3c{!i?66zg9{2}M"
        r"#2IY@7wq+N&uv8%E^KbKf~mm=!a2J*tgs7`u~NT6V4OX`=?R}ibIk45a*vl}V-pyoTH-Z6ka!(x8r_%)o9uePt!(50>Lj^Vz%Bs8olZ~(fAr3$g-{Nu)Saz2a0Rsy1hSirpr_rMjFHbT0$VLr>U?p~"
        r"P!;J}$-WG<0<5$)%PBMyDR{4?<Fif%$c$_Mtm690zfx0)5*0}2z&o-LdGH=|A1%TMl9O3MewZA0^3d$!A6TO&!!>aXYkZJw)y;8c-(S*8c4n`0NVZsj2HqcZ4^NfJ;uvWp{X860bG6*#aQxn`BKg=r"
        r"MB`H_m*`pPRj-vHA_<?+cfcz#0soPnP#6z3hrkV)mGV2ya6QR^x=|Umx4bNkQErR7@HsGubV9fACA1jz!lP39vF5xbdEne4B}93M)UU$@u>xo15s)gv@h^X0G7>I2vvFtXMMu38X(T@mqwKz<t=xZ3"
        r"bEx$A4s!Nc<vG_AZ*f%0RC<k{hI`6Tc>-VcIq*;nl<RUtHoV_#0;h2Sr>0!hZM^Q%+t5j_NM*RPoHg>yQODx6<g>)%P$(8Cq<Z*1^2Q%Vd%$j|CuxR0;ED0Nww(5qeI-KCV4!2dA-pkamb!=j;d7yY"
        r"OkQrSJFiLqnh~tN2q9q1B!y85eqsfa_Gk}|jLPS(Cpxnt`V+MRdP>6dCNxCJ3kA*Fq_pxFXHKoAR_1TWWos8rCnDj5kxhEnO+3Lq0U;8PL*k06=lF5L@LHMG^9TBp+~^m6g*u~Ic!Otz*hFWW2V~35"
        r"Mq2sP({IQv6@LT?Qg-8d#zNkOG;rccH`#_`1C+cM7i5E+1sPFS9OlbP+Ca2@1P{d3{SU=QlGA9!`k>Dc6F5Pl(Nnz7j3AmaA5Zh0r+@i#NU;u*(bAnd7#AT~%)zVd9*_;y#Yf{G(vc(`SLBqh8hiOj"
        r"ves%#yNl`2#2~WA9K+4+9Z(((z`6XnL`E8HhO^Hi4ifc|WEQ%Chgz8IlRK?%%-|(RSv!W55l!K(aY^dQ5~+G!rSmn!t@WicJ6#C`ku&%ms*E~emwz{10{yMOup14=mF*@_4PW+OhY(1zXW`m-y1qyh"
        r"Clkz$vPE{0%0C;e!Yizsuotz$=gm~U5E|PpB;S7G{l*OVDtb$t7XyY0;ro9^u=3&~`bNC=Y9$Oh^ApNT+=y2fM`5FL33E{rjlzqP1?x)Ob|(^rHsfS_GIYc&wL8+uBOZrRp{(6Qd4~t_$;t}6-wF~B"
        r"U=&&_GD4~yie_NxYN$32_wN-G$SzSHt%Q5_akLj#w36UC>Wwukj&GOFFo=v4skpfFTjKeVT~Yc{aa`WplQb4{Wd0v)C&_!h@L;76F3eYpI82-Y_=_lvis4>XRj4RrhQ?j&|7b;?xXkDlIfODPH>9I8"
        r"aRv4uD);dzbqTFQO7rh{t<<}DyfGn4HL1Zn<vUm6AQXz4W7`@cvcPna9!20x<|atS8RUD4<M+O2A_>CKHZ&Id>@ev|g^^D*!13lfxZ<qG?XYUj#UD{C=?T-EccMSeh!84*SIXx_$*zV`82;(p##x-E"
        r"I0Fukdq-|55Abia1P#S!0=3C(^aicQRh^Z1Ix<CD{K2e%+5trwQDgi~H)Vo~f^JS9C@)^1;rOC$N!Kn72c!aJMg*0^pY%+yMAXE$otEMT>VeboK{92|7EG?8uN93a3riHkZ_VO>QE_n-HN+=ncbY7o"
        r";Tlc_91uY$6CP>b5NS|JoQ6k8uc(9jJ9Y3`ksTQ#J1%P#$6L`LkpbV}x8=1aQy4-DqBzd@jDv9}G)C#BWchP_%(=hu5$Jz@lK=nTGq0lm^>gsQu6I`d-{0SPHSLSp-rB#vN5t-{b^pM??~(aS*4T7#"
        r"@Rf*vdZCQP8^=Z*)SE`HI(;r;dR1p|hDpC7wcZtH4=DUAqUDGxy*ow5McmDqFZs&ZHxW;-)@<~n?Ze1cH-Ajp?L8ZrnC5iOmr?N%r-O6V*q!BdM2%fJd}mYdL?-uWGwOcY^N|+|jGwVh{(EZUGm8%l"
        r"J{>uT?C$?y<crA5r%t4z2X7-DPi|6pU%|wP|Goa?|GGv9y01y!X6mzuG>w0k$h&`A<oya^v11P2k38HF9qYI&@xSKse}0esuQ{yze_W5e`d^>_*F0NY{aRzkjSBUCMP%#rD*NxlZzGb{MCGb|?Ndba"
        r"AsNbD82mOelX>7pKz$LB5h=$S#k`2@6Z>}M<cOaU*^cnJGv<7cI9EFJ#YyN@<g312>NQyQHe&y;d~L<=sECs(H3y|kzZ3EHU4~KD?yZc>+i>Ntz7hK(ZraZtdC234^U9Q*_iso4pZ!(;-|PFoa~e}}"
        r"(*?Wj^N22Yu5bT3<yGY2bg>J{hkuLMJ)v;!My-EGyclw$YO&+DB0tnlKO<A02NC0(3V$#4`5lp~=G1XRgI-1a(cYHnPi{n9Y4tg>)6VOWM~^N25H;js#KFc>_oh)|A{tF@JTqIH$cU`BE0ueYdMk2t"
        r"f3<(E{4o({-){PvP~dSyrx>-<t!l3$@@M`!D{}0+$UC`DO_*K%M?~3k1@84c{4?VG=&0=(vp<YDd1zpXx5|r1PsD&%{kA3ie{EKKIMjI;FWQV;(votCqFSV_Ev>ZdQL1(8N<yh<i)gpPG*m=XlENyA"
        r"LP~5#8|%I}Zn=cUFlNk+-^`eCt>n@mm)H9|?fX2t&wKtk&-woKIp=e}pU;6Sq5glq+>#4s@kjb-3T-fG>pQV|3k$!M_`J?G;{lUVWJdBA!Do~)Ig&&Nzeh?lQ@=5B=<JlUg!Ue`buKpEIi3dv<DV4F"
        r"&vIc|>iom!B?P*A()^X|y5Wb<l-amy0#dK<TXQL+9=_i$rZy@yqt%1%&|}pCkUC${U)jlpPjPj72MUTolB()^YFP!ku%fQt&})E*yR{#q?fOBm+J&NG%7n?HBr|-@!L>%~E(FYoA-3d+iIac{_k)f1"
        r"z0_)jw)_tw%bQG0QBz}txOafmX!dO8!(OPlTBepnl!2lZbKMlB0@t3KSN_We4&<)*iKSsE{KBKx7k(do$r1nKSxbI{aqy#d@I9vIx^M*tpKXj0Z@VM}7B!_%NyG>8%t5ktKqK@9DH=M?wqUfGa>-C1"
        r"19+M3iB_BY;okAmfe2L&GzaEr1ey}Kl|uSevY`jOvL&Lb<Lw}S7@mHrXob2N!QM<C7M>rnl;O0sLEpM(YUdMsz-5|sOCrOEZJQVgBm*JV<}8q_a_Rv>$2pN@zyi}<$*=d8b0KIiNl$1kKv}Ko;rlBI"
        r"pv&Agv)m&FbJ>eanUgm$@48c#0VfsmF)Q37oCeCP^}I=QIH<9HN=a2UP=*<+R7ee2F=!i|sLz7XgU7Vw2E=e<VLp|8CI*OId(8O9qtU@%u-4{m3pi)__gnb&!A@$?l7OMNu#&!NxAXQk^d;ssoO#*?"
        r"7G!VPMs`0G51XX&4mE>$o{8%+`BogWw38ct*a4&R3zv<N#W2r(Yvhf`Oz?iAPXED=hd;j~lFBkT@NDFXuk>m+44!(S;JmK|mcBBUw+dq*H6G7jJk18%Wv;t+#7bbkO=@zV78`Uw1zDyRcj3VS4I^6("
        r"E+l=f+A%ZQ1I@LUrz2=ADE@WvWMK*)bJDCQbd9-Cu<~Qp^=vVaIF|X{kK4g9QL(<xi;H7M>cp5y3lx*4DRFcEtoeue@eh(ZVED2B?LlcLN<Yr8z3at=(d@q8^j}NhXr%SB^@cns+UO^<ktRT%eruP`"
        r"&upl1{wt|+N#DQx<BLCpyfOc$U;Lf_9YgS2s77v`>RY^T^0LC%W)N&2iqs|w3*iCH@nOwE2IR8oJIN(2c<d5`a!sWM8iE`T-{lN|JSkZ6WP$<HJmvIab}6VnoIc}pRs@2s7!Q;3xp|N8Ien$I66cQ`"
        r"=+U(2VAZLXlKBY&u(8usiay*3S%SnpyK4#f|2qBZ3*K<^5Iecf=xhfxY_*MfpVI(eyLUCY-RcKo(QyY+!D-a|KAWI9zkzsPy%kkHe281~Vf>d;9{hgtRd~Ev3wm9+bE4`J6IEk>*H}8#2Fxe3hW;vC"
        r"(76|-d^ep3YXg!;7kwWO!Q?B8j*<tUt;5}%F;WF><mF3soYSy=@KcqANd(Ty-QT)7p$YC~1oc00>W3DMhCg>{go9V+fso{rY;b$uJMB3n0rM)2a|2l|@R2`~XQ)PC{lOdUb@Tp$H}II;T`Puw^6<@J"
        r"J%2%s%?tHQp%u8;TZLl4q(R_jxp~s^_pn@T|H<)n&mnVcKSk4#fnTQw$>b_AplruM_wNpMf*#q8Df&YQ%JxR>oG~_TvM9*;Y}zolKdQza-U66W)oh|icfrVT?eRWF3+g<Y7?_BNf$8S$QkNTSu-T%t"
        r"rQL-C_Zl^BU#*M7E87f)-?`D@_h4(M?@mZyV3W&k{(A<TPt{*jxu1z9x7+WzLjhQ5F&rkL8g?(<W|OQi2qM#Ndm$4s<>tD8@CWtaul~SW>A3)?WNxo^PbX~hkF&ixcMsSb%&vG_+=L0aTcv-9E8*nm"
        r"WMo*F7$Q=adqz6a!FmDb-AA(q(9~3sZtxI+*@sf%paU1CV#Ghz)VJV2{gGNaHT&QA0Dsq{(y}4S8z$sGZ6Z6p6#_k{)Z@rF4<=WKUv~B6<GzZuouT^mV7D@Q3A2<B53Fmb9RnR;v7n^)l?M$^z6-Uy"
        r"ugrldtCf?nVZCrM<(lF*k#ulQtI2aICh)|$uxlAF=@7TR$dnVvf}yP8$qBLq0_;`|Wt?ZB=y@dX`mMLnOm(|isn`kO{ZSn+<OE>i=_+HQ)P@<s+PV01HIiPI9tz22K%1Y}Bd>G<ydCANeWvTcT1PZB"
        r"!l{KKkJV0EWC9+GwdKEQCm=aO>L6X$j5#}&ALZO)fsUIj<xWZ`6h3?2d|RG?DCHaLO;+$x?SNXD>>U2PCYhek9fYurb0SJ-VJFaHGf0M)3EUL3F_&iW8g`*++^jDjf<|9RcFgU+h1^7;Gqn+;Bekg^"
        r"qYUWyYJGgHx)8=EcC4W;C%`zsz~aJIE;g2gRqV>@f(S!K?xyWRs0}FZ^4mYBM?rz5d8@inbJovxe>MTZfsqzzd%M9S&LOd7PX7X38G5KJM(0JM1GaP)kXCT$IST|(9BRky&1b=3!D>yZV<$#crWLnK"
        r"2w3e#+v1Vk4GT)7mn!yhp>ogXw6Sn87FijU`6hHhnV#JGlxiWQ8R!Z>k~*Q-Mmxvfyc?<YM~<3Z{{&6BTCYZCTd}(0J5$Q90(|l1-N>Ony-UExC6D93>WydOL$gD-uChh=tRryZ$ALV&_TfwerH75y"
        r"R|>v8*T_bnKaL;s2@v6;os3uNW#xEu-~JJznTJ^yE`Dpr;$lXag1tgiH^${tr)6c{U@}cTUF9+#eT)icf7(Fc_}!;xXA(ph#5?6W?EMxK6~g7kaXei7KE?6q+<iXToaq&HM1=WYN0NN+HDl${+R*IN"
        r"U6^Jym>|*?;LUlms+7~+xSXaxA(`uEqIJVJw9S09x4*bgtRq0(Gb*)X#dG~hL-ZBHo3KE4s5@vWf$cNGoI7Sh^c-P@Z(J|JuC4=i83}Fpq+;Pr43j|J8h+29hX~V4Z4^z5MR-AbanqI>CjJK(DkJs"
    ),
    "c": (
        r"c-nlsWpouw_w`#{tEzfS1b26rgKKanxVyU@G`PdT;h+b1*ArZVy9BoooP>CGwzO8=dfxx@-Z9=g?!Ebv0i(0KyVhKD{$>V{gbI_Ki?YW!8t~7VY9!aqzAorif}aWGb*&~x$)&g>!J1<>DWG?7zJ>eH"
        r";YOR>3zhY5mxV&t8v~tMf|+@}z0Iix!h^3Fa~um3chbq~LAr=9CI9%3t8;Kw*d}(73*rv`_R$|amvPcTFX-S(UwD#{;Cu`{VP#-8Tc>0O&zqzyx9v&JZeSbV)F9<6jKjNA_BuSuSQ2GtW|PDXJkxm0"
        r"=AcjbkvWe{6~pk8hi^jXIx<rW^1`1`CnMdNgRM?0;{1un5S!;`i$ra>>-kF^t$1-EJBjQN<8dn=QUmA?Y*1Q?0g%g%gb*Bcb5OP@^RM9du}5=6kQ1(RX-zVH6Df|Ulo+*h^3%}%>^zyLMLAny4{S~>"
        r"<(h2tbiDS^pk=58+hQDXSav7+KII^*r(bdm#7m$xSLrj61ztT#%UY96aLn?y3trBV<4V%YkWgi->hQdEZ{ULUk4*@wK{B(?W>NVWw;1(ZbVT6|@Kr0%uA`Q)`s+n^c4ZhXVdZxu*!gJQzz>I8s5D(`"
        r"p(fi0$fcj-90Qae<i6NO9rjjQ%xp-vAs;SkH6sheC0s7b&iRs9&PCppA;(1~$H_0rnfKspjt%L52Tv5+R358`OlK3wBQuX9R@n#f3C-OD$ZzPZ2df*Dv2gI`Yj+BYqiwCsj(l7rGtyo;Z;Qq>MPH$2"
        r";pa%}gszTVcoggxXUQY+9hddJru~&*sA3NxC&d-~=41ZQ_sT>yvp3v*f$w9Er0l_4(F;~6<FIQp@5b&VJDjay1&lJ%X%s36<-J&~gzH0deFOa)A;^(j)Hz>Rq>+(X&BSMr20mR)=Nm|E{U~$t<|M^4"
        r"mMTg*Zfln!>&0H|)y|UvC=!>p5@D`bh}&MMook*l$=xSyZ>C4~zs^yqy<EM?VDirBrsh>{!t)=Gf@An-b+XpNb<A4G4tPJYJ<3{$wrw&^6bAQ`j2s`)9cN@lT5vXdwxdw;;82T?b|j}S4)R%#)It6W"
        r"kZ3h!b<sRH90*kxD>K1iY^0i~3dduTf)DW`>MZ@1^Q6_Bwe|huin436Zh`lXtJXuh&{rA4#8c8;WQ7W56Ium@Kmn^0sV`pOY%yNtiK|z}w9wo3C&wjkZS<FOcG~Zdz4j1C{ojeMsiY=}vHoRm<b8{$"
        r"wRJqlSD=qkm+e69p~L4^A+1FzwT!Xf`N=B8TBgo*cjx0-UM-vRi}i}eq`qQbm1&Sk&TP8y;~@VT`U>TT6l*vcBA(%uiC0CqBRpefPzigwTGqJ152{5yWrA|prPL7_9aM&=LU(f%#V9ure;Za(DG#lT"
        r"T=bjp;+AngTs3%Ec0k+ih_|-VV;S3>*X;B3OrV@2$?8YX`zFz~@;$5BwMjd14HwsM5fwedMJyW{h@IGahO#cewbdd1%<c&yCmWko-t`-H0kbkOw~`kQBn@!2LUClj`I&X$Ey=))D0)QE@o-+2oDo}b"
        r"mZYh!3pQd0Ja^pHP)`~ZDB{?`lgXGsbL!P&=osY}E@ti_S<n&uDs4EsVD}}f^onW;QH1m}l4xW83YG<Wl9$$K(gUr=(bg`QF8bigKU=~f^<^NZyQA1d%l@7e(o$jUqraT9yl6pp{Tkv{$Sk;Fub|IR"
        r"96sUs#+Kt;Fv~1Wcc5!n`PC<A6S__eYZ@EH-Nc{qSUoKok!)sWHjuxC`YE^A7v(2jAkyKCh`<qndn5t<gIC(8rF-_k`F^wxxsAeU7OlSHBEL#5rH8oEMJ(AE7^&{#i^-d`K5DG;9k;dSkvwQUJ`|`&"
        r"b1DaL2eU4*#1x#7l+U?X6eN?)hqMnr4_yQESQhaZmKqVXJ6{Pqy_?Aiv<g45SHe=!2A4AwQW5pUkFA~%Au8kG=W&_-;!Pb-ew@nM1@BYGXUq%gB8IV<{<h4QUc<EsX23JUrg;<x6iV&yoMq>xi!-qM"
        r"xriipjbp4SuS911+tb7PI$A@yi#OXII3}j!!@v6Ao{ku=JLo0<OdF++2=0&G(<wgHd4P|kFXGlXdyy@0${J4Fq4E%-6=0W@1U%k|Asx{v-1ujN`z9(vyP1vD`n)3f7`U&7h|&ZbDyzxAK#k;|bPE1~"
        r"O9&6_6m#)jvoq;}X5($v23ROM;4(i`q!Y$?2L;s?2CW=_IW(Wrm!){Yl}j9>7vsa-{mD>hYHg(P=qtYE8LUpjZdhg1q!-W?JUf1TP(Eamb>?B#oipP0&UXwDe~<}=gLUAq!I{=v9iv>w5&S6}7enx3"
        r"Z4Nmo?@sOY@Q-MYLsLpBziGN}kMkODN++dmbQeHFDfRbp9O7<zGOdE68cxNt%==P@`*4zfEghjm;@!pqQVT7@^OAo#N6NdU7y%m2qoG3J5HtCAC}|v|E%^cX;LSk~%j>4vt6{BZfvXrcR6?EcKUN=@"
        r"Co1Cnu?fyrbhf9nYc-w;t<8gU49Wyu<2wfb!!4?7{T)T^fpkisD2qkuxQAVcj1znCu8hx+)4EQB5yy?S(JZTC<B!G_@=>OH&(9}Aw({?+70z!DqANr=l*Rot2Q=oz$Ut#azR41jS#I5A>n^mB8qfag"
        r"mFo~(gm|SbO2GxqOC%NFOMR_oR}yg@Zo!{o6`rddC;iYt{Mxz!1I0M}CSxBRgihlSrHA+vH{uiUJ|!|{b?9j2v--e$!~GAxNh_sxbW(T=QASNR0j<R(`Gae(=tE!VGu4@VC$#aVu<FVJe8D~nyG3nW"
        r"DS^8h^1<w7TD_pJ;sj0gb#O-Vngq;(@G{U&btv=k7_%MmicYv`+EhoBJ&#2DolYd~0yT28alAiZvxmIKL#m+$IK-|jlP4GMnc!7!s7e0n?zKEGTbS4_cnKQHmiltIKJ)S9)$e)EQP7vfo9kIuG#QW2"
        r"V2<y~2Hf4eL8_uI__`+q`RQT9P;>J%n31u`SyBX`gHfC<;$5IwYH@X=atU784apu+3g_1b(dno@9&A^DzeNZhoAwX7#76u5&dU4~`IOe%eL!yFH-Bx%1@42|X$h*O424N%LCQrd+&NH$Jwe^^M>7)Q"
        r"L?s-abl=%Xl%$%T&gSt>(8K>$%_#=Mexos+$t%H{jMnTdT8TH<V_~_-jAt1Z<V5+fYGar!Ol3(_S++8$9Z3^+)GfX*u7xZzE|()f8rT<9U0DP(Q<}M2k`plBn9C+96=6WqDn+oP)<#DQew*<0(Jo!2"
        r"kk<xhb$KrmoiYe|!%no8d=+=`jKD%VS&7BZ?VRMiScZwG2lR)9=4yHxdGQecaOPJ`>@>2`sptlt<h>~Fl3z+qUYV@mjiC^};4h&><19QGc8HmHxzU&OM)UAWYa1*UopJaZcV>k~!cyEu$qjw9l}sgC"
        r">Ila>={g2i$we^_mkE3!sb~+bX+MO0Vi0cQ|Cd}v8*ygkZ_yRMwGZGM%CngKWPx)?U}11paZ<e;r-yD;9FFN;HRuvwPFw#zOH0tcwqF$}7Otf&a8`#&;4*=2MjJ3sD6hO{jjj65So=@<ApO1Th%iWf"
        r"qk=k@Z-d<_-*Hbl^BB5P?v(I9VxUA|%BRBtQ4Qnd?n-a<kpI4`5wFEqT9Kg7VjcDQYB?|RDr8T_P27MiH6xfRpFh=KTxvT4k2mWPU9`p->AOWDZDZ7P+_Za=g8pZYAaMxt89JTBJHQ8DDdi0evUiie"
        r"r9#FV_edpF4QI29NH+<_zkl|@1s!+&7u{#1k7rKE7xEg_WCwi(UAe_-^2PHB<`S?5viWEUUgK%!_^O=5SIyO=4;qd$JT*`@_SrbDF6QeXQ^q9cGI0go8L@N$9}2G2uIgQ-HLR1~c1Yg&T_A@{)K++n"
        r"-2gU;oOoRNLG*|<kV<dIPm)z>%iWP;ElKkib6nyM`Dasg<5IBGOd%A7<FWxkzo5SOp?Mop<#}!PHxj={E#nNEBe$xZ|Dc*jjDT1p3!TBMfSu7&>bxy}Wmo!NI*%|OKweZpZaBaksq>uQ-r~xR1@M4B"
        r"VXO7u>N9dYsTEmAyq3Y1q8MNq^&FkCDcLBTRY7whchWXgk=-;UJ=*PQn~clO0pd^EQNO6h+J5pPwG7tb4ew8<im}ilP=~!j^P#?#LOO~S7}5t}8~!zeS*lnKtNia-VP!L<>s#n`@fZFheWh4WtK#=I"
        r"rUPUeq$@tJjrKxkTaebG5!BHa&?2%Gd^DSog(6OAnu;I~DUbg^>tTv9pU%fGechE^u-?{4FJa+C|9v`Jx^lQxSk60Mnc~TyThK`8tTYg#aVuU0_fn3n_7>a=XG1IfZke+r&u~w&7@H7S=xT@+Lcey("
        r"Qc5gwX7~yRZ?o>R3RW>v(N3TzMK);r=6?2EsD|50oRvAv3Uap2`05G<OeO|qsFzSjsF~mlIb{!2tNG$w$yOvi5?HP-MHJSWkH{Et5ubQGkbDm*l~O5tC=Uv%mwH9{8l)#&&-%>1@9do1L2b?o8ckhy"
        r"m1bmd{N<nrWGuNG80}c4Oo!)*PsK!M743OYZ)=YF;dhtN3H*dw)?dM$)4oB!dtz`pDbFvn=^{6L_EdIsQ9|Lc^_*;!J*N2g8p>dI=ah_0dF^OtNMM(E<b0UCKeWAVsK5NLpa^ZNb#tsh(;$EPE$49D"
        r"4C-i0*(&6KN9jFzR!2MkK=&}~0Q-=7J7~8(nfZNhoMr4PG*Qd0^dQmZCpt!)!36?)SVQzL{%lqtqhx#e@Zxi(k)n(9vvMAK`GZ`i?KQNV<ib_oP^NdNvtw}j>!3Qkk~${6sdEEvLW*k@<XJt!ZBkdd"
        r"lDLa)2%L9pw6Bs`zC&y)>MDKmGub3M;{ET|l0z==P7Dnbk&diiK4oc!`#aOq28SSVL|vHJnhmB?&2x^4${aEv@s2Ai*-fTsUbT+$4ZllCLOOGqE1i$*3_2=hs(Y7c%tmT{$5neTxtw+t_ab|^MmLEu"
        r"a5kf|+C%9EbF5F~ip<aI3D=a?j>Q>MgZlAd>ZFAJA%oFYwT<VxyEgC6T6tSS1UajhR!5`zu*1{K;liuoh1Q9ULQ8Q>#!Qi!711|3&f7C6_Z)IQ;8SQ?fH>~k704uiekB$rTBB$$;e=^{ysVe>|7f$N"
        r")Nct)K8^|9EV?<$dKL!_vm@1Sc70-L$62gMgocUb+zt6$=JU66s&)|5tY|1`4x;(RGT0Zh3rDzmd0&N8;0GPZcLOzbo=%Sm#=NqlT<SSOsl$4#{)_69`6)}C-|=kHRBx_MM2zH2(#1&C)^of5um`YF"
        r"DVF;KKh5?A<~hsSSy??#Dcqd2<<Ydih?GQ<%2Lr6cxO(dO~evtmM|Lic2IA#pjGxf^`jmx{#9c=|G1~v<<%r#C;5|0jrA-^yoa3Lt!hif17-DU?2b4A`_dls6>Pj#MQSUJ&hoT&Rp6Oeg}_Be3Hvln"
        r"_CJ)a6k&Cz6~%1m6+kR6S_e7IP?}eChvfLeuEx9!OA))EfbWVLExja6v;_Pu8#H(H4S3vwe`cHf?Uf$teQ#-ZG@s9Mr!11nSY=gG&!Gf(l={%|02d?Q^>Zu&ormEmM^JvY!R+r4b~CD{`JJo9V%kFg"
        r"s%F@fPD`(d1F(q?qjSYLaQP-MMcD+^t!#9#Xa;YRGtfD9!0&VR<Bau79qo=671=c3aAy;Ki(c_I!9K`j=3tgs0|Bp7ZLS=I%lcLNRt$$lo*7~S75Wi1!A>QMy_+1LxQkxVny6pxOC;DIi#9^EWsvrw"
        r"J|qS<(yFKfOg7JvIwBv`d%0Cv?cO6&ZR|R16{bD3<qoRMCkuYLLhkZ&>V5w=*F`IlF{`p<w`AH@+yN_Ty=dqBWtX@2IGTBXIv5^AkXBgDgEEsmiLc$i?B5LeGo0tF$*f#p8Eb-Gzyo87RM;9g^05VO"
        r";NGKrvm>03y%8vrYbrl)Bj?5Ry(B9gZRB^nMBT~olxSxPUPlUQo7D}d2&taZRPO0$ZJq0_b)E%`4%}pa`7P%wYb5*Ty`WSft?Y-igE$4jzWeMLdJQejDYT|o1ap4QL&Kc2L}z=t<Av5roRVo@%P!>j"
        r"<iCQakjZ*ZwX{@kyr;TjpHh(2(#|k0K0?Lxah#}K1Ih9ZL)jtgt-XlV@sD*rw~DbM+70wm_VcN<l2{H^0{K`jv;%G%6{V_%!2Zu)gHriO^$jxMnQxdQ*6v9E6hmRCr<rt-)Qn?Nb5q#Fj7RD{<rfsu"
        r"8?(%4JKRsL>HN-n&_UWo^`XqL(*7T`Cz=F(%_P!9)P&RDcjMlUYrYCWF+5bw7jP;w)zcYc+^6_ib|oz*nNB8{S=AHh9Ym!qbF9KH(pulmCZi(|pH>Ma(9=d0N2*<k=JNdQY$Arx810(+U1sq4j0?(r"
        r"h_Y+Y$)XEn_vc}k(PVff@7h~bgieVeN@jJEZ=<U(@5|a7Tr6dyyhO5A9yZ=L7HcrmsLKjTb*=H%P$wwIpoRXE>QdcnGWv>%ben!jDli}wxy$i@XQH#UuIgL+HhJogMvGyEl}fsZYT(co(u$}VbT&_r"
        r"1~M<ZCJqr3)O&n|R8c7Z1nYGNyCF6~-Q>KkaGpZf2j)A%>=m@Ny%4&a8Yv=LK((I}lqkm!1^86;dq72B)G+bg&Zp+fXaoJp6El*9A;~fxha*)9zyrNC%Y?Q;t<<IBFLqzY&VDivBh8~+r>eHl(bJww"
        r"gMCw#x3J4@NZZLKP}g6GEkO(6j_D`0<Q8pBEQVG|<s7kJvm-`DA=oCq(O$`N2YxB(5Mwa*T&#okz9dHEo}SSErKiMbaCz=?H+!TlaCEa5(n5B9zLTB{<Z^Vh+t7r-4zvm8Sr(}xnnD(BEhVTMgqxR1"
        r"AyEtlCKYzJ;s4MVqAT3=6;)I1{qn3bL8af{6_@%cP~CNfQ%3bws5=wB&CY-L6`I>q8A3@Dt0rrX7C~snB=x&;651MXX&%%YLeq<*2wKTpqh{vOB!|^nAUaVmp)$UewDm4fHo$K?Uh+p7c<R3_S*Qi%"
        r"w)T>)g2Abj-KYrb8OZG%#8=Qi&8xCQcJl9ZwB;Qr@y9Ah<RrJyZ=wT)_{Yol9|~oSHuQ$n)3J;pA`7i-lu|L@MaK9{^&`JP^5~D5VNW1=0;f<f=~G9fPldortvZ$L346^kq@GB@j*D4Cv(U*r-QB^%"
        r"@baKF0`Z5gnaO?GCbN^vR!Y%T31fp|$N>62P{7$u`InHN6P^9pM(e!_=0l#}k*sX6YO2#y4KiI^XUjx6lG)1~i<GuRGjp>pGF=LN<*w1FlYP{w=tsp3=SsV%9po(LSLr(4<yeBolBu5R&N?`PED!Wk"
        r">!1>3PvQr41>Ru^w%>kkyVdVvyS0&R^ED$6tW;W0Jb`P04Xi181E-DI(*OR3xEH%Z3t-J2>uTqz7&L+3vwu4artPGYX+7hEqpGrvY)bs%Ito9@x<G43G8#lGCQlG`9Eah!m0yk3`|)XNEIML6X4sn-"
        r"4<WnlVAfl_fYTW@)ntT7AM+e-APz#GACFztMN>P(c{Om;G0`q#pLC@8bHg6u(Wa^$QCV^*{h}j7X+{1GWKxUEpB$RrpEp%oD`%`7td4cZzRQk_Q&u0=U3-pnNHsUe6x|9({4H5=bOw$Y;WUq!0^482"
        r"x<>m}hAt5Y94mbhIGb~*=X!89@migoG@IVBo;vm`)5&bD963yy>5tVMN>0)x!L4?*7CTeyZ`5Oc6j@nyeVgNhJ%;W|8BX2`O>WCsi16i5=O`~>u{E5|lno*HcMgZ<g`nv?zk1u~iz=!eGTiQ#{16-K"
        r"9Znt_UN##2fO%f8`ddkX_u4>K3LSv`sX8rf^m4qAK3syw^4>IDdf#1{^?kgrpsU=xAu>TvXkTa#G#)yc@uZpbq)}grI^DkTU{!2WoBNh1B^*aRvx466I%@6ISaOvNH#e)M%#95xZJouS3GrzK)GIP|"
        r"2BnQfmDv|#nIq2bM_(Ev#BTah%jAf$i_n*zAp9G$@d0$67zxBTlx0X7@tE1^P|*Z%ViRSwdd6GIJ(wS7EA-MRmL17h?`qD6vC+PhI4db(M6i137#z)5p&n80fk!LMa!4Od$`~M4&{_H?>8(NZh4qM+"
        r"p?$UK>NER2iTB5#HPTgV(oNKZ-GS}2j?Dg+W)x{8v;V})`>wTQ9RJr*EI^f<&g!TTPg0kqmY`*Aj~a&>5JS%lBM36Gt5Z=t43A%;cA}l^9;~*NS32h!rM3NqUQX*lCW!ZRx;QNp<SWasJc2=12O2JU"
        r"xb*L4jta^tyQ4bW93Td%C-@rsGyCOhDDx_U>Ef=;$ewCrB^p-i8oeb}z?9_KY&33WKc$s;EB=l$)X1JrSNYyTxZQ--kvfRgUeLlarTUoPrT5o?w}~}zett#0>R;;UE=;?xn!`Vr{4hOin54g^dKk_^"
        r"{?(VTYUm{RQx1vaEHCu5U(=#y6wk%3qR#dP8tL7m{DhBoJK9CgW}~kO+b_@UhskJt>Ba?<qSc(}upP(3jgD-Ebo$+_Yam0(fO|$Ldn?w1*NfCF%2C*<U#I89c<Ac6&4XAQrIYmeIIAAtM_-9{^3%&|"
        r"+hkhKwRBQhG=>j>zo{x+zO!`sf}$wo{<z#RMyniDO(e55+A^h%dc+sw`o=r5WhvLm0lTaE3#Gs~!-unx)y8r*OOnI9#5(MpHP(@bH=&2E+hP>`p&wOM{*{zTbCJ`M3%AHKyXGIk$|y_VoaH5>MI|Vg"
        r"e2nc6JaSIqaWvdY7k=s7E@wx+oJM;+kRqk6%KkpwZm9eP*^R&GOVJuc>L~ijSgCUR9ht~e<Q;P9M3U`V^2NIzw%NaBldcSX^s%%iss(4w)iR*~Hpg{VZwI!yVt8fd)?T6w?1Im9p69=4lD9PJYmH`O"
        r"(cf@hFNg0ynBkHN9|_gcSJFY|el-jKNY<N!WM(YW>#7dEpJZelQ+7g8o<Syx3Q)uUj-Hcxu4$c=_YQ*QsmD+`Rx?n>IgGED^L-#L(;EIrM|<9j*7nEC`7|<j(m2r(uJ~rN%*qHTWOSzY<#{0QU=c#A"
        r"7)4|<Z6j6fPy9S7tUr{wG>&wWxzr7wTl+{m;f7vXHJTsghok05nM=ud_xoy)rWWwK-9^N67L(qIE;Xk)3Mu2se7!krA*Zyh>T#5ZJoufY4kGE+J=W3M$TJvLlCAbE+0%{8;0bh;xC{;aU)V4767HKL"
        r"Xk#%09wtvfpJ{XBr)t@?s2W&6IvKfT>R>X?I-&%V<=QG{%MBWl9HbV;Nmdt@Z2Ro~k~|VDldkcn!h36q+?XXWLsMB%v<irsl@^kmmouTZa++QDZE!~LVr*I9B3WfDRrjH6<h`~Mx00WnLmev_x4M4`"
        r"wybd0!u(45Al(X*nn{OB_5|4iX2AttFSZozg0W^PT3z<3&2f31qr?DOK_4#rra|5W#^7osN<Yl9p=fAtPEz7wpVm?Kt-~<f6GXEpy5(jUtn6f;2w2Z)nzkFAf_zqaT3Pgk<$;IPiT(uJNGACuarr;R"
        r"IJWttf(nRcY8P#gvQDk*o$P+fPqGVXXUJS@u$qQaVXpB7XC{yI18h0k2RoCCu&3rg2jPuqsx?~-rhW7iQn7JFq$k2x-i59b{b7`yCf%fk^_>hACE-{?DYc#dAJ-J#gY7aiqY*6H`^*_G`~4yxBQ4Fw"
        r"tP<J)iXEZsfR*|KNxS{vR@yu|*0><4ES+@bpSVHpYZcX>_E9p~w-!3fzwIZgKs|jDt%YjCa&wDhdJ660uBo;B?PRaq%w7hbAd`*p9&#Pwty!qQ5}9LeVT;jjc%;|CPhp2%opnJ|p_^wFy>6US5sxPc"
        r"W_6L97S%hbK0A^u@vns)b`lvUiS3~O8r>v`E!8|ix(f$fP2SHepVv8r16ysxi*hX3H`&>i-=$OhW$;ZnWqhY0XgDOAEtT1@UEfF(Wg}hd?I=pqS9(WzVi!mS`!Rn(UTQi^w3m?+awmGi7V8x0EJC5Z"
        r"7DfxALNMQ)B6B4jFZj_I5@@L2)p1Kc;d0Lg^4#KV8u|=v&3c$aZRw)L(Pn6$c%Nk^f7)+oy7iMAR7WH2iL_XT2^V>PI$ZXM)%F$1u9dAcd1BRJS2|WUk>6%TcAaM@C;XUfH?y$slC+1}nU$>&ukWCd"
        r"Qah(o^0NYXsHFJTyc7S6ri+1g724as51QDDq_U=R77J-6)CT66he>gf6V|29SAywOt)*H~>?P9z`N=c04J#&}aglLaxd{#<jhfQeTl)v#srF==Vzwj0&;+|KofFst^KG596}90nYXs^6vE~I*Q{;wX"
        r"UKgrK-Wkv69v%mW^(esR1$s}?Mkgx{%>s`;jvkihTp(jUDX5H-O{1i}5AKT5b|^iqEkvVbL%L3?io(!I3#W$o1E!gaNm1#k^}kJ2BefH*R9=;pG-A*gHrju{`7ggj|4wg68riehZ1fN8Gb`Y8aM6gB"
        r"?W#M(C7-0VtQ%@k{)05P=L(QHkzdWq*O678^I&q7E|lC8X+J?NB`@rdidA4;au~~@m32<#tLQH4x!6v(_-8x1^Sbny?-GPs`>98Ck{v0N(i{34wdrk{VR~9I>NU!%p?n8f%9Hp((oH|j2=7bI`i8+O"
        r"`vmDJ74x2#K-uA?*<0%6JD!ucnHA7BIM4BubdEj<S#+A;?cBo0(P93VP~ZAMD@X^9H4Z9sV1cnnGC>s><|#|7n5ESMd_8Gl)e|?!5&aR%&Igm{{vmMBK17BK0+H4XR2a%xqohuM;Eri8=*hqy$0*){"
        r"t~XE0ti0i`?&!v|(Jk66m}qvSZ$&v+WBo=AV3-j?FUw3ZGhUJ&#tW92k0PUFE-WB@^tsH%8<O9Fjq*9(S%1pDl8o<bItf7>-#6=$F!3BWeUgj)VSIE>RI<^kzA!S9YW@n&{K_-(${S0P>?5qRs6g5p"
        r"MU+A053>=gA`Ez(?xw4>+>Y*OAt`9&!Fx&mz%I2IYEPO5I*|LOo8=Y1;D=QL+0fZIPl-&8e`3QzGKoBnzTQVlq@$>(P4HWOMD1cVCVvFx!&34}Tcv(LZt_=J5off0f%Y@z3e0wC8yvT!kJmG|fohge"
        r"?t^ajqa&okcPBnlCwULM!@0@k>LpNFwRwi(uE>wFI)SF7m~lfk={HcrysV_bJ*^MRijIKdiJ{%~=8mg&IDKth=c8#>?X4PVXQwItC|G9IrX6L6Zecf(4pz#{Aaz6-tW1i;3rRV>rP>XJkV8f^N`QaO"
        r"h4c@(&GWsT$S7kEdnbOvMe`4ZLr%RhJ0st=k^eVzvqsQ@Vmb7(9cZV_heFgXhQPC=oJv*I@W#8&N@BjKt--;PTNkr_G6%*5CW#2zP_~Z*+ad#uIP@1(vIOZZ>9JE%w6h%#&<x|TD8RP+S~#oov$UZ#"
        r"ABtM#l`Zf=-%THi-Y`3TyG*qNQr3RTDZQ@MR6p2f$sMygtg%bVotb4GBsD}fxcSRTryIJu7j-6UwL^FXX`)4_!%;y}&R_jME-L-!93-1-&<Ch%M$qDtd6#=8la-RC7*b`zOi~Jx?%Ey}D?Y;9Kq6@7"
        r"Oj<ymN_QK}ce!R%mG3(mB0W+37P}v~k4md`#3nwDEwwJgExjpDkQCa3g`?GQI-NR_?cDUOSyi;AmbPB~Zht1X&1TTu+J}a~PxHCli^9+*`57yW+VkS<r14g?VH<gM{)1-MKFPZQBWMmdtwzdv*r1=J"
        r"Uqnyvd3w<c`g-+?{f*SKuXB^^)vCz$ahiM#Oogr18xk%`Nna==IdHVONzPk^E@?4}o9x$zG9gYuJ##YJBpoUfEhRd@crPR8jiT&^H~>{FFS-IN^k;Opm;)*PW6;maNsEXcu+{cSHm_*DA(><rJWC&s"
        r"I<pO83BODS8jqAi(95_-gQQP%*J=q$hw5cj)80kqnJZB<$RQoAz06#{uQOjs=bHz`DeC26yc3;fwUa*UMT4NG(TJXx``^e@K@HgZ$!Pltze+OeFIbvAg#=l_(p9ob^4lxPuck=B`Cl5&V@f8vInb9h"
        r"r!gqIvWwjE9%bW23DVMPr!*(;O&1FjZ{d!=r|j{+OkEjAY%V{8-1Q~U(&8!f<YnYGoie7=Ah7{n#rL6cIDl4?;6O`wNj`|Ps0$h7?@uP#m^Bm6p}2V)acE<npylLQeei4|<56i;oE$LDDUHZmj$~6W"
        r"rWvxitfl$I4shCT6bVO-*3=~;;K~oc^Bg5nGViat0{dYCIiz=1U(3yN2QG@wbdU1UZcMxA?UhK`x@*z#qATd0;ruqMXO={-*-BoQcV}VV9jr0B0e7qevgw8CIT%ArAe;8eu0-qbm%NVTwg>hPlH@Bv"
        r"dyCGni#J8RVZ3=y`eISom{=Wu=atpg{uoCiae=>O*S$-~9<z*k9esk`+7+CG^wux2C9<u#(giII@sfT^n;pbd`Vf7x1sUUe0*F_qQ)KpBG^0@jAS;>l5fx#eHz2z3ek`l8kd5Vacz)JhONALm1(rwB"
        r"?*?;>au7P}AE{rAfF2nmXlv!YokBG0CU?{K;<<f|1Zgv2ofRWVzZ~?pOQZTQ%-lul${e^KACD)Ik9r}sFY-YFL!kFi!x~KMikUFLvx@x^Z=jf6QTYNB^<e2$+n|cC2Q4dR!yz6jTY8wOlgy$GJoKEy"
        r"?NK5O&<o;1WWBzT6+~BIi_Z&3?7@=zr$f9{>`u60=BDK(s~7fBIo;yyuGkM=Q^;!<=&$KPxf?A42jp&KqJ`xdkGB0{m~`dmayP0%!{42h!s-Nck2hpa?FN>dWDI44WurCxhr|&2r()T$<b$4B(%vEK"
        r"CmAA2LmS@^{+SN6-ij2OSv2B{XtJS;X%JzTRpvrzW3uc?P2hbXL$<$3{IhI-*-?VMj)eO^lP>bK9`gz^4KJ8W<hFDCS86?cOLmJMS~>No*u_84iTXj@P5Q2(GkgI$7|FB@>JM-I->}NxlXGTU5lYV@"
        r"Tkc)Jw+Y<*7a1izq_Xs>R?-vpNuN@ol)n$^E?K0ZIh3aGM!XyCrR{-ma|Qh<PqwpVqXAIWXiTq41|F6XLYphPy`6;F&-eurC(`T*q>k1Ro><#REBR^L<TmGq<K|$w&A)NKU;n7B&~|dd+((Klk@&j5"
        r"Fj;P`p~b{em~CFd3-|%Zj>h5#9w+{r<kfevgQ5~)=4yNc7q@be)o2Mm92kop!JlR=ip5;%u8ozYxVJq4ev7X7P~s3t!^LPGeG~RVCSx!gf>wf48!g&V8>QKAqyxT}4Bo+dBDI_kMrW*)gkO|J@nF)_"
        r"%#P+k6+2v64o~!L^s5MmE?ScPmGqbUmPj=5O}^(A|3^vtrQtF!hbqDj$%^%bjf2w`E7@sZt)nE{!(^fnga@GIP{BZw4ZrC&ttOrCVW2;@<Xl6niewD(*at|svBQ2V`%oe20}D|-u%wH35CX?}8LB|O"
        r"7`G(T#=>3gIP5?^(G7}Og_SWfD@W5e(woz@LQ0x!KMn0A@KpS^XOm@GJJ>HhxUFEYTb_F^_}d&R_v$xZnADKXL$~0paa1yEh!sSu$XTYFJ!QJikraK%S3vGTPdLvNIo;wYyC^HQnn|{n*+zsU`w5W6"
        r"n276%cCf(efyTlbR9dRhuSKHj(A*kBdWituDM_e>QcUvgKX!s>0fxvbng4ZiSv45-Cad)9_%vKM{_|U<F7P}sR=B8!82^WSHvaQ3lBY|(^prGw&DWRa63d{3g_WK#+^9mYh$3>2WBDmUkZunp7pwv("
        r"2SiJ%tt)=whMq%8SMrbEg3Xg`H^vCY|M~oYu|b&uD~uVkPgI7#0_|`XzKyiE{4gFl_!vnigYZC^R9CGDl3Yt$BV?BT!sYzolCyT2!Bpdeptf}jJ(1_I-TH{aV4UHkXQV^j(uygRPa<ROUhqK(yCvDB"
        r"RfQLlPg~2hx-Dsm<GW@(Qd`pLq-f#Rc!b)<enCoV`5bAe6-o3Z(F)3Vh_C{1-rPq!h%FGA($4YNUPuSp@0HTz5A7k#C0m>~Fqu3P2L51IMmr$Rs30k35N!Q1Jjlz7tB=rY=;+TP$)f<BAp1@0j7sPX"
        r"EADOM>cs1^f6aZ$Rj8;tStc|Sj_aR!Ub<QvsK(k4$T+JB3YU(1fi#noPfZ)j_VO^&n4f~9`dxZm&N{c2A-CxOUMk;lfO&(I5XB*P`d!&c2GggaCe-r3XWafz3(df(zfv6^_zC*n&QD6}=UG>D8M+2;"
        r"k~t^|m$nzfX;YyMB#CZHi(%FIW^%}GuS7vvxf8Ks9*ok`;hH#(iFEI7P|LhcN{V6-=R3=ttfge9ZT>Q<Lu#b2bh}F4A0mlH^6q>Ytz%VHM#&~RN^WTt`8|f8Bcb{;X4&J&8>@)a$6o0;O+_3YmwuaG"
        r"<R762p8}!AKziao&!QcIS7JIoYgd3}=3G)nZt!%Yugs^b!VO#fvt$pcM;eQ0{Oz^oz9(v`2eeo?FYoYHO+Y2cR3E3im2Pm}Xeg7YwG}~o%6!U}7N_Rp6=`)lN)d2Lo5oz|9Dvq=q>B&uq+J!wg=(fH"
        r"@74s|@s^UtK6<me-twL-r+F8@KsiW$Egp9!kF*NvCiDYt`Kmw<xM>ui*H9>|H^QL5q>Ihw4YUjHnk8uq(Gk9-ZxS78dA*OSNQYAR3RDnXgJ$MJ<sH1yYA{`Fg1v#-iXWe~g2;7o8NaedDYZpgXlv(^"
        r"$xy+3DNno{bpPR1($pGA6+c+hz+|XFbaW40gsFiiViDb-0QZpyy|MC_?0N=?kQC6+TNw>wCwM>Zp@+=1$~M@cKcGZ1$R0h7r;<>VF5PmV)eKdGBjy^J1p=$7oL^*d{_c)m;uRmt+Upl^BsvC8eKY<B"
        r"SM>q1QO|<`fnW&b$z+r{LX@C)5s|ZPujhf;qCBLU4^exWRFTp(U694+MpL;)CmJQ#8s1kjY6a^A%8drXE3=m}9Zu<MC5426sy9=R?8rsz&-^C&Dl|KSEHZ~FJ!L-4x67bBa_2{p=F%ryeJ|&%i004%"
        r"`c<5tXs8c52r0grbeQ7B4-KTOl|2j5&a%<u_SR)DcrGHWV#+2k^)2+8=niGHuRzf{+||x6d3c+-la!M^{8ef<x-alh9U;DvL3TSizppyR(NGl?L6afi`-ly^%$!dSql<W|k&JtZ+ECtFFV8ZEbycc3"
        r"7u@z1Lp8|*<1IbSe?eJ08a)^Np|KS}Q@~*irT>cha6r!a7%ph<hj(HM9&QbhbIt`@Y=X+j9GEV3XJ9kFvvP?|Mc;WmEhl@^YY=E48VN%JS42KKLMh0%lXN{u=>gBJ(`2l0z(W5ou}$XlKwe8WoFYmu"
        r"I4GXTHZw}s`5uxR1@o?Cx>X5fg*dajbd)c6g(sFjp_jFH?1H$$m(omDS2>aThEG`y4N)0X2e46^Zz1vKVDXroK?V76vR(g#C&_8_u=b*olD8(3esXtr`G?B+Hlnl5(o_+HcrZ;hKcLSteP_uxuLqNj"
        r"AbL|c;kwpX$-@Vd{`PM^gCvQpyarir4pcgeczjOkT*onHb<#vU!jr#FaE=twbdGTzmn41BIH~bxeneAI8vbTJkmOX*vZPjPLAmq~Y!F{U#@M|ir-zF#ViNSyJn&8I!_jsg)E35=XGmFj!jUPLX{SJK"
        r"$4lOra(g5?3-9#Y_y^n*b<hgPuXFss98G$oD4bw-7WH7FHCayfk$Fp!dR}<ri4@04X=4Iw!8;L;y%>2V%_f=UWfLqXUdc@M27;9vIM}`f|M{1xrd40gwFs=2J+&$fHdo8J5`aXH`dWM>HT4L52d1HZ"
        r"k~aov^8}+h%EtdD_l(!55#&^cNevwKKBph~8wj=<C<9@t_$~?Xsh-Ra5g{1wOHNqjQ82tPyO5S52G8_7CC{`J)?5rD6RbXx4yGHwm1Qy?Dx<nE%qYk=kOr1Q#-Z$dD7kEnlTLlYS|FLPyfs*I!Dqb1"
        r"=ZA9UG<uC6fj-tA<d=!u&C0Gcg)ZWq$P88W0!mgsiVU#_!fO%48<Ll1n9@yV`&By!^5gq*cFn{?d^hfv8ZEAoYer`L0G6OUQn%mz+esoik1v@2`Aun7rIpA6Zto)+%U?n*+eG7Foj4<jWRZ3hd}0z_"
        r"WQU>>GI#$Z6@(X8@th-|KVeNpC$d}4bOd}e*2o>_B13vK)$ibPRt_=<EyEk^P9i&8vIe2buo^WGK5TovP{o``uk*tY%x}y6TWP&U9bvpUBnkr7aww~DdwU8z5xwy)tD#a?X3R}n7a?%M>?mE~D;}8q"
        r"k>x;T$ZnnD<*-hA!5>gTTOb}1FDl9VkwoJ^|8ps`GDv*Kt^Gx58JYe?Eeq9zed4;na8eKO$;63r^NQrG%)9`ufSQYYc)7PYiPJG#Bc8xm`S(@i>Hj6uDhSyk6XZ84^FbuSik2i)idQ37tkIHuVy!<B"
        r"mQ>eWJir0}Ja}WiCT^+KRO^LI#2eNdQ~>6S^CB6SF-q{dWVu}jzKQ}o8+m3nkbCwV$H)%+6=#@P<({3x4PV`J&lF|UO!hId55=NFB-$5EhbXOJob?)(D;>lXXqK9;a=Q*)Y+sdmnNPUUdC07_AfLrs"
        r"$;o9Tw-iAoL?Z}ENMYPdT>E8G*5;2;R?<={ES0bpeFKNy4w4K^w;&aY^B!U%+%}I$!hM7qN_u~l)}Q9o$ErVVoxJCTQ4};V`%r_MlDU3pUVPqS<g~bi7xL<&HFUBwp}tZj#U%4RNxezWN$>B=zvGG0"
        r"?GiHPvt7J7d223K)<F*ea?;WIBfw|@USZWkWuY8uDg3yQuSTGtqn0R08(9Y>wRO;^;1^(uiPGmc83}l|IfCp(NAYGWLVjvtD-tz^J7|#1#&6zXWR{VWE#z5<V&{}<{%m$uCO{40m2Nb_*pAEF>)?$T"
        r"frISs^7@r_F_ak)Y9_wnvZ>kGW3G@Ud?~CH7v#Hi)b4{W7D?UKgi7c?4sqI-U7M_S5Rv4qy#i_*YiTZ&SrS%?_5<HByOE{nAYNy8l`JsOnuXdxq&z_veDD?_amHDCg1>+w{E_Gcy{ryogg7Co%hGn@"
        r"iuM|KCPv{jyQWn3LEDnrC$bx)VYjvr?#pc~ZFj*<#Y=o8P*Pvac8lC(sTB?zj3%^%+~Cp>Z56f%*?=bE{nmJ);g!}(NpF#;mw1nHU=M6J8AYNO{I=dpx7=v`maS{1xF#%I!WfGu*x~R~)Wa_6tTFhG"
        r"oM19`p~m6{J{^14Sw{r1TS^1eoP6-RX{^kFL~AVsDa}MfXq=Wut<BGp19oLvU5tkI8kg>K0=sxl)KzxSQnHm@&&cpEcO2p~=wiHAFU5|FpHR-aXig*T(0x3^ZVIENnirxvqA1)=|46>;Cs|=Whg{>!"
        r"r4GN7?2^k(?Gd)DyKqeWji*SRm4(0Tx{xG_i(o(*9x@aS17RP)L!>h|^Cr?e{5KS^PLkmwUh+<Yz5)DV2)=HWlb&1%wGf|haNw{Otd<vZNSZYih8pwfTTv4=gobtlOTb_>12?cZK55NCd8JGCkPh5U"
        r"cbn_zVSW{I$_Z7I+%Q7Y&L@!r#u{^Qf9bo=L^v*PcaxcW!On&>91u;#V>~zY9(^sH^s=%-deCZZAEb)$_^4eJilTDDgX8@n`b}0-v?q;}R3jVph(F-DS;KOZZfG$kb{4p6Erms>p6m(lwTk8hN#ci~"
        r"oU+m?LPm-^xQM=7dgPyQSM-z{Ut7-fmaWKbDI+Ojj@B2VWR{e(8%zD%#@97n_s~V+HXN`jKwUGMU}Q*dx@j%8Zo)9s71y=C%J~kJ@7z^h|EKZJd`g(yotKsaZdu7NOPmu4c$>A#t^zTl0xm2){Rxh>"
        r"ohSxlshKnQuhdPjQP0Be!fC58)U<xVRn$`;Xksa_!7d9$@dRH(S`1~8DX_-e52sKU>Ek_(VzA!IO=d`cByi9CiEr2loT#qMtQr1SM3uBYN}fVH@f1HZ-{6mSJl2(~-#<Cx_zwC*i4%xi4D2GS&@;RP"
        r"T|q-}@ALz#CjXN>w!g^k)c_K;>+&p?<6^vyY}MuQ3ExrDN%EzGFTsQ4S$*_wmA&Yi^w#mDqxdGbuA?znzGG_)c8J`^mf|iR>X|}s$<x28Oq3@dq)&jCq8omX7;@lCMqRifXW!H=kDH5=cuxE^^{XWQ"
        r"7s_4nH`LLpl8$Hx{uj+d4RCQ!Ue=%IB|q&&q=qE6ocbELD8}L{JR5jKPCPVFmNbNDdw`_ad$^&m8hyrR!7i&5=_Bsrp|Zui7S(Y{I|W;!h4>fm^wgn`_yRa7pX(T|t#^UPq8a`mv&vMwMt)d<o7)BD"
        r"Q|-Zxugnas<~*ScRXVVJ8Ew?QI03%M7S|l+1imsw{7Fg&{G=8{*_B9ZbPl&p-tXv4=URSJS^0q%+K*rf-W^|G9ZutUKR|H96Qz#ll;$;U+FpEu)_OZq0zJi+`3X9sx%ff+U1tlCn@!hdsDGf1WRjMR"
        r"a%AD*#wt=sIgC$x(phWC%gJVcnqRC2zy2FOi=B9{H6Mbd9$O^+WVa-brYPHFGgug?Lh_><_#Wzp2H-!u6GT6H&FIfMpg6eb|3qG*U-+F_n{YG_uh%#8l4OK^iVP9?pq2I-K8OwYwA}@=pt|^^FCI!l"
        r"u)P#F$2a{C#a=Q(N31V83eB_`<RdzQe;UEWM1!&In@ltKE+}G+k?KsvhxKKUCI;YZ)*p}?6~#M}m(x0=2>*mv;~*oF*CF@JY;>6D02}nzpi1tUVf_hzpr&}Azl3;CIvUBcwO@exdOZ?>w&4S2G;EV^"
        r"x>H}vbr@hBC3QprC}b>$Xfa%pY9*=GQaDoEAhRK_76WVW6I27$#H;-MXdl>Wo`Wr@g={JXARn$7SOq_DcDo-gf|InBLW4_2cA5#5gJf$u8YdZgE&PKjV{QoE6Q*0)<r`hZn%+TbpdnV|#xbPgTyf=D"
        r"E%6c^AffhLMS(GVt8xPO<;}$`IBjpjwkVI<;ST91S#eUuDke{B8qR9Bg&O#>r#re%Uh!|}hRnEdB@$2P!<8{O*32nsVFcPHy(5RD$G-TPsD=vTTmA#00ogApxId)G)-oUeX<ma{azk310X`mvSQW`M"
        r"NmK3YpHk00%LQ%}gkO70llEe^q=)s^H~BM(T%d-y0pB8S;?j0A{7IBRZhXWHfjVLdDuDm8{^J#4N!ieHvJI)qcD&WjDwe}0xwq}`qKvjQh=lPgc%t;XO_Ig}k_Y~POZG1@2D?!xDv$rL{*=@<Ph>%b"
        r"q;f~XJzPWHCkT)5M~ka6QT|4qWM}+CCRia!<|S}#a|pb!C*vx(moX4OmHrni@A*!?Ll%UPQ##m0aScxsiac$~x8XW=IqX$>B<&;zlzsRenu}WDGMbxAMGw$;+{Ye=CrY2Lf{U0{BzY?+D=Lj!>xKwI"
        r"|3ZXa6~e?F)EfV^l2L1+z-{?y*%6?uxW1l%SBZi+NhbR_srs^fy!6vWf*}_^Xhz}L!V)fA+7y_J>hg+`vX#w23&a6Dz|JP~%Z&ocLF<|bK_Swcsv|6Cw!$ug&xkzoc?@Nu8H6{Z(ZZ*E<Tr(-Ff>dc"
        r"q@XyZn{gcfRyv^`N)u&CpYUmSjKnbUzrIq#(Esn(!YlvteNEl}^ZMa+A7>j<CHI$?VaLN47C719S5&>eqk5(l{SvmgYNJlgNJ3bS8q+(uc11<q9#VXBu5!PlvQ|0S<<scYu!#6S^6ws*7}lglmXn*?"
        r"Mu!!gqLUBF(NPojOc_UuoDOr3JaIU1A}Q?2){@2Wp2uM&j@GDq@cPTBZ9DGt^*y{9)~k1wA{S02g;mb<b5i)#3sGfebcnAN@+wLh-$#Ue{}|T()Zcyb`IG<WIlrv=@AIeq_qqS~pApI$=$x|&ejQfm"
        r"$BPd4hpY^99eA?4?XXu-t41~2U3`1Wf3M&C-|Lsw{h#ms>;6AJukQcX=l{Q7_rJf!*IgGIadNQsH7qvnyKjDl4`KPHw&9agKZlJue}6*K@{duO`;N@Jx#-KV6S+HPpYq{VRP8PH^r!RRgspzj>ThRU"
        r"Tv$VI_bj=ZKaZMpbVl<pb6<yjIFx1J-g`g8uGjOOYwmj-c6l?=*8aF0_O$s$8vZ;gDrU`@@0SPO4?FejQr){(e*gEmcGdkqpF8dU*29VHi;4$tcolXs)52_D9=?mp^{x=)UKbtq<J^+;q+5w$Z~ZNz"
        r"x-^Q4TGwdy{-Y&shjlvKGNDhsuVH&yZqGFN@w>36IA^8-%U*{atG}ql_S5g9_7$M#K5K8nx(3Qsy}*Bjwf*x<+^Eub!v@VOlb<zu6t%By*f}dWA?)d-V(acLxF6QDa7^ZFH$Q|eO1L)bkmqyMA#c&="
        r"RgQlQyV<7P_{2lM!oFqMGAr!r!?5lh7iQa^9vyYFukm_e_2jUH3+gX?eeU0|gxd5Sv0sP1kA664K}bxLFI&vk6#6Ob|7x>LyrEFoFit34hDutlrOk~NO0tylQd*R*BxSj_sFbA0Qf`cBy2{l;i%>{R"
        r"*@l{mTrUcPFdKtm%#1N;l%+)D(&wD7zH{z9-#_r4_dLJndEQs7Z&>iep&QK3-^)3(fDJKog7!H0w&B6V>qd452Vu^B%iqQ-azT#~m8u=v36FX0goX=3EU4c$b?^oszJ`kn&aCc%uqV1<UU79`HGj6U"
        r"h65c9q*Y9V-#VbiHg;a<Rw0ng?@b0RZUyT(PqrC4ccSvrx{tQ0OvqYxyh^U57k(Akw{1#l12d}j)=94}v^brR|H-NwCUa90<r+G`+kf$iMf-U`ka_9dl`6y;%;AMqQO%&eJ6Oje<UKqrUsM08tO2s~"
        r"zbIf71Gl}J_ce5^8OEaRF(gq0O<he^D()PZM_v)wb)o~`sFQ^Io>W4fO4Fu|{sW-6h-_JF)B*2^TdLoi3XnDR^!36VA>^Dkb9)`ZgN{pf@Y#(E*L(*&oL}&<Vhn><#?nFBvW6PR9st`JDI5nM9_UXv"
        r"2j3D2ajRr`A#<n)Qd4zg=YQsad5Ts``<V_H)2g6E(FHiDow?RclL^A;;`IsReQ>1j)j@-4zYr``5)4Q^=<;pPz}yxw1bo;hM|5h1y2zMiq&5L?{B>UYS%~pVm&L|Mq;{YzZdZ{$?E6>V{++KO7&aU`"
        r"Q(nS?-|R}LLt9(%<bh{Ik}Cu5Sdn^Zd;38#<>s(gdJXJT_8YAodxsm{BAst;c>`^f6&0U$e}F0G*6>uhPB01DT$A4@z@ZlN{PcB=ARQSyR1p0ER@n8MODtR9?B}I|<N_{onv2d$)me~i`19XE%<28E"
        r"$20Yv_&{$s#tSwV;n{e%YR^y(=&`7?365egQ?-KV{alEhSh=W2%Ewa;=J(#ZvLRmGso7?FzeNA;nC0a{$YAw}{dV-CiCFd9p+F8eTy?%VOW{4tP$Xaa)+_+kiA7E`6~!2sTw9@G+YYBszl|<;6T?-V"
        r"?RTq9rhWMGjjm(<w0_5q8og{~z~lSAg|8I*VY~4@>-In)sCh|c#|OnYx`P=uORf#bdxhzdhSPjjsTQTVi(o^5QR!{Jeq@u|mw)}jh9ehZ@+YDs@Xx-WeCP0R%a2~!3|WsxPxV9m#b)=UkX|@mZ=V0>"
        r"3mQBSMxI<SCcz&)_|G|k|Le~)N9V^$PDI1C8G}VjAMv2(uU~et_+lUz?cKG|f`;q6Y$A)RoN@QBpqBgx2eNJo&&B(-fOIuY<ym4Qq(wFv$kv4;W2w8=a|a2CZFIOk&<rQ;*scCOycPAb$bk{=*YFc1"
        r"sV0pkfsuleQ8h|6j#m2wolIrH4R>ll!Eq1JQR=qVZDc}ye_u^@nGoXI0}eQOA(S7}ip)qf0-a{{$G3uOA;Bu1vUW}jWF!|7v?Dkm6QtcKRCB?@eCO>!3%Y?2dMfjG#Wra7-uysbz5&nuc`%CG8G~0X"
        r"*Ho^^?1AFv+>NERwOA+Y-PQS`3zRn`Q0z8c!Ic}bfBvwT4QUF8^NL3LA?@!==WY<5VPB(1@R3acxVW5AMBvv$ok{v6?a&pVQJ<eJ=ZImvG=4NJDg@7-Q@vK1#Di*wFL|rxk}%|H-%2Na7SPtRj}1#N"
        r"<3);pL+*7U6jdy7m5rpM?|~^r+BFf}aym^_(+frxX<_*jLM3Qg{4|t9V}NvNy!+&!0OrU()zw%MjoRc&%iZPGpuB)F9<_%JMXo%WlRO_RuMk60=Q;wtUK^Ei7*HjbeU}(R2gl`Fp~liC(1{c2F=k!F"
        r"l8I|-D#uyyF=y}YQJ(}5$vki?TF?W5?{A+lR=$8br!@E2YUF^A!B9-;I}w<bcyfm`nP6g5zi;E6a14+yR92l?2{3FtI!~n?hR?QaPIl*l&GtoG%w<9_B-k!1Uycs7(@qFB?S}O)NUQXFvQUO0uI4Dl"
        r"qIH3{`CbMK)XjWu`|r&J!6|QQU9sr9ANQC3|2t19&HL21g~g6QwQfJs$%wzeD_FO!jamaa-d*c1Wr!h6v_$TJnkV{u)w!xD(_n6{W#{9h3~baNHz|G~g69hMvfr*mBP5k)B|6d}{&rGWOj0$j@tB>g"
        r"HvQk^U(^m%S{jPP$|Pc(^&xO=JleZ$m<5_@Pp1w<_P{rVO`4Okp4f5c^kF~yN{CzKQ?bj44XQL-BQ4^z{$`V@@8nG}nmVX>`+5t+I}ulz#&97mL2$H@Pli*6Kc=gAd!uHMku>RWBWUeVaIs%UhfleY"
        r"d4oJYj2UZ2iE918Y)Gbf+lALKYcyQ;Zb%~pjKsCvX%Rx1k_S=pU_aQ}>T-hvGvQf<Ypmip8ElBJV2(rr!kx=J?NofxQn#>;AgY2!{n(%6cvaB%CU>@8R2OKre<^<S^&IleD)UrEO2JlPwa3EFx1hP|"
        r"-q!T8UQo=x<o)L2Zls>EAnhE!0W>AHZQ=U@aL~x|Q4W^?^}N+Zmr);}$4$Ma-*g7H)-Nw}zFr5EhNpOUeuPE7F|vM-U9dm*W#*do1u*7B3^?SO4MUQMW&RI)|I3jW^PTI}(jQ!>zW=$*JE8WI;}=kq"
        r"cRW3H)DwFmj^<1ZK7*WXzi(j;4#4JlrlLnKV<3Ke{QjkmYMfU~I(NvV3%S$|TboVYIJ3bbO}>?bB|g11KV>kGj7MeO4hXPcZ_US@3q)vKy}H<!(2D%!o>qhjHlCC-9pV-U(AYwEF3~`QjYbd4!mPM>"
        r"@V?TH2-Q|}o^3d?aAr3W$c`G6UqpC=GGAWlAs5w7(qE5W?!c$kg*&^O1ej6g9;cNp!V*b_%RnR-Yg3x-9F;ooWAJQFra*v8>?uuapNKH)RraR~!cN@(tFM{YXC88TSJTLYLJa$o!c(pl;d{%hQs%OD"
        r"R5u&&UTez3X!QqnR_R^nnxY_5tQO%hJ6&$YNGIlPTrxu;hmXZqlbp)z1n7}$@`t5H51uu&xocI`g>-BFM1PL}Wu7iu*|bB5J8CvxHuvhm{{RpAZPE"
    ),
    "d": (
        r"c-lO>Wpq_Z7p+~pR#ojI5!~Hf8rOqcaCg_n8x8L6PDA4kjdTZh_a?X`1ScV$lOtQJzIyNY?&S}IjFT<3=9=@F8389&n(SPhGuF|Ff67uTrGCy0A-59)Ody|YEjdmu#UBgR9CJt^y_54TJb+F&+vZ)Q"
        r"Y;wCS6u!wA?9>v?tefnePBqv*^qMi(u_$RbouVG5i}^D0XW(yjF0Kwc#U64&+{IsG0-^I5C!O@d4zBcvr<sY)C(s*K2j{R2N>=c`NzQi1p6u)aw((UBQNF-<yf<~f!>f!V*X^uqvbc$78Bf?;^btQc"
        r"=aXq-1b+JHP53-VR%$_h_yg)?W;k=Pwduv2Kk!&$^MY)#s0;VJ%hfT84;QhM$u2PgxA7x2i0;B>rL`CYdF&_%!`E*O$#LCW9{N7+c&<ot(seGqS(dLN)p0#FR_&VdU-&?Fp3K*-J6mHfY)dNRnqu^J"
        r"y!O(N6{r;3ZX9!1b{G0S^)PFoUvdn_OCf@*^qI&8ub!r7uT3U8X8SsXuH?vZCHZAoxUxfac;C7=bHN72C5F@@S=lGExV*+~M*SBZ*YRffqE%!!P-|HG<)S;MGJ=+}3OW+)0yKZ{yTdJ1nxVB)Q|v?J"
        r"(vR_uLCSaXK<uOrdj~CHHl{m~9~ZY;kcHwBu5jJX{gPPD#lF>He~T=RQ=e0^?!(s{n=>|sP7*s+9;b)RU=zt>GoK?)IRFWXE!~62FX*a=s+*N@aQMe-cPfgf?X0Yh0$d|A(_cC7h^91EU!`W_=SW0i"
        r"cgG$)8V-uH<gxgM%llu`fl4S;vxkvW;tGBfQ!xC!GD*$qYwy0m4=_h^&d?p`1uK$y)U}QGV0Tj-&Iniqqm2xD9hHWPKCD*34WXsJnQlY~a-|e^E)W)JVq{gb@R_8MUsp5uW>Qx_&YZj@N%fASijslb"
        r"*=5Kku^;=i^JEZ;!ey-_m?swDb{FdAnXgQC_e<ZO<+1&*b97oCS6?!eyfb>J`ITGn{QKk3SUyIbqP23JuokgHzK?95vL2#sn@kr)!TmHdR}8xAjLJ+8&0)`R6iFExZt*dWl#C@Ie(SM1Bya(etmdpf"
        r"nh!^V;p!4)7C4M8R1?+V@7UzfBfOY8Tfgl*Wwm7O{C~Qx+qGGb;Csha>k(b#uL>UVAL%KwLnX5rt%ky&kky4W6fba&SfBFL)hBa$_#OMB<C3o~TJD^a{wr+1J<QSYSCVTQsZC<7f7u&(-;(L=9MAC;"
        r"=x5YtyHH2y^r=l)geaqyGY&dGT18mvw0Z8Hd;-g_<#2wsUeVaJSL};29kR%o%@6?`68ML{LIok!8cBwUXLxneRngwjK66$`DSL)m-nhvRtHr(LLUP$<)KQt8REDQPPjfWIC@+veTUJ`B2yKi!^sDgU"
        r"*74t6wRm}UNc+o?VC|qMGXHX3v(M9if)yOe)&P3mKbfwV?^(mHOFD>axTJoYsOT9kX4%k4?8eqJlzkzts}2ifbx#zz*|_A2u3xYRn3aXOmHcohd626OiYEunPplhnO$KLPr^gf>kL2aaKVk>YmORaM"
        r"!A9(m_pZAJ>P<s}#T>hM3K<)0Nqu@O9jpArCCq&!8#;zxrH^D6?EYkpURf<Aije_EGHuFV!HQsS^3obZdZD#A+S&s%L_b{hM{78uz6|DecNSY|`CpU6S}Tmj1S&WyidJ;b&tYzb%!ZrxD*6n?<CEU6"
        r"Y$eVEv(2(}7rKU(pZ!9%q8r4prnAx9O#+!u)H9+9$zf(?gZW!%n0lLiR({}xA_M*rkvKAVpCqC`@oM{wbkAP6!1su-JE%R)rZse2<X6e1j4)S*h$CBqzpDrM67nX!pBkrp!|km3Bp=#@j|3ag+{z)`"
        r"$*fN-F%@Sf7jP~Sg~=525$(s%L-*i(mQ6f?Wkw|J$ydW}-!^g*t-(+2)v!#o#T5*NR7Sn=6RS5wimEvDd3=`Tyt(7)_tV+C;REV~%=sbR#0WMk(2n^tYPq(;On7G4G@s&tB54Div+cZeNhWqb7g6M%"
        r"ae_7HRmhw`M|xD>Kx--Y@HX2EC&UbV^k+ZZ+Y#$?hrHyUXp^*2p##x-I@PZ_5AomWi}-cUK4d$bwnowps3L@Eh1g{!5l=8;NoRB#H~kUmzJ-d>9%d7@A+Jngf)CU%QI=psWwrTdsFm`APQ~AGDdC0P"
        r"VjkXab|u}=9K6%o42wi3T<%Azbi!EQkdXSqpj8tthZj)#vs53r@`w}kVnTcOKr$SfTU%%X`hstJhpN-D8`c=L=>>EJ&q<gNQUIA`gL#zo<czp|3mk*QZ)Bq3V4e7DaHh9Z$0|2)B>xZo7Q^roZ7w-1"
        r"?@sMa@TX{r!&6Huzi5VkpYs}TPA8{raTh|vDGl^<9N}(yD!r1U22R7X%?DD42XJy=JsqV);l0K}QU@)@^HY90f0uVlHG;G~kA_OYBh2LAptNzAw&sW6gD)37DnB>PUJL6*D_qU6p$h7X|FrtSd{G$}"
        r"j7xO3p>w=lU2E|yh%gV+u_z04Pv{)_C%34s4RjQ@2h*v+;w%nj;9hnSGG6S%don*kZtDgOMI1NP#<1*)jbn@}Bu1ut?@y<~cJObk4K8R8p{qoDD31qd4rt0tkip`(e3PXltK7ON);(w|HJ<b5E7uXY"
        r"2nk9%l!^<Rmq;4EpY~eKsU+cg+=4&E8az+?n+!mQ@oVcQ3>M?@o6G}r2s(qqlwRTw+=NfW2b8GTwc%rwPwGS8P4}Pt7Oj%j*-7CoTsLa7iD*40DIZ+>ML+sNpQX;?yP>TwmDN-h;tTe1*emMdDv8|H"
        r"m=9$y(;I|*5hrPyzmqeH*Ct>VhL^z(szX_T$C@38Pjtb})2BJE+w)0u!0ANd9#A7M8_x#<Hham>cu5V^2#48KW%A^~y%T-PO*J`C)4iVOXN!`0gf2zH*)o4F*C#%Ky!tiYIU4$t1alMXj;7!VnauG`"
        r"*^GOdH%WEW4d3vFp#VK<7;0Xg4l^^iI!lWnbTUe^#k?D|NGqvsQ7*v?yD`}(%HV?95IO@j#6#^$uu+8Jap`}eOKeOa;H=6&l8@<q-G}5Reht)hT;P7Fo1Umz%5a!$7N%UZ!CiyJ*i+OK$CyzNFRI}7"
        r"$q$@OL}{w&8Eii90=)un)!bqz95kBJS-c9Y%Zy-W(Q3Te9tSH$Ry^CVAU7(2RU5+`VJb_nmuIU(I*@d6SKaRa>{`U4;`2Cyq>+6=)s@9CE478IH8}|jjCpLbQW*v%uTca$Zf$Y2;&%wo7~|4KDtT>i"
        r"R-gAF(WyhAFYHF^$ro`C&kQc2Q<OOT+|EtTixrr7d%-|hWUi%WkPi<FjAQ}D#7-jzorZ4W$-ax?9{H)%=2gim-V}=93xQHfG|t9TV3(MMR~r3EUo;=Dwsyi2(G|CU<IbwkC|HKuDtV!wwwkF#OB>~Q"
        r"Ctb(jD!C};<8r~zBn|Duwe3f6Kn%fc1OJk%XbaA&Y!uz`Tl)~csXU7<NESMW1s8>87pK(A@p||U#o?IYQ$sHCl{DhlSz3zrw*#s`ad0htp|d7T2A2tJ8`_L{VnyXWYic!g#@T<+hZ*l($Am!|8kN*}"
        r"d?)Np{f2wXna9%Aa;HS#F#{zMQ$7O@i5eKE^i=w)M*<IAO?Vx~(u;+B5*w)BU&ncoS0no}Z{bE{nHkAc`TS{tl2Y4|c!Jr0=pq7VX6zM7w5`#=am(&a3J0D!Lc|d$VCZx*?*t$GWt2BC#NJCbN`*`?"
        r"?vpC02F_s@lWr1<fBoo(3p?%wF1r7bKAttPK-g<kn;rHScI6do$!G6Jm`A`G%od=fc%8R{<BM_%Up3c~erP1l^wvT-*eBy}bqU`9Su!U(SBNX{&WNK6`EYQhbyx2x5wJme+Yx!^cfnjTQQP2kb|cs-"
        r"a^vwChtXr!NGiPpKSkE0uXIO=^&~w|!f}Z^<iAbTjmyApGnG)(9+wXa`Wf}dkIXxeCeLeIpo#cN>KOm9xpJ#I1P-hD#3+a}veB8m8rYewrOw;oS9X>Eqw`4PA>>De<c0&xl{(M;^)0UISO^dKQ?^$B"
        r"r9LBnC$}LRh|e<EG879evw@>4HYFRiXVuU=$eX+qRc5zLNso3%+BWmDbCCFhcGfSdadv>bNGpeRc*6(MX<{6-3f5z<&;n>^rIOBK6^4u<*oJ@2P?jdv!kWN)R#e#r8Txj5LoCO?WvmvPXm$MF#&nQO"
        r"gAB#*v(bL&Y6}t}nm|2$AuT3bL5$gqEE4fb^E3qcNJab`+5}UL1#|&^>F=rRflanX`Undr1s>2j(v{m=MdiE`l&RiKx*h!vU6n>+3~s}#;XcZVwZ6jp;cR%7U#)YO=9%uv7Go2Gi(HMdLg<$+*~*Be"
        r"&P;#N(4E!;R>>+sD%*+ll*j??-aN>e2i0<0Nwc%2TOrPf%rCA`z+_Tzrg{l=hT4hFu+#QnwT3_5m10HFW5Jc`GDKm$`Iw9q7xBp_gUPqBGO1N^hVzh+25DE6FClv3jqK0t2hOf3oz#}Bu+iLgPiaAx"
        r"BwP-8NXC(S!7+|C$_#j(^q-jItfoB=>1)kZKm6(zK9QeP%LgjCbK5uRH*YM?AQky#HbdlvPu{AIZb~>DwVsnLvd5JCR!bS`?wXpJCBGf*3=8fNkDZTF4u*HM4fSW>6%?cGv>uLCXgU<kxa}N?TR=T+"
        r"8C!!K@HnG4&+h0D80;Ql9bzBS?u6{Mr?7zkjkBCxjV5V1m0l#;{7A=&e{iATKGqohi$9r_$Y|MKKD_vp<#*A|`AInseF7n_Gxj=KL2}`muPDnq)YUOG<8??qUPT?7(cHNiHzOsrO7g58<F;w5UCG?V"
        r"HV4l;w%Aw6Z2u9q19g`^`H5^5o$<kU>&X!p_$GyWM3f`@=a1Q1;DOGJ^r2x$98(u1MX;fCnt9GKNtsIqCEaypCws|M&8OB=zT$VO$w+4|bG7raok>ThPIK=OP1)~Sz;V^yPcEll#eK*=uF<VxES$}("
        r"s`gTPz+CGixgztkX5uv^!m%WCTF3xCLY<sAFl;E=p|<tjaM$HMSsPz#h$LtAvg#Q00Csu%I9zxwywJL^(P$Zt&738&vSRuc$9a1u<=!LChkPnc4-&@%yAqikD5%82Bx^M7Bb+cjn4k5L{vU0&mijG)"
        r"NzB;rZK8*xymv{+2s=vsYBwa7_BV?YNzgc{g1a%F$NYf~PSp-!niUO&%^|d)SOEuO_uxoZAK$C6O8l?``ER1;&NCUYp_o^7R7g8VD0Ns*)PGS!vLJPt^BbN+n(HmqNr;i$$-4Mmwe`HN-|RtbbgJe4"
        r"z|XM#!THYec6QdlTL!lz?RYdDD54~hq_H&g8Qz)GX*01DS|pA^eI3--B4mv{Uyae*i+|NP@1O3ec11PW-$j1sGGh}<7VjaqZ-?4i@j`jM2D>Xx!h!TBd=;CZRg>CEr?b5gu1Y)$s}#KGC}p3aDS=1Q"
        r"l_IU4w6d53eS(PPM;joQ8BX(yo{*AI)YX)iW2s^f6!KqDqotR4L~Fobb3jW+|De|`_$RhC&{657KJb-wNAm?NZ|Y*Hj5Ssj^&Cos$7zoo4{-_dO+UvX(Rmn|dJGk0o6Ug^VYi@qdce6>ETOIRFKVVu"
        r">GX`sI0#$$2s%%U2bX^$Q<SYx)5<}IiWcxDB@>-vhXQ`*0M6Kev@z}kQJGEmk90QUx9JsMGwg>fW-exlbrAG9)t1U(xU65LZ^cMh?42nlQlTGH6YVsz#JAP)k-O*>t(p48zC=O;acB!fTL$SU8bVTV"
        r"3$2bi!4&fxsV53RgO@v$weEc)&Bm^yR#DnZTj`+60<!R@E9@RWr#=XLbzQWQ7_+KMc1xk{#9gqGH;E3;pLRuipQDBEhlAlE1ZhRpd?+i)m-O2G)BeR!Ak%ryn!+jsSFmR21w1sSN`<Y1V==98BlkY#"
        r"s~zcl;)_ICT+{e@8#ym#>?hgj7^9%$CF)5=rbatc@di>@+oo<t#YoN6=5kNRXd7H_t@A8sbmAsk9<ZFRtl!yJ-vy-_X=6X4oy2Jf^*>-I&}(RIPNlWQVwn45J{sYiExOt>951vs;<QZrI(8Aq$G{al"
        r"l}yodt7WBn6TCGY2b993j`k1ZA_gjFjORq{9!!yU7|xDZZ|%jbUSOQ_xmAJ{({7?4vY$_*Rm4iD7A(N>pj~jss4P`A3=V$!5|YM$SKlB5p7}>O;_S}!4>25uds|2sNy|JTH8+(_%6zQeSAIe<y(!Cz"
        r"{(=W-wVmI1FFHiKs6LVzRyOdR_C}MTznM&$iP~`H+g{w)am`;TB$kJ(1%ggxmU<?0tot-S%dVv7CNs!HGrM{cy@TuND;#UEi$v&q*%WjP64I-nM0&=k=18-v&^+Fa&Sqj5jn%HH-(&`#&%B^Kfa`WG"
        r"Iz@DYoPm7oGMWOf<X!uU%Frb#Ov$QF_HS|Z=lxkngNtQsw2w&E%Eu=7$6*a-8TDBasjhXtTIxjQ1hmqBP+h8fU1onViSE=dNd*R_BKJ5R@+@?Y)?IyT-y#16qR|pqWu=jBq6Rp$MYJ+%0bR|Lq>;?a"
        r"?n%SMMD;#jB~=v8Kf)&6!ETDJP(LNVt36Mpn}Q1*9(xsyuopp3QzOMhE2!~fqH^8wT>(B#{T5WwXVoLV*#*=BnQdVpd1^*650Wh7bvV+LAUxC~SQfMs>ZC0b%h>}RI|s--j53dNovPX*M{j!`4fRh`"
        r"-ohTcG3_9mK>a`wwiGRbyJmpYkz2GQsRUXhm2=E~&5jwBg<xCx7JD_z8~mwcK&-*obFl$B`jZ)vdwNp;m!1}5z~z0w-R!Zp(9y$QM2pxB`EGhHn8(rCZc7t`yU<pcZ&{?8Xb#!5^^~9<(B8aEiii?0"
        r"IJu~^E&r3g5Z&RHzqp!aACza61*-h|rnuCP!J4isoHDAfK|Pu9Z*%_1uh6{Sst`_^S+!Y9v>3uOC#&C-Q_#+MOY@<=5S~#IMbawfIyEbgCb_H#f#@W?l*;%H($2R~*$ltz1j!%e;J?6S$wI9lueG0a"
        r"7Yt6P?nT8|?_gf%5Wb53VP2ITvP)pMqaE)=Ngz%+CMUU_eifY{EHFX7|8OX8w52zto=#*A6WM50ql}9A9x~Q%sxkZm$)`VIhCPww3!X-Oq)#1_J{1P5wVG72C+s)Jk_I9bJ1%Aq&qk;440k6l!z)A9"
        r"3B(_{W~KCJTg@&mTPZ`=B#sM-C4=buU?FD@<zGU6OmYrnTdemgn2&ftM~br9s;$mQGsp~agRKx1NLC+nELPeP&CJWX$#g05g}cU}F7|P!q8}GGovZEQc8Ie?K&2aWmt!d!N2YmeI_u#`vNAY8t%pjH"
        r"eMukGRd|;r*g^Zb?N+~uzpO26r@sYxXr<8x;wfAUZf4EV8#rUkk^Z+4;$Q3uFN8IFoU4Pka>zt}-~Qz+oW7e*p$&`=j_S%zvNh?m>p1)%8-fvz6f}fXPMIj`IgY~LRzWpRAHb)pap;)!gkfKPJdEtM"
        r"Ls?((0?uUCR#Oln{mgT;kvI(fzCUr*6wU20=hfgX$0WO)eaev@$P4?3SDU7GM&-$ojEjy;r49Kvm_;oqzjJuTK;B%9Q2w!Yv3k~B`yTsSoVNP0p4xMyLz=l+rsxhh7HG{%qJQ9o(VpfLQ{k@{ajr4`"
        r")!|FUA;)TeB+lU+?!6J3L%de!B+sFDt^XVcl^JA?R)HKPE%Ya9E+seVmgrVHTT7g&_E+jPV?=gVQ{U<MV2`DHQb&@vLX+Ea79#z*)Vaz_SYnN&vt&aE{gun1`5<HlFR0!z`lHHfr%boIH9x|}`9_i_"
        r"hL4Rw-(kMbr~Xn>;k`DPl|hH#V46<L8hsouqz{+kal9{WFTL-c%=&)5SI}K<-Y}V<C$-PC7n%TF%mmUxdeZ36#hq?{`%qQvR9pI&Dy1C9y|Y8!@Oo<9v^a8=j5N2Yrp%4asqLI4pc(ONh14rDb%vym"
        r"Lsi*lV}&E$9zb6jqr_hNQp@6qwTsc0-Vpo?a_~WPzW5!8e>lsOG~zXL(&3^R;G|~C81)}t8TU~BH(RBbMRDv{<|bE5K7x($pTgNmDI=0KKqugM<|_4=av!`}QI<>kXmaKtv5L;tKT2;6p)ah*yd3SX"
        r"%}}4&?@2-+7Oj)6Vv`=C0qhO_MeE7zZ*5*DO=R|;eEGn&o{Z=JI!XkolG|Am72(P1inLO+yzN!vQ6pmLSz#1GMox7aN`R3GOVuv4i`|RWwem~nT&G0XpXufFUSy(pPiKfTGC{tug34nUVs)bJB@dVV"
        r")xuFpIc;}V=a_@U5cMQqXMbWp{f%W_MKWF7lNs4tZK_1WT3w^J#VVMZGKY=9E$shj72bxwqYO2%XV5kNx6s~hM(ar(#Az>RQJGTx%x}{B>%rTk+PEOUqFxOwbMzFZ-CxZWm`A>wUN%C~Uvu4qvyp%G"
        r"rK|=z1%cEf;%}B8dfTsQaq~LQ!>*#P_GTL8+o$}17`p@QCTFw7-;5oU=l0!Xw4rq4!pYHUZgkX+XYGy7Y?XBSy{vmMQ^|z;MmT#bHi6HF)NIOe*sb57=fni)?!Ci9SX-rw^!a$J0Y5-ri4OAW<+YtM"
        r"E$3M}sVbVnhu}u4N|)~{UB0j=4tZl%I>u^MLu!Z=woY52)Kic7V_jc)XSO2s203JRSAU{Z7;pG-4zku*$!1G(n4eUSowLR{^6_T$sC7q-rr-7Bs>;8Ra_KH|MsneHd1luFqgXj*DV(!>WQ?c+6;e*H"
        r"gTcqnsXU&xw=zUPI=9Q&nXjbLJ};z7X{)lokF*;r%OR(+oW2whAks$DkH%`1+waIEo+|H<M<<eO*OSk_O|aAcC7X0r=%<gPwNV{7Yp#_E1+Xo?t9mE6(-q6BGPm{;ZDtqzrt>`iNt1nLNq=h$8;3T+"
        r"dA$O@3m(HI75+Qa$XHE>m<QEtJcevChsexWq1RU({2<B9JfZA{;yjZ~5|yA<;2k|D^<3LJCGQ;qEz?e*3aoapoO1-<B<K53T&A@GQI3wh53L(Wkn?F`?xyjgGhFe{VOf<?P{im;AIS4SzM&$FRx^sp"
        r"WZFrp+aLLPQdEB=b7?&3A#<q*Jhu*z4#Ew6v>LP^DhS8T-(@bP;Jxo_K)PBe;C2@i&sl6n7rM-x?kJ*6APe-Cu$`RNcBp@&eB|M;WOWG1u<o<Y))t=0u##eRWGUVrWF}9fqs3)t6!^@3qL=W%97UUo"
        r"neZrOBKkyI8b4Iau0z$}Lej;^D^mxP@zyaVl&sX&Fk5cWsFV=3C{DJzu@u{H50vDQXqj|fAPwGIQ{~1ig_)Ylila3^%<Qy?<h<O8b(J&hhJUj&l9ymBf)~jeW0`sY<sk31)wqqkaxQh8WZas8rP#9C"
        r"vsUI8(huoYh}295RIw+@7BCww`1`PBXb+4t%g~y#Pi>3O?;I@#(MtMA**6XHCO8(?AlLPyEC-5)j^<<~0S;)LW#2jqBfTLso1$B8cEQR?4v3)joTh7g(P=1PRisr#e^?oOM4jjlu#FT_P!d<*W2|Fm"
        r";Ce_Q(L(K}4N*3z^?g&^|M64oLi#^so;6fWM`<w6_>8lX$NC|*5*>iuDaF`-=3ocmO=y}mM+~L?^pjGt@kC@K!57|*t`P%aw4E;9q?PrJ3>T&0L}D4WL*P%>RNjm2F|(pkEZX<X*<SYh#ePOwn@w32"
        r"v>6mTQrQKo^@oyn2f*$0`E;CdK~h-;>B>KHgFMhGt3T}HWQu=1bd_HnAgVzFeKM_s>cUEMyJUI_9pbO4bpjn^uiVC72A?96jrARI9pe!!JWz$qHMg@RXfHh0>*4=kmtK=~L(`y#cMZK^oKq1`Ac<y8"
        r"k(U<NJE?v<iYyJRhh26u883<LaNru<Dv2%4JVts72V6}#$Sl9lIgA5aYb1yYEYv^6*^b|%Qv>DjEjVp_qhV+yB$=(1Iq;Xhg(k^Hy584Wl%=oq&ho@AkV^Iw{(`*Jbe3eVASdNc^oH%$Y0_1MLr2X+"
        r"3!@^iz?>>`B?B+~-V_pPxZd4yTR!1R?`HDc;%qwl1ntZQm_uFZq9xHb=$Q0?WhH;uZ)k?~gBw&wzuS{&iA)nN@_}@u>=A42E0SHSTIuq{YQmljtZXH}%*yNr&q+=OF!{^O#=c3?9${xyc0hu@i$+Q9"
        r"oK7vs3gO|B;v;w$zMN)=!FDy;H*f%&*@~pH=5iK`Xcp8K=9@=JNs${iq%BZF=`^jiT3PHT(}M-cGqWu#A)j%vaYnfX4kMkK($^ybgYYza3QaXTkP&F2U7yYk?t=xkPTGmOu-qDjdO@6dfz%dxp@h$c"
        r"YLj=yGrEt*!%_V@VDkdKFKMHT6^~|vS07K0%5yH1xquW_#>=Kr+CBjH#27oAp3xSeF|r}uAk{@t=%Tf!hWHJpn@dP>>8TCBPEw<^ldd#gos~9X(O5PnaLD;DzeG1?G$u{#*=!E_6AqY_@Hx0>#L0Hm"
        r"6XH`&(K^;mwK)GyTH5mj$ebvsX6GBo8t-{9xk?vF?uoLWqSlfZc1gu5up!06a%ttA)A$;?$9gXQqT2&=96fn`dcuDR!mWeUE4s*zltt+a1C6@$j?6GUy#)0c71eOQi!9^G{4nXEpJ9aeCujX5V2yo}"
        r"^p=Ww&r6}4@Y3un_3{nRP1?o^X`7wr_$fM9AA&48J>Yh3=i}*!z)NUoeV~=31IHPMmASCcSS*>K8jSFkr`61|Y9YRfw6YqAo8*}OnC0X{$@9Q4xNjdJBL#sdYbGiR6|B)xr{8hs^cVD0aGzr|Z$&qm"
        r"r({;%4AgY=;5q1aZ8l6YJJYwK0<5!sp++#m2&0!}rkI&8NiX9C%gRTS(J~hnl79L;=HiXXuizH>9Pg|@WM4_a4>X;GA&wuI^@&G3$IYMSVZRwM&PhrRTHWs<zf&zx$yrc&Mqc^iNV0v5brqFJJENE~"
        r"g#2bUVbz2IPcqzejh5HZ6D=ZzjeK}NDHz<NmOvdz^I#|Pz;v_x;wOB!N+BD%8s{mIsqtr=CoGG|=jiWytVB7Ad)tP-<;T=+R#Wm@Z~-hMue3Gl2jnKp(~CKy?F)2(F;8H&N89YUEq%O!xf4{gl=1*{"
        r"a{wJB6}~s=u{zmz)ZLz&Y@S{Ul~-G4D(=esII9<IPD&UzWs`mbwam*(I^5U#vFzv=DBf7wQ*Y_GYPYAats8s{&91#wqwJhCHE<nPSaoS<*`Zt6&7^~sF*8X$;epl3QFsxlptn|gpfGa8h(?L<uepf+"
        r"CbxNkuL~J%>|^i554dRlrf|ruH)a3Gw`~&m1wE`$w6ItSeQXEXE%TuWb&Fx}EIGGQT{V0OuCtPuFKX*>sN~iqY=F#x@xjR=k~Ws@Bhj|VAR`_vhbopJeI-41Nse}Q;6a*cJQ0Q1U;b9kn*1znY%PG|"
        r"Rz+nye9-sON1`vx$@ojAS|TZL|Hmo4q19GD*k{RIvnH&wOUs>^Z5}4IL=L$1(@AF-y1E~ACF`{#cok`;MXDoFVNxMb^M5WX{pTE{nCs97sBcEnl9G8>dZ&=plBF0@Wx`BW3X`7NJ{BipU|ui@G;<a$"
        r"Bu}NMjpe&sGpft?9RpF`>-;u*5PX2js`bQHKAtVJF2ilTIZl)m+KaVEYvD`=b)?vN>07h9h@h6XN&RMjB6rLd(9=4AhQSZ>x!jAQ&^F~6D~dYulI)c6R<vbXcuoGD=F~pQy8$C;E;y|w$|l&XpQ4{d"
        r"Z}5Bj&<pw|^|SqzG_Y@QlkC^3$@X!E#000o4(knRFUm+?C?Yv<jJZ|LTZL}vv5K1<)Q2-6PD2B83fd|iDhn+mI>7`VBj=6c?4~#b)hr*n0;}|Abg!5TseuzPz{*XFiC(b7_DeReY`!5`WEMQjn1H&n"
        r"&0;CPOa~i}l_Su{xKBf*PxRF42ug?R<yF((L*|>SQ47c=9j&9x+<?C;UriU7hs9~?;~w6HPPaNppY@?3P}^ui&&&O9;;p0x?So{D{ghuNS@jnz-JVK9tWfDH*(Leym*iJlq~d}v4d)3Z3*8p%Pg>Gg"
        r"lvCM5Zu^e238EBfZFNvulJ};IdBj_|8|W>2{7+L?#uJ;%Ymj^XL|Rt-2fcYYxlN~y88k#}hF1ywXgm(0)g(078eWnQ;w<V$h6DzZ$u?#!#B(TV-a#DNnkQ)mc~&31Tge1e7L_E2jB`p8@|Gjn)JtfF"
        r"Y%c3*L9q**wi`vkaU+7dL?m4K4tTz!G)mzERafvJOe9D2uIg*KdG6pv@rmwJV(g~0o8D20lC8TAoglh{?j6bRum)yn^qQ^a^?6U`@$F(w(M`B(9g<DYqvv7_ErlG~E4vD<$6xY#lG`5I-$}B+6zwaz"
        r"!XDln^@R!Med&wEVM|g?{Eb&tBLcCGCgK8r%Wn9Vl6_`5^#=L~d$lV#7wM~CVoPOPb7crx77`@=mNh$xY4j2LXbUpd{}d3fNvF!}xoAeCNI+H!=_e|~U|&#l;{#ZBV-Xw2>+yoDr<MjYjY=$^q~Fcv"
        r"SmiKu)njNtjDlX7qiBTk-cBW&b&I>{d-2@9Mnbe%u)&Izq+bCB+GSBg7-8-q^<@q`NJzkwNsL}Z?T`FW$Pnl~)Ut-s`eGIg@~&Y&#TzJLS5`j5Bt2Am)lR79??uatIdFuB%a-mjb&^%Ig-70VxFbq}"
        r"L3&|agly8cu)^pnZ1?-%m_1Z-{|rcwiro!2&AhatWc8wcDyLhL-4h4FXA1e*h5BoHSnfuv;32siS!hvt#$)V&7$IHxx!jHF(D+vurKma)-RF&&Q@e>JCmF-pP}yjWz!5Qw{-IcQ9QmMUm9%%n`ay<?"
        r"ve4E)jDMnot+yhTW))5NVwz&;Vmd_H<&}9*)|euDQZslT%#`hKGXEsoUrv;0Zy@ahpGY@(T2FW-nT8k4rE=RjUY^zf-<I8?msUYNF81&bbdr7;_mIA8=nP+gPDTnXhX%siz*nsD_vD<}PK495$d-E-"
        r"^lt?>|4Bwm52-4Bs*Uu71Jb8dC==+1dP){)Y!0WXyb13?`)K>1y}63U$dm1A*=P_{H=5F`l7UBLhS8RaZvRC*_A`Eg#EW!$BB`f!hNsp}(nelwr`+be@V7ZsZu2iZ;OC!e8}t`BX&xXYl_-28P?W5+"
        r"*3lB;ILt9G;f4GV<V54}L$4EWB>D9{?69apn7J0;#3ijfWGz~Xj|Rt~$MA<)hhi~Lx@%Kq8SZOOgkPdNK9V#{(r^iyPv44tki{6vhN0Eq)W(Po)JEy{8|i@WC4+aeo=PnjfH9e?CE*um*Lf&uZstVu"
        r"p_<)ZSqV?|o%D-n58bq6`wJN;_brKN;;Vem?SU9c`(@!WuYfAUF3E}wg^fegmnb=Df3345+oNQX5rPMyl~Bn*k`2G=HmxC@?@@3dw&YyHtjc68^4f<;dt;aVR`#JH(gzly24G1S?<53{_c2t7d^T=N"
        r"rj3Jp+TXAX`9%*XVHH)z%B&ni-$-xH(26MOvi&r+m%@MImpzB9&^o|D>A~#;gT3<H^T0-PxZJB>cu{g=HXq%Fv&M1BtYKCNttMxgVfL2kI#*Kk5q}}M2fg7uSLAd{qMV|<)M^&lTILv$lI$l!He(WQ"
        r"AUeQ8s}~vv>rh###()-uYC=nEEa@YHc(){>R!RxUw}0A+q7@h-yJY^?Ddp8r)R(N$bK)~_!}#A%mAb+6;5gx;8e;rU^2zw$ZzRu<dg(1`_?o{z%_CMoDGMvTVWd%wUJ=FQ9>?+1gdp7>PA*u5P%em;"
        r"R9j#Cz>U2}l<wqDy%n1;*>0>6ivM^0ps`t*39F2mvQJcn<-ra(8{bJfS^=1V9DJ;#lOcGpOscEaL`kk?tx+;df8q*(_L8%9o1s+WL!hp88$Ffh@Rt>XJTTsH(to5w-PTGdlust(>^|^82)i}eqg96&"
        r"l20RKTHTSf#PL0|0jVqLbaJ$CYdlhIYri0+wE~WG)P^MalW8So0z_ItIBy=Hoy2yCO6}lyVlSeD?e|Jq@|*UE<&iDU7o0+#2?KwytD;>HZ&Z>LGX!>g9~t7~CDq61HFOSSljKo|PL%y7BC`tmhn4iT"
        r"b#>wO*}vui<tkLxoh%EQ1%K<Gcz(K88?46J56O6|8EP*b_X24lC!dx+obBfx(v+Wu<N7^%L(V#{mMORC5MCzVagceFloBN&Z^k{@Nruw@L~W=Oc+a@~zZRN_(|)EoKJb(Dy<L!$*3Yx<=rVK<-Xe2R"
        r"GA?T`fitE;8%Yw~njXt)@@?dZ-BGy?<>gMqiTN;E%YbX*Z%m|n_kcR)9a379fO!8|?qsbcJM9dVQyo$x{iWMg@qHJ`G>Z4+D`-8dx-wce(a~~CtI5A(`8g7<KVz0Xp1iS&Nqy{>j?-Mk<MA1H=tUj_"
        r"z4%lJHwM#_|9ckg2)q(A@L9VOtT5-1a&m)b82x2FT@`NF5tuD|NCVPTMB}foHTQi{TRo)3!FhRyw`w9PMW*>V-K+F~^G0KtL=jdb?Je^uM|!+kfLEq9?dytwOWJhiLgxUqP9#Hoz^Cl$XdcusEqS+Q"
        r";7+iVbQa^w>3Yk1v)txA`~u}71+@g+l|0resaw%^xb3e7z2KHnh+aeCu*vYiKuH(d%$sNr+%rqlR-!X}&DbhB(~5dORgn&*@KvZVx&|%GManyPqt#-%*b4iDb(H`<YlV;-;xc|^jaKT4cF@kwBa@+$"
        r"`BI*E1?c(Rr=+X3kSe~j=D{gYi|FV+x(L&PPsL)oSpn`Rk$O{Qx$JrdiIf!3*jE*eU?=$i?xjb}^~z4zr9Y%ZGRQtXou`p-lp)=6u+;+9fMe!5nFRu?X`EkV@qwO>KH?Q0&N}KBa1=TLPJJ8x3Rm?("
        r"vQf{6LBUW6=P6{gIZBkG_Yje@?WpI2Iiez@nU7FMnN(5IHC>R+??%(OMkg7i*gD={GHNC3B+82h!z;6oG6PQQ>m`MFK-F6)NOt66_9uRed=Z)*Nfw(Ul-@F*7TD!bKDqOwNlWRIZN61-Rz`E_ApI&X"
        r"NHo+B9fnkYZ8}2n;YS8i*2|uSXjj>2^7`tt7d#IURtaS*nEG~lP4t9v+83Z`1MY4YlsvrC+)XOT9{wt=2R#scq>d6_$q>7PoZlB6<7lXkilHeG^v7TWuP_&oqv#@@W~AUgqApalHp#QhWnGmj&I5OR"
        r"B~Weh(0EJF@SjlLjz-VLKxk?O(Nu64!|A`GAsmu(K7k9{2jQKVibq<*<ec-scAKDbG6!Zz-5J<S=&D>|)6h4bKr6`J^cn;jjDCk<!7HKw9i<fJe~}D5MCk?3tuthtaKNI#Pq9<x^I%>_Hk@KgA2=+Y"
        r"$~H4v*ZDq@7lrcfWQJ7*WrujPr*xFhc$GJfKc$zockF_=!k5u3R(Cm(hK65R3yo1ZR1dIGmTxBs=1}p3{DTVfk>oG^Bc3d$(aYM8N=x3FL<Y#+-4hrt=i7wNG0Rd#4B??P&HR8q$@HBq-@E}#F+%7q"
        r";e;DnQzaiCOa|J&_)L;4vh!MGr8!vXDiZKHsdF92nl(u?@fc6}GST_Fh^BLm^SCtWkH$-lKMNq5hSKp@^PwcC!j>hqS_dj*d|*TPQZm-=BRRdj_$($vAI%G2#Q_{`=R@satoaWqFHbls^)l@etm}Bm"
        r"n^JE7j?Th6Jum(a_eDLl3JU5RKQzaXzUVqmw7ZH1Fv*%CC;QmEElE8;yzxefze!nRB5TFF5U;%i`6SIIn-ygftRP;=O!fssm76%!z6AgK%~aEBDCb%XHp!k^9fq1~<y;9sl2?5#Vn}U065oaCXn^F6"
        r"A=-SwsE%^*jpV-Z8a093$_S}}qrT@fhQEPOtC2DoripKo0RPid_z@xm<Ne7=t0D@87iKroTEya6-v7umEtRztBgjOnpQM8s#xG@s%!jI|K8!F5^Ub7@rI7I`Cm&8OTjQlupR^WA=BsE8m0a)%Z}$hF"
        r"f;pXD<Hw+%wGRbkBKNRzD$Svrcqg(#b-j?1osTBN?7{F_gz(1XrRh<6$ZWrA=RyJeK+dj(c!cl8-&Ui=HFC|!iXXyKluzpRTi`E}gwEp&=Kp?Dnq6rlvVq(8n8xv!P{%gWc-SERkwmgsI}Uy^885cO"
        r"Q7M_be~?PThpTzd5zwEq=AsMPD`z?iz8dS~j&qSIJ(}uwaRn<E8G=^e&2|@&6E0apP*qrq8VNtPeLkpWPNFyXQ3&OC<o>O;UZc)1K^zf<0c*LGwYZ}_6`qQ|c#qXssV_6;maU60IB9m4uJ8p9PKjZ;"
        r"P&u+!r+6i7kY4Z`RMHlTN5qFp^8qBu_}~9r%Bl<z-*7~rI4vjBzqn<g+HgSJ5ExGBK|X~zQC?n|oRygu#FbD>aUZYrl_c>xX6wXL7$?78O`iU8nN}gl7FnR6QI!uNkyf-Mp)$M%xnhlx<P&H8fv}{y"
        r"p5h@62Ij*X^EGixt)^KoWFp?Q-k?ITK%5sTxSUan*C#9OdhkUQ;yK7Ovyt4h=Qvh&;4e7S%r5ur9B%yTzI&D^r)IHFkOL?V6(Q07XgW-31LLjNuu|zHrb3If43*pU=o0&?%*z78jm|?>trhts-bzj`"
        r"C%L5<DkYjgSYj&UKH@qkld>*<jIxu~T2ZNl_2?@&^bU}0V7eWtP?Gl&li-edOcL&6)L7E{tMq|1w?0n&Ve8~QFN&^1BeNehxG9<IyXM2^Ek@3WOL!5lDI%bYodxxmDk&kE?`hgCdQN(OfBp?ml5Urn"
        r"xq$8AEy-JRiLwED36PVH)*k~#3-Kze0V)p_P-_vuMf|mbg&lQ7VcNtxEUB%NJ{7+JQ%sURztu>@d(BZ~KRS-LS&{OpMXe~*6z-xSG8@18Mv&P?ZnlVLBZ{3{s`-=IRhbC2gipHBMB^`9(cS=W#3&qM"
        r"_mrPsZI?h<0ihP+D=wdwlRe=IX~vhqYH>lnOK0r?=wh+dZEdK6{^t;9{5iELY9|pz-rB36uCboxL0KhXrE1^tU9$&Sh7RKmc6Z4FgRR-9Ekwx^bioH-F%oZ_r6>6dD8?U)F3`v7L`I2|lDaHyH?C~2"
        r"gJ)tiPPc1IWgoUJseK~5K{|G8i{OFW#<F%d++4iGSAwPWC2X(AOO{#fVYAVUmXaG>7NV`979pF_Bz(}CAT+$%S}o}<3iT21F%Is7zf4Av=mWp3_tGu5SifZJnkB9Y3zss+;fZ#8_#ql#mvq)xd{<5|"
        r"1-npFaTA}3yXUMYLfCDk5o$?31l%-E=0K9Q9zv8BqA@g0&!^VqXUQSEDy=ETKu3*B_c@7OJU8ktJ7^i%%5G$4239(b@R@W8-mjNoe~TYb!MbQpCmqlOJkxFtW2BlFp?ab?+{=g|-}F<gD4$EN@s(1C"
        r"-$+i$<)-!+Th=`|AvWTvQfK91xm_QUMM)6~DAP-ZqY)tNLwJ~U<`%vrdYAu#Le?oVQY1*;Nz^w(Kn%k-tP0YTi=bBGBMuE7)k4*ZVlGLyhQn}U0evfKqsGwKZe$4<ie}<Q7RRToxhTJM$zIZdd+2U+"
        r"13k*GLT)*s8j>4EN!s}+a=|!bE*>a-_nByqOWHkT=3cOKAPomabMXYvOS?~BODDaotdbtIRyzP`Vgf#H7l-1gg7D&mK$w1u)fOE|6D7^aLA~NPcy89R+@uFuf{C3C?pe!VF=`-t!h5Z<IZ=}M5vZW7"
        r"wu+J8#a&!XUnxEE54b0K%Z;xqXL{RK<hGQP6fsxp57%XuRIr;${oKJfG+p=7#o`VevMND+Gn!yzNN>7jEwOIF2-F?dx4y{v4wvuTU4H%#<DK~*VRCm~S`N5vrNC@)P9)-;)*8DS#EMF|sPy!wIL>yW"
        r"Sd67+{=v)Bw!#)Y8@mT*tfElc`UzK2Z-JnhrNCypJQT+h{f%h}luf3<I`bf$M%|>3_cltvCMz$QDgBYaee(ytX(Mo=`ZBX-23`?W()wt53LV6M_?h_z$Jhy2SFV2h=!oaL=yxSvAaXIdhpa)*@Gf)("
        r"4aa>m4zb$&5AwwREW1}DNYZY|vsj5s@OrXUSHvg%$4M8-mkz!Z50PgT<J%#7(KYF<6G&(ARc>8pW2k(`2n=?Z+{f199v<$UN^i^4zp6}<Cm*6ugqNZRevcS(;7dk*xFToY+^&dQic@%Q!Zr1aB>or5"
        r"J+Tq$Y1K(*v<v@>=A%Zqq&Ghs$n%pQ_F_^?5?gM49b6RSa5bI-ydpOq9xP89L$p0eQtW-)*k6M_<FjFpRfhBv5Abl=VqS}yxU`*$EzwH+i+6kL(Z_rtoRZIV0@u~M!4uH}e~?*aDn6qitimnr!t$y1"
        r";igw+h1YPNRE8^^*n!NpYJZ#vpJj_{33G#Am?HilWrG1y2d>*yNCY~EBT^1Jy3%=8fK*k!<3;vkSc>;1G*m~@1U>)|-1J^oCvZyhn>OtzK0<`vfs{i3VaxmoUC})JFyWrFmB`CxXfxH{&=xXT%RxD^"
        r"@JM3~DWV+3XS^9KLh^EoIgl0<YayWjf=^;M-ft~{P^rgO$v@a_$)l;tPT33=1*?&Q=qA38dZ0o0H{V1tfL=2OvQ8)-E(Si5m*^*cXVxVg&BvScZM-xYWuGR)L;+}{y@n5BGd^Q?gKVfiKIKn<(hzDd"
        r"!!7Zxz$3ArjM5S7kB&nNZ6=99$M6p$l$dBJw*6CRCf@_atg%v^Y51tV0@B4Ge9ig|@}lB+SISCSj}+q{@md^WMDcp$zL|rL5S?JN{u)%tJu|I8;5XD99|)8Z?@4DPMYi?}&`@tcBGFEK$c%=a@=bT^"
        r">$whttmCAfC<H}}l@KjPN>Z&N)mjEeX`5v><kw<h9e#>xq1t#&U;yn0JIr&i9kr58r4SUrwS#NmJI-kjz{PN~wpwU#$;e5wpbC&;%|PQNL$8NFQB}+h!F$6DE2n&;i&)b;Newi{irhGcRGcTiBC8`_"
        r"qC+Iyo~I}<mhVtb;{Lp)m<?y_t=JY7Q3u>9;}k1Ns#zuEX-&u3?RHQLU-tGyH^?jg72T8>*ItRjGx$hlERHjCOIjF(c1rKaCF!w0ekN+5qWE^;kZ42>N(vqbsj{^!z<-$6;I`b52s6khz%Z*anJ#In"
        r"gZ)G5*>AbPjY9BiUs=*o%#rl4$@(h4Cy5Kx7&qeE#VuUcZh=3FQpk;unPE^*EJcOza_fIy;YrScR+61aRsO;|?CfGCY?XW40WZ#MM?;8*U%`{4-))sN7L+{j8(gw~im}*@!cj&1oArmJw)r9(Dk7Ep"
        r"JKV>$<b6W$s6e#1DidWR>LNSiZ!*D(NHQ;l>zc#hg*^pV!+ngw_&@1?aq^z;<U3?T2sx#LO%m7ebfL)8rhF%^XIH>JrC0K9a!5IV-=TS^4KAm-$u#s3O~C!^@pzK->1w!`Sxu6+g0iEsI6^l>2>KTy"
        r"?dsqWcToiXVWpr5p}-w^wVVi0cHB@;#A`%hoGg?5oK$^zK0*5FV!@CLA2zS!Il>YyT-Fqri<<HirDZFdix!GQc#xe#=9e1<mBZFG5r)E~H`PQ~&TN%k4F4nY$>%YYNoEM%hQ<iL62or^OJQh)KuAIH"
        r"N)O|2{7dPAdMVA6jMAh1(JhaAI(GlOYSPv_o@VFQUD*00*^^^Wp=`nZ8?T`M^C#W&e0lLAS5`)Q?o_$m_2tnYp4ESqy&q!5c=ol;Iy?m8JSVpGJ^VaNis$)S_uH;xZ+fbveYex9e)L@EI(g{P8Zn-?"
        r"?OLq5u<ncJMXySCzZ`zy8T2mAthx4!hn0?bhjae$aPhxCX&&_MW3_g9M%FL1Fzb|NmA-n~lpQi<^KXwmmDX<Zhdn!deMiW<#wE^v_YAHQnA-M6<o|m<@&A8+$^E13UHi7wKeu$s>8fw$T~`K-RDQlr"
        r"^o%G_^jNluH$AV|$&D{N#CgP@XLirO7Ud~=>*zAi?>{{k@_+ocrP&A1;ObKcEk5$f(>+kbJ>DDRS-JYzkV$vmc~+^F(=MFc<C)~3*%lX#^GwatxZTR$FFmRE*P5Zn-+6kM9BmH1dE3*uW3Bjgi(@>c"
        r"KP(A3u=b_r{HiWP&L4f}sizl=y>s)ICwAi_{o9(=p36!3D`wyL#PegJa;0YKYfnn6%Cklk-haL2--q}6J)b>6E&glo<)1wnn;ztRvFU}UX9IKNK7P}4t!#M0nYnL0YwX>1YG%IhRBThV>cPzCp4x}2"
        r"=2Uvdc<PiMdmu%->-jg~V9gwXN1idoZgopJ80~4?Ny)e9N0jGT@|y|O*Z%VS-*YSTHBU<Ajtj0V%ccg0Z+Y(dxBbV8Cmy`@G^QK7l<l725l!FZbd9{}$$DdwyHM#<o@=&}KgYrEo}n2Ri&bv@*|X!~"
        r"--%s6#dwMa(kk~Ian-Z3Q`J=)GQN6B?Twk*sQ)d`$kLl`#r}T*V*#B04(vY}m#ajNe7--VFM!ql)Z0JF6BkDH)UZF=Q;k{@AnZQ@|M?nW-_k!7yM1A_;mAL74B?{M?}9x4|NsC0|L;GTpC7SJuDL(V"
        r"-3BFpHr_w$`GFN{W0$`T?-S__W$ZtDh;(Z3f#p8|RL=Db%-z2;uV8h1jI%$HF1O1|itIlHL)PVnUfe%&uX<yL;lsbQY!H?+Z@RzsUw*NQj_*G{t~x#=Ezv(PHibTDbGtvM!y$OX0l>d>b#eN}H0?iO"
        r"4yanJ!0SJ?FTW0S8Q?!;)sd+apXfgcOGgge^4&jzdl?+MK<7VYg!Op4G~7RvEbfezk>o$gQid}y{MtXY(%6DDcH=)S*os%9u-QM2tM{BPuH!#*r`w#Y586Kpe;#F9li@!<8?1K5_1Hh!Aa;L(>*GHH"
        r"!YXh*<Jmt8DHeLTMBzWS{SP%aBiKL9c&qIiX5T;d1`5)TF4sTb5LZk"
    ),
    "e": (
        r"c-kzQWpowE*Y&IGR8{xAF(9~Ga3=&Eg1fuh;O_43?(Q}-xLa^{cMlMVUTv*<>;J6x6Kg^4?XEg!@BQ0Zu<b?rX_X>XZ6<FTaUyw0<hGC^NtiWPUbuFVA8<RNe&|3g9l2wS)egfL=yCgX=Gv%(dz-yJ"
        r"jGLRZpNVzTU3MO8zk{Vh^IGrK?MYc^cJ(!BCT2jCUXHcJY50cti(C`S@!n6@Li4c;u*%%YQkBfG!Czh54jCc8uG8hpOU&MNOMk_Q)Y3tFtGSAmHBb+$X@>ez*#-mn8L~?Z#m}vi^lvl-pS2gmTu~iw"
        r"e)uFjr}hF4fWXDzkGHMsDh+tXXczG_7%d9W%i?c5$Jd56QWoI)`~(~j^>NkUa+Zo#!!)IXIDwBi5AYf#&#j@6Yprjgy+8h&r5*X@dX|<mLP6cNN-6)TR^sA_VbsN%2H(2(D(%Vq#QE+hbE4KLEi7yy"
        r"x<j!QrRC(|v`xx?>_>2$>$Q@dSawzROn7jn2h}ny2Fvx<(==QWmDRm}@}$eG6jP6Rs)bzQ+u7I8twXy(BE4^J&|2`CEXn)HbqEgxGnhfWjiO-9=M7;6P!fwWGq^JH=Y;!hS1xg%G&KIOP(F$r`WdDD"
        r"g90SGm_vs-xo9b~B-?=A;B<CNvQ+HEmE)`|3FL}<iMM^kZLvYsKb4N$hAU}3JTF66i3)1Wr=Q{PX$v~gtS8@lJQVxgG}J{rkU?*%tx+1nudg-3f1!)4rS(;-$S;xcDZ>3o0BvFxQ%mug<VZp;*KWKJ"
        r"e(=Whk+_2syk*pON-73tIXNlz;KbKU(<dqoHQUoI^c`=(?*CpA{tueOMtl3XFY-{fGBLM%3rvUG#!Pk-X^_`jL@SPSK?dVK-GbtA%<nlN1I2q9ZKTtR@n$5wFUAF;FPUfzWd(R%l0Pj*EvNj(ZJh|R"
        r"SuDl(^?33(+J+n1cVK}SiHn|job|f$Go)O~o%8`Gk1JhL<IuBYAgN)#R<kNAA?LRr5x;n>nqQygeq)zswY^icwMuUYI+w_7A+Wf2KT~5RDg=3qh$Oq5EBEh1=}U+!+O5=!VNp(hHOW_rhFN~KJh}{H"
        r"{2uL@(jJx=5e!fyoO{zh;y$0EWzg4#472;QcHYIIZyY}j4d!+Iu$R)yzWrpr!&pDLCm)PCtO`oSHSNNrsW^*Yzv+idhPpi2({FI5yTCUBx!qdoh=@Cmscwj`6dFSN(M48Y?LImNkCI~DMc^u2GTySC"
        r"s3fF&AB-3yW@{Jq!666iimXD?zOYuj9Xk}9>Y~niIx6v;RspXk5&R>aBi`bTzG(FY;yBEyLq>?xctAo%bXF>$czBwfM_XjX^DNr3v?rl8oY$;FN>|r3yosb5nN^Qy0AIZ&wLwZQIAoln$^ZMVZ_#13"
        r"`5ZNSu!H-weU@HG+Zb}gSwpJ^_h{ixX}Z@_SG|LxNOrqD?IQN!k3l!ffKKBW`zJIL3vt;8!Ss9a4=t0gL0EdRUwx5q(%pqTmGgQg9ibwb|Lb>1F*Jm2Gl=VnbDEw?*`mHzvJzpRqcg=`81!>}NMCNS"
        r"Ybgn#6;XhV^UZOW=cCv?os!~#S8ANXNEf3ebHsV*oOngM=4_!C{Oer5_$Jy^2ko>|MgF-H78=Fb5VQ-rSOsXT=mm>D=Ye%vQlM+7kC#z1|4a+-s{E@q^lb>a#h<ew-wwGCkh5fv-CmxKk(d;pmV#@N"
        r"Q^psz6g>z1OGxM@)RuLz4ruYtG}<Axo_nUaLRF)L_ST7|=M&DVRd6_&$LG=+VgYRTt!81$G01IKq<usW*zsvxm=D>kM4*kkId8_cB|iyC5aXEcyX%VPA#7b@HLa`s{5!KMbD@7=k*}=UUAYP~jd=Q9"
        r"%!a66#63{#r6-LP^{G>kGT&G2KCelK>I>C7PAb`(GM4>7|H5HAD{U#-!^YrgS``h17S=0LO+>@v2Xi9&i`yECPnV$<&gAOg`6tZ7lhl^_GU*82-Gm$_rHwe1Dus#v&kfg8CkMNp)*|G%sKP$z54B6q"
        r"R=O+r0u}~xs)LlD(8!)i$B6kb^IL5^KnwT=gbw9{)MH7n!#bfss_JbUQjz~)`Qr`OZCFhVvxGVcg_0cp?3$y5ljHg#RvO&|<ICcZ7or8rYu=Z0+eu^n+gy+N4(bi&)c$emQJ&CBougnf-C0Nnid9h7"
        r"$jJIi-!E)sr}ab!=<?+W{-}NTC4|1`3)GK4`bU&f9QCTFSm<G1N)7)p)!mouCRweX>T3k#cFGU!Ij%^)=xJ=LoN2oFl_3RCH0xll(H=V!Xqz<Tt{@K633@*5rt=qVpV&;jr~HD=PH#G1jD@xSrtBVC"
        r"2m7rYw3}!F=Msu4)78zs$|0@!J@z~CS!g=BuZz9=-4*y;_9}6Wwh!kena!E(FLV)Jd*`UTl;`k4FU~T_Zz+_J&)rO%p)p1_?W$9ae)2NcY2J=z&`+x89F6u(9mGDNJ<!R{N!yDyur+v+RzdwBm-U|1"
        r"66K-&+ZXPotVZe=S2j3CRvY8hfv7CW@}o}JMm|c-9USF8X~(gEw}qNb$wXB96s;^yfR%E9)Und5fbx@b{uH&ZQjid19J?XjL-76TusFV4{f-aYx7c~UhJ?U$UkqvDT%o1J6;O<3EDBu%-E2<Ni8-+H"
        r"YnXc){7a_eCMZ2wV02*unk3FuCrCASlrB|W?1bt5*=#Pl4#TZxw1}7l3sd&9P3Q$oR`QCO(A`-DgK>j5!^8V2f2))HB;+EW!!o3t)e>-FGTmIqMxc{WAhEdnh}c6n8Gbd%$w?LOLRL!I4Xf>JbdYEY"
        r"FMc(5_mjyxC~Z=RPt;*+{G(j4{1ts~`~yl*Rl6#OAl^7fKZ>EyFWFJ!ohaHla7p{d3(;$O5B06{j0`h6!F^*7ZGgJKGV8Lu;et^1*AJzEIw82geT>&-c@w9Hu0k8xDu1eL1-EI#gm|qH<R`i8_N*P+"
        r"3_Cn)RIc2Fe5Of@p;2%%H4EBJgXTTeas+wk33pW&W#qK~R@0n&WLwfDwm{hrPaI5#is~>u@Ph6_U4dJ1q`k-qfutR%EAs^UyV~*Fba?7X_eJrC{`9A6HTY7xFL|8mQQ{!VI!hBpe>m=6&ax>}z%+)^"
        r"`=TBc`CZY~K~$%yMlUtlc|a6@W$givC$DsuJpDFOA<dwt(GWOhUn4C=erTw-r1?>Km}$)?)dhjKakuE=5R<GF^<9H}<3pFKao<;{C+HYE#`Rq}Og1G(hO8rB$#cDe)>3IoTKt-z^i?$*yYD(x*ol;f"
        r"A<x86_FT{EI_+Gip5FstIe8$;u@mAWJoR-{w<<RDwRcIUTnjyup2IrQ)@-1zM3Llxx2;wT=O*p+v#hb)lldv9MME}2GTsjQ-5E#xIL$Ly2|`|HI_)nOLsdOH8z3Davz3cB5S^gX>*XPhsh7B*j8cU}"
        r"1|3x=s}rxP#c>A0oegxZSPmV12Uw_b9`4AU94H3DtJI||1)YGYk|ukCW5>a4Jo@!_c&;&hMQBM;Nv)djB7Ci~P_5vv7xIp8V|5aG)8}NKGfuUTN{XcY(y~KI($74>R-m)sNyw`VWi#v}8s-yd1y3pW"
        r"8L^WdFg$9ClZB2-x`1;@5?(?#NDcK0%x5u@j(6FSat|6n^q&^WA671yUv6|!wkfrDh(}ari~W6EwfRHZ!Ltu*<eZhCMWXdkDd1-vl%4R=I7B~-K9HDlL~Nw%<i`DU-1Hy+M(q>NNFVC;)DO-z^3t1M"
        r"?%PC%($4ZZnT#bg7Bz>J)*(_;WCzc;#(0a`C5S?v@=2`Y?{Z-u(KlAp-^+c7mt`%|PC-pl)n3h}p+nFs&8N1&pCP>&&03&2upqTMx<X4@zvQMzP{q?k?p_1h#F(k3I`0TiOk`)2laPUDprhn&zVw^)"
        r"DjER!>_?=lRN3O>LufF&6PW4h$Y0R3luzz^!l76E;qt^==#}L8D#BMGy>*Rx#UN<!-_43BGvT)}i9QpJVV}31h@~lV&;K|N$rWEs?GaBPZ}d?0yR(A~NYnrSo?js?L_SETx1|M91(;_o_`f~B^64D@"
        r"S8XoYcLcj-EK_%r{YlwLE0V+6z?PuHu-bcDZGi8?G83`tXgFAjo6#!@c0dj1>FH;0S=T60mL4=Zs@%CuR;Nbd+whg=p|eFpSQ|{DFHkq=Z=WSSMJB*$E%5{RY+a?c7yv&4vsgi8B$P2bN$RcwuCy(p"
        r"Db0c{=Pv2WkHIAT%4eYoFvPh@I!lEPH|o$5s3;t_#z}9|@s8vK{0lPRYG^2|Hrvzg(9YjV83#w5D`cR^DqnFfoh?tA(Vk1%3IlIV`$y7vJ*cm=5DIK?3PTj$x8{D%(a<`){GY0s`tYKm>n&jWg3aC8"
        r"aA`XC%jI-61$8YBtO*@vC#w(4vt+*gFPkb#k_xXpktNVxcXU#@bY-2luG5}O?nL~A{0<;(DH=uQC6KVM&Puh8|DAi19i|QqM5>EWX0p<JM@x(Q@cKakvMKCf%7DlQynIOQ)N@Ki==j7k8N&D$cebSW"
        r">?vJj&T*YqzL25`S3{POXxbq7L+hpNB=NuBifh^f{b$GydzSkAcj@r;JV7lKs2H-vE~-9BJBoLchP(%xEEF=?^RL=Mi6)CI#JY+nFz#ywWr=%B%HfD!&Qw?VV4S$<8kYPvyq1&Mb=$uWo{}s2BXt#O"
        r"N4})ya&^R`NQ+=kwL2<A>ZeZUD^yQluY14!nUzjW40+}-b&o%nd#}Bo^$(^~auUtHNo$L9&>=8`HAPQgjX9APm&8)|*|LcF;+A$^nM%|^Ki50wJKZBrLgsHz!atz<YD<q5GJsc5U!@(?rr{XUL;t~s"
        r"q91@$zPqS6MML!}+GVFDE$?q6b8{b5w<^+(QtSQSv?lLd@xB(}T|_}G=Ig-pRdAeUr}YcVC(fv~6Vqr2y=WEI1}Zhk+(frK0p^fv`gS$1;wH0_zoCV!s}<Bd(p7t<oO2%*iS)BRO8e$?r<+pON&h{{"
        r"_tBkV1q8geS##x*RBLNV=l$VG!U^TN+SGR-WIngp$v=a_Mxo+rHm^%E`(akzR|KjOW?p4u&|^@&pHu}Wz#hFft0&)G@h%pZ=xigW_Q8pvTfI44@w^SKte;SyIf#DtXI2iwCc7vdAjz&%@FDGq20=wD"
        r"p0t+yI__QD@WbM{O1<YowmP*{#u;gAv|vf%0(427<nGH0vC+Z1T4m=F&FAcbc2+)GR{Ra~KF-8vU1j}u!`kya+G775bV%Fl@r0J<XVk)}<H;FP$8N2jki<VQB~iO4iGQE*kxi0xSU5>RLDt=z>gwr)"
        r"vd$@0Ljt@l%dhKNC+8;hdeY%A(v#1o!zAtB_5CkFjzWZ8fwq;j-}28G^hUkxn-vo0WL2}614UhRn>W#Yz`4%`1Zqjnzb`r86#v3TUm3NLat)>!Kj=%D2d&e7@p9~~eoX7&?4|j<r(Lc14N2a0wKmQW"
        r"+9r4p{Ri76<JXdme^3%(VR=VQB;%J76=d!#bM@ozs3Tc*tG|Qlb?!*lD-1)wrQ*x#?_k-GtYSK|0?m{ZHp)N4oy1GA$dqQJ8@XWLW~b44Se9BxJAqRn#_Y_dqb1NFWgoglUs#E19<I{=()zfziduA!"
        r"F-eW&4@fCb7JLKt@Pc%SXawW@xfn;optt>wj1*C@CE0^IvO>ZBuIc;&EtPuRZHg~c`2T4A_%vF>A1yyy-?~FxG7I|n|6}!)X@I0^;$=o;^ez;oXd|<s8p6*I?kl4C`BRd?NM;J3PbLIDNKa3-uaX`j"
        r"H<Z-d(Q2p+?6zi;CW7NZFV-q&+`B~-@9g?%KP3-!MPo``Qs|dE>>IDH_6SD1J@x`t#Wo?2y_I$q8{kvY5ph;Se29}<OY(KpY^5mauU}+E(I=>xm?b1VpU+kWdb*PBJZyEa9BU%ET(!!}4eJjpKE&XW"
        r"?%7Ia{#EPbUyKI2mhog~yf)i2gxn;T%<bwcl!r7;Dd&2F+ma=E33UrffkG*rM6~)_Pj-bmU07agEZ@Yk2M4%ZP8QbRe?aolP}wqjiMcS%KbRds`(dsXO&iMHy6|HOdZbMk%N$3|WegUjrJBY%|Ei6G"
        r"`*2lq*Eqpq&`X%&y{zt3l3=~wnT5;D{*<<Y?_h6(on4v}$<EuDmti*oe>Cd6qNDU{=oG}*(bB<s!|dP_S^$j&#q!Cmss&MBB0|H3qP{`*pi97~A|6Sn%fJ8OY5PAK_C>k}@d7Nu*Hyi$oPlA6pXNs6"
        r"U}@@U&F0zYRlS2`_FH6SU^DH3TEJ54l+2^7ko<iSex-H`3=6TOZ;T42S0dHFeK*}td3QE7EeZZ2|5(S^aoK1Gq(x{m@LSkwG-XrKEZCY>0d1zXc~gzxesWTBbq7(1Rx!G&gvXJZz5~h@c<q>ErtC<="
        r"0*~nh)C#~pEmJYQY!c~}!;A)mYZeb@lgtdL0z>|(uKxT9{p#-_)BCKMDsy%?aNj#NQketGjGa_PO(BDCgrxTrql1e1W#ahC%J%SDat3F*vyv1IK1My@sC|a?7MY>GUY}M(g<!TdRnm13M<z}cZuKd@"
        r";H+RJ_!0PET%u3J2*{bd*fpH*p-9iD4RD&!!A^HrU|k^<q-Hz+7_3y(ZYw2t2DPl79gR{OiEw^}UGSEILIm5LSwpl94tv(C3CbPFWOABQ-nyQ$PLyQ@%z4^8X9~S<-Qh>+2tBJd!>LW@`G+V6;GzSx"
        r"ho}LoWZzhVx<f#Aokk)L3`{JCqSS)ur8A8^HJgaNY%jm&RA=LZAC;?;t}jZ$91JJ@YnV%!4jyA9y&^Tg*7J?W(PBnsZJJY;7InJw?lhO|uM?dN(${y%d)#Z^Aax|=wbWbD^e6_VSc^zG!60YSzuFMq"
        r"S$=B;C>?mr!uc3^S6&?Y`<1evHPiRIUh|7`svD4-O%LRBo#B(|Sx;v80K@D*w1vFw#okEulQIvMm}_VuR0WQtl|U8fFsqzeif<u>?XKc3xn?|P1^5th%Qrz80*D_YlSBw)3r?V0Q4y$Rk0yP@AKXN`"
        r"+$(xLxLcdeo6&{VV=;_g4OEivmyHexyp*&#+v-G<MOjJf1({o^1HH{m^s(HhJic+_H5qF@XL<Q>^4Pyc_3(M5pD~kV;q}On;Biz*`qTu{U3l<SU63fGzyqrmX)0b|_2R9t!(=y4A5y@}m8~J`L}i}d"
        r"{V@3#{cWvw{ZU?%4}WHd>?UEfv%WxUtBfEIe%#P3`rPiWmbVi4X7!cw)PBOor2Z#&y(3#E{IJKjKpijJemO}aePy}?zDBz{qm@pWtG#hc6mb3P^l@frmjma?A7in)43#5Ayt}p1xH_?dLDm3y;AUcX"
        r"wGV!6Z()ZW$2q`$h?jOOD-sAJ$@X^IT<m}h`d^Z84nnF~Rr=o$X!2rZxTTchmtAh}q>v?C;Z0mLtrN{nH=2#LXr&7|l32vO7<Q2K`UBOAijkP)Ig(K(!cY4w%Vy5vVd^{d)gHlC`zS6(Za5d{V6g|P"
        r"_@1&PNfBGDVYHQ)3g_cXx~q#>&MYmj-dbDj^moc=or41RBCU)NwHwl*y{Dp<q+}#H^`k6Welmk+Hvhn?DZlOdti7G)43hoxhaJZD=uglc$Zt27DLM+Ypg~Kc1@PNUM@xy;5b+|^T`@2ye5=Tzg#-rR"
        r"=~{j7`_O37TRojrfa>;N+6Lt>a#;s5fb20kt67vEu;tGtw$k=!>G*0IV*e0V=|-cFW;-S5ij?Byh1gHeh(++ze}aut_Q^I<m@bgrrRwi>>Q;Z9knQ{|^O%FteWv&ZxkvC;EW%%cxUAJ|l=NlfpQC<N"
        r"u0T;EBddU>!noA^bgY@62BgLc@gUDd|I@pv3C=x|=-Vq(BV4wuI*_Dqkbc`#Hu@8!oyY>OzAV-*`^SV95@pnL{)NgRb-edth{4~nh}45*BH3@1P#u{YJyWh}5s;3wG_J5~a>@nLMxyt$l$A--cwQPb"
        r"CyTDMf^krFoCMOxtIHN$lINpKMSU3L&%!)tFch#qkTFv6pa0ZV6t$Iqj(Z_*$8H)`(Hz#)huuSYR`$Wa1%HM9W)bOPv!S@Ji26U*jy2xMcGeRH`bNqA_|%x78qPEF#g6Bx<h-6ww#mJudhk6O2z%^X"
        r"q_4;YKZD(AZJGTOt)--uK;VCY+zrSoUP4<KbSVq8Xw;ZbQRk(;ARU~sYCLk2!lsT(lUA~+Pm{cJG$DiPqEj8pTG-`8IW|)n<7}i0(sGk=Vlka3(|3Ge4$G=+hvl-LcbBcM#qV2cX62)k%ywB51yV2Y"
        r"OU?o|EZ`=)ttdv&Ca4?;vbxG1cxfD!4YeP%OO9fV@Cau<EyD-$Rg|K^&R;ZL-~jY<7;P%QGn?$<C1gr1whohMkrS3C=D>A%Yc+c?O6x5OalzIF>X4lF8rckv!f2y{ygM*sSPe8EPNtj|t(b{tIm>A+"
        r">pg!+&!H(!ds^JTPB{(#+mSwUHeSC@56XMXWIra&C7UHBj#eYl3uif-YDTin{HoK69SZ(dZpzfZNq>l;(8IrvWtRE(&6rAWiDvM|^O;|ve<_oldem=s<$dTYG4_AI&Cqv9=G$XmBeg{V$SM1Eq;&aN"
        r"(&ftv6>h!f>K}bjNMo^-J=f<dFIjA$rkiuhW~EFbH=RTlk1oMV^CSKS&&^6~mdvmviQniC+f*xYMo-v}L<t&gHdPDqL&TT*5{^kO+$obMLoh3gQhLFA`x2Qbo!FJ!lBLt@xYqC;w5N^HVLB<WQ5z}!"
        r"yqjO<mwlRMK%HTrQ%mUsEzHLBt0(~{Qj5@RRv9%X-%W;aA`X#0#z~f*_a?pkgW<4qoD2|=u-GV1YocuM(ds2>`WK$_E0I;zRd;~@q)qg9s5Yw^81H(<chiyn04%a|veEKJ-WgGNGt4xv(*~#kyiRLK"
        r"cUbk+(tJNTXpIr?$Xnw#E6B%@A-?U(c&NlLk!d0w%nPigXOYYqd%EP6RQx&RDEdtI1W#&ndAtA3S4^V&1C6y2yZ~Jv_^ix=kya1t6XhUtpd8Dj)Q3)HF4-d@rH00emok|ivpjq#spj}(E)6zj$Xu#R"
        r"b_b8i8Ku}`WG<!PRWg?f%UpV9)sVUL99MYf;2G-rz({u~F_WG42y)-@s=1XIa>^(TT}Y%+Ry~Olfc+V!7A8^BRR`Fo_!?%S+zw{zyt&9SzL`#t-Emi7Hv1uapKTSVtz}<Xo&2{Xw`t}AHG`b(tYCez"
        r"!930Cqo**<-miRwuX<G$hPFVP<o%4|+)|ZkPEMYVy%5=*lN1FngDn}gsbt_w`XyQl^@l3fds1F<-k;xvlwPb{AdhP~|3;nQc=E=~t^SL?L%1;$XCjIESvCQkgMER)xTJ$vf9ojej*2?hC3{_iHcnaD"
        r"0y;vLKp0z!Cdwv}O6rS>u;JGMZI~!VhZ|X?6Fnfs^d49tZnF(5Ao+iwHCDL@L7g%oW`f`InrKQ<=PJExr@=oW%2`TF8GEEc8`@q{OH_mB!Fe<jY7XVBv!sk9u8E%-YvqEzkV@h!+pPChimG3HPuwZI"
        r"3tN~rocw3oEDc?O?dBt?_DHiWTP?kRQSu||w$s!CoKnMHD!KQV(L#2y<7A)bJS6hWbc3i4gPj!VCL`=4WR!5j#y{8C;{bJU;BI!_Du}YPPW~3Ik^BT@fmblz3eu`_UsY#<G65bK3nlHw!tk`}^tjnx"
        r"683r0iu?Etl3li9!Y7ji{~-DO=gAO}QL=tzsf?U(${Ix4NRF!UtC@N;@Si+GeU@2&gLX0M&+fj*F`E-`;G|Vw-tHtwGGg#v_->@ge%}sKJ&h={I;y$&3Bs*L;wu?vI4qLSCGmm5aLzeRCW|mg3rwY("
        r"QBlZlPbU3DG9HxNf=vpHaLwnJ<a;{eJ6+}%+HgLPJ__W=8{nt8o#sIG!L*txUEr<Jg_@!W7`{Fth2$}9mO-i^#);=UNCD$t=HlIn@Bdisg4A6v;luNFjTS`|{<WG&Dt(RT#Akqgw3!i9Z;1p_%iE5a"
        r"_BPo@jze#&JbnUGO~%Ti(a<b$0Q&?RoE6lvIX_N4Xt`5~#(D3;ZJC~9MH5)!#7TDTYF{9&MK&nqNk)SSvAy&@_d|i;6S!~Prm2#u20EFPu@GhUq}Sy{ho?NEfR{M6XhS}dH=!Oe-*L#@z$EA<JAO0i"
        r"=);T#^28<JKWieXC@h>Vb-40@oYaw8RZJltf{B1_LCc_#u){p6Y=Fk*A=$i}!TvxKyxFNt6}trKkJidWdKH`m+nnp9i^u^h?GdOlxa|d`p>XglpN29K+uTeK^Sh8{tc4hBymXuT(9KRkouHH%L(j>3"
        r"UgqscGAXMaH!bZfg1ch5^PZ&W3sFNjY%iB>fWTrsi_F1Hu*>Q!+s-fC?;Dd{Hj`Tu3ACB{4dr3q10`LLB=a})xJfUk7@Lho$qkCaOTlAqp;hFp&L#JygCz^c@*|{?vs^qNCCrDcH19(Sdlv%{kI6F0"
        r"Jx82}sF=*B5prXH;^xVzbc}vdTgzM0f9-Fghjf*k+BmM#0)Z6}ZTF#Ey2%!K_tjvvN$7K#VQbS8ND1pLD=rCt23N#Hve_6Uc|V5a57dF3&Q#K0()}Y|8ktzPqGd+h!=)1Iu-STc*Hb={?lVT9vos;F"
        r"T|31q%Kbb5{q1$MGO8#~vR`iJ1+$6F%*>GDNhQOrSFAGcN7~vg#0ugyX36tZBgKNX;IlJ9Qq^yK)}Dz7w6SZ-J$;DZrY@rqdR1)!Pfrh6*F`y6F!)v-%fFI%y%TJ;a?p4Y0qf;-^20{+1Gys`)&SoQ"
        r"vfiA>O7faynB(Og$S&hA7R7T&f7>W$;<p>fTzH0c{Wi&tzTspmi`=lYc>SY;bdy=wHBh-h&if-sBwZC;q2*K-koo@AB#hT(eMC?yA(v8wOtKPa192Occ`g!1U$6d+>XLS5gk<$i!BT2@l!e3vGZV!="
        r"L(7O$;I+%5`>@3vLUV{^(C2fFu+n0)n(Vu&6xPDLLqaWHSzT*~lDWaZp%JNO<WoPOH!vh^z2<j@(52=|ag2r=xwKzSDLTU%1%<7A%4R5O=b_^yW$#LCtrqa7xySJhEY7HmZZOB&-Q9t=W=DcyWRTfc"
        r"GUx$lXPuUeozn<odC^SStC!Lf#!L09r0MVWdtRK5*GH*uoOh&Ca1|V~Iq4}obTg+3Y7Jeii=>J4^IA#UaRai<_{@5s5Aex+D)}<WszK|BK@jfGMvj^F*)MS#o><Y!Ll|Uu=na{X=L2V9hU^37L~rQn"
        r"WI|)5rhbq-q85xw%C0<OTm22)&v|Bsjp_J3G&9SwerO6@3(gTSbgR){bxUtvY5qWeOAX$Z%#ahJlNz{2@Iy3<^;tZnc>|BMPJ9#{Yj=h6c4=i4WH)=!H=-)!_f%IwCP%dMlRqGtjc?3yW)suO3@e?o"
        r"s4)Cvjh87H#7}-+BoEA~>Oqu)Jk!_X=H!STp^id{a4aC8tuvjrklhB`YtVm^!z<ECqA%q4RwiGKoh*}V6n(8RN)nvb8?#h#7!raPpqO1ro_7#*bt2GYuuNT^w;|;4e&T~z2K^bj&FYGCJP*5QuY%u3"
        r"ReTBl7@@4A<k!DFThuWAi6mMLMFeeURFWt7N4|3u^tSh-+7M}PC4UPFVacOeb~J{+rO(YoA?Qxtg>R=L^rH|oFVJ+71hd%nl;M)mN621Z1!jA5P?uRjRrr6Tj`LRDsi}Wrx-*@W(OW^By_0m6NxH)+"
        r"hO)y(YXE6167lua*UCHa8JQ)s%!mHgWHbU^|KI<%C=I`SFTiiUq)%mUtz}ziB|I}0)8nEuv<=RL`LZEZ5HZqcu*|4l)=pATI#p56WTdf;VlSUWmzlSe8B(!xX*Nk}>-A>hAvtZlW?A`2vdvnB3PBBf"
        r"xK!zHTr)6+H>Vq{i()vnc@Lh0?zc<98rwuQVYnG0**yZDdET;2e5_Ra55AamGv={y-k4Oe)9?)^H$w10l3xQ!euZAtacxts5^t~!@so!rlhTt+@Hb#nMH+Or8z>PZlYNf16bGPuus147u$`tv6C(1X"
        r"KhP|&iT)*aKzkl7TVt|WndTM4;C+INp2G%ePWlAP!gBInTtvCa&p;uv(K${#h}}@fx`iIX600ALm3K8-CP!~n5v9Rn^Mn#gzVLMDF3i^N%6T=VWyM&?=ww9;WmgZUxkX#J5pOHDS_p*+iwz6Tg^I*6"
        r"QrTN{5k>`XidA&A;y5Z@W7Jm`!4aw2siFc*^Df~7Sud*+n#4Bn-ja$Q`|7hMXdOJVcgv<X-*`kbqFyjq4>*2OnI~~hTqw~wOu7dCkU^5Q*YT#P3T&~~O0TETC@~8L@reBs7^gK8@A!1q+~0_Nu<o+!"
        r"=omcL591$j*yzhvpm}g5?J(8A#T`=5>MJVJTS&<K{_Nil*||w($?UmjJw<Jyw0%xKDLvftdBr3i!D^fJ*c9HAzo3WpD{$8QMhl|>aL^jAOoL6v21;bd_~I=p`<dmOA;fvlUyygg<18Uv^>%Q|K0vyO"
        r"aOmTdLwRAfHB$Oj8eW|66jvc-%uB34x&>WKF7?~rE-3lB0}yXT<`V~@xKma+0T+$y^qRc;qyFr)y8PE|JcneMk=8X5C5l6gcNOj^TijA3D^7u*Mr~FCt%1nE4Y=zRq-{hy(5=;I0{E=2Bvzhqwf{N9"
        r"n{Q-)oC2Cnl~r)hSV7N9ZR`t9g?aWX*@4T$a0gIb7+`H91%%9`gx1PsHW<b80PQGm^qKV6tZWDx1g(OnBn9_XvP&O`Fe8+Xa*9XEND&H0{B!t5I@(SU`)L-@n>VBdEsEN}M5m<E6?&Of<r_pn5j|42"
        r"zo9%R`(-3@NqRULI7oU+=Df;dWEy^!gwj}i$B>#If8y`xD*YEbD&qJCdeNARd!pXbPZhjEcG!b7Mv`;+;7uIG_mVqSPw|EvM>(YKx&?+qetwKh5Ft=a`c!ere`Dk`{@@9LwrD(WMY~v4X+Z8`9{R67"
        r"8KzjxX@cyhJ#0{Fz#zHn_vQP1^}Zxkl+1h>sV^OSKKUggcs(*tFAIO{p`@d9q%Bg-4t{A>k!pT|i~MY))<$E=M@fX)m7O?yki$m1CoLjYN|M@#r|?CP5%s{8yh+L+(#-gq9TXWzZEFlZgrjW(mZEXk"
        r"8|;G)!y+p^b%}wH(T-8Z<6cfD_#+zP*hIH>UFf8vu@K*eHgX=r<W9EJr;11#KoRm*Kbvpm3@6x|$zXxtmA8*{j6`~er@%NXFX{#{P79?UxXtb~O?u`|J(T}Ty7E8#6fuM%Y0C)gm$dJOW71PHz%4n6"
        r"X5uTJnL1MWNjB(VYGpBp95vIF!Kg1ZF&$-@<mL0Sk<^A<dLx`&P9e7)L58CAvS-gW&pNxwXaTUyUWoEQA$t(%A>wfrzk(tNvewZ5_zlQl%!QQ*B%77B3n@(?lNl`uDjSqDGAR*!5^3lRhbMyZ*5t8X"
        r"8g5Dt?jrAfhrD+iU$m;pO?iS{NgA6ZJ@BV_ST=&H_DfP%swB7F)mcTR3k`AvzDpfcghM=B?n?nwM9y}dUsv|QCbNaSiLTJv?1Gz$Qn1ACg__7YR1xW*jIkdTfVOr^spMZc5bO$7lo*j2Haof`Zc`MJ"
        r"%wI40CksK<$aNzEF9h9ODLZln$f8dZ&xr>W;Ie60*JO*@W)G9h`V*5tdFi5~WtON)75Q{Q?g<7f3_qVi0A=QXk^6RGNwon<wT;DnywS5-sX(q68QFaC1@@Q$rKJ3Rx3yNP?z&l<YA7ST4pzk_<&Ji-"
        r"-@<TIkk=ur&8B#`OsZ@4c-g30*fnI9KENXb4bTd?hrb9CE##)3M(<=&?Y6&4Qr%&`CRZd=BO{xVpEo2UoqF&=<ly<qcRdrNN<Qr<)9ShtiN51RNv93Pc^vz+X-J63rjB!#k}di!)r&Hc-hn-|pwb++"
        r"+qWRi>PCBtQ7|wiLH+48qT`+CN&r^qBUoYC;%e)S$TRT;|8T0Jagf*Yl1ic`yo}!$5-F~;$8wra1N+r*{+&z{h2X5W2I|5t`{G>Vc`AKr?NnC71mhabg*wPy8|2@}Pd!BC&N?#RZh}g}8f!jjCu}?@"
        r"Es7nLoZXerhh$?8eI%Mg2mP5;(`vlSsRGNa<?^{2>`LpbjpxPa2az2%1eUU#GOb&RxA^SOd0GM=OLZp+CQ7~bLaX3la1EJ?Uf{Y;FZgEN`@jF?5}CGvHISrm%4w~vgVDwr$vEBNp#BuDip@Agx_1l="
        r"v{uV!sgN`9jNhbfq-I#~4J*ipO09m!lYP24Krix%k}X=>m6b-2-z+bCX=cc1{_i(Qos79G8?Q@#+9l+E+_$RA{{Ij^N?S>9@XIiqw}A#`F&Zb|<-WcIUWvi@zLQQ)yDh0IzTu_jWd4@i7pd46sLV?6"
        r"ETom}7u{bq3%Mu0Fri<B@no1}+Z5yjzyCB{sZ@ppv#Ly@iFRc=Ky-u?sf*RpT#zQtMdb;E8bw$(v<#Z+#fV4Tz?YoAP#4Law<U{3LBg+3%68VqzrppJXJwtOZTJ=X0Uh<%I1edmJYn0>Ij9s!4^^aM"
        r"6UhY>#E;BeFjVH&zt(j$2@ETRbdZVE+p}Kerh|?2YG!_!<mA)Q|8lOUHAguF1&w6crbj{`SW@|fZ`yz0y4a8Xb{D0w^zqhC0aOFJTRTW)x#NxFQ<N!cG%6^TupPn9K*%5TKx*Mx@U^Hz=PCL46>{A8"
        r"OX&@7?VDtdq<~$%8Yn9}%V$cezh^C1#=!?;f$WS`;g!L}c@i$&b~u@2H$z$AsnuJmBOXsp$u9b`m>|~r2oKN6wi;{jIW!l_8%yzNU}hFJ4|Ru2!4zDApCz-bi6WU?NBQJzR~a^5C>_VP9-y+&#hxo&"
        r"GX)RyGqj$cr0Y#D-NdK!DYS#V14W@)@ZIXBbbutIJq4-V21aEi7oSLqIexy1d=r^?b8^_~sPq#_c(zj>34F_{P1=g5xa#+dT4~gf?lu0!iI9l;%HGv1Kxr4{1J)&t42GljJ(-d@VTup4cie!?PGMyv"
        r"R5H8JhoTbn)vp0Xvv5DBuxu+gB-Q*Se7JsU0s1F6Q5_}Zsho~zB4CqCZ!M2X$?WeCxQxHy?N(Q^AMMA7&ByqEjj58o0acTnzEr-Kjr02Rpv)x6+#~n@E;Mznq0b^#`j#U<U&|~dNhlvA21_ZMa1m!Q"
        r"ycGlRV!NHvNH}<dlMaQ$d8?(|^3QmeWR^Z`B;tGz9j9-=|9}?_lALxtcw5Aiu1Xa?f)p@aN+sEUXOT(rer^YXqPxuJ8JtkRRY<7{d&E0Qm>Z37F@|J8MR;kl+^#G)G}JC5-}N?r>(TiVny7DP7sYF-"
        r")yj5v$^9Mvmx&OIVo+|VV%CwqAGF4Z&EzPm!ehx><0_sZQ>&M~4~4)SyOC7<Bm5)K4Xx&(bd3d66Vv$zlFfdA5+z5?vu#O@`^<Obu~e+B$0!weWzxstyd_B%C3yyN!fK=R5|8moCqMdx6+6Au^C{fz"
        r"D|U?#>*-1J01iTXG*PyoqQNI50lmf8zK8liBl{NVB=3KB+B!CZ_a@VvZpsp9AyP$a*q}d$Z(<dG??j<eu-=+2wd~-sDYNOeV7&U3XQo;BXsLO_$b`?sZPDO=?a=s%KU(!kcl0kt{BPOGC)<<dWDV(c"
        r"%_V_U^`4N#(AKQTI`C)`$|uRB?=1JcoH7E+i0`r!SJkO<2xoD&!38l1XLZWSxiVNSdunD_A(d4{=GclqyVMur6d7d<!&_v=4V2!wPhTM(6E7;w`;%nz1u6&;%4nG<9^Y>Im0yA)c5S5=j1y@x>m^!="
        r"iG+*%JceAgV~__2tx}}DxQTCh_7kC>V9i7$vfAz|wYA**rSykiqPirOZDwUYkTkL5VHhgItCKhOWa-q$?FCX(t?g=LfZT^S{tvQIwWPQB8kl9Tljq9_-R&GoQD`TA2ptbKGAgBbEi%Aq2CqdSo|EYE"
        r"^nIjvUvToG4>C<NNGCsu2mczWJ`?N7A2S5+fElO|Y6xY6qsb4n7r(Mj$oAt_I*9=8<=a4i^0Uy`!AetDDXxmFa86$V0nrz)a<U^ge6Sjk>f#-q>se098!K3I5lt@0nKp!gxk4EVTqsh#wT<Jrvb>ny"
        r"XfpoK=_L$&*&ZnAdkJbTKHvua*U-#rNbm6#kdHqTd1b%-fTCf9I3ozu(!-Q#xSi7z9*GwCiXE*qkr{Kvp~#1yTP5V)+{F))wz7;UoIE!W?hgy47i5<GZl%~rl2J`wk%U`U<-59+5#k=66X2wjXemiu"
        r"QF6d8@kk`#*G7nFLNrvKhmhNLad}fEP+M^fU-h|&YQCUr#A#S=|L<F?Sc_y@g&;Qy;Fe}1UWLrGPs0fLl=O096XZ>Qu_vHkcp2&=PT&&3!SK^MMbe9s;Br38R(8YwhyZ4ao8l#IXV&1E$r7iiR6<4W"
        r"0k0J;b#@NFak8L0IFp?Qt;7y|>_t?_Z1I{^cZQM;C?2Ik{lHS%Nht}d?Sn8?=_%Eekg{IQAl1FjIj=m0ydpbV4xRP<<cqkD39o=ULLO9E6ofm!x3N+F#jbNa8*9m*qVF(G|H__<&FBntGRi`@^^9yp"
        r"DYz2vFIvHK>xd-W+o+YK_fBagXgednYB>+dcU}suhYnUnDtHJQ1I3Jw_?G<xPKkYZ1#ch|vAvT+vaesn$UH2bx|Cj&-an2%!qcSM>iHV5gS;s5Tl3_8bQ0<1q_KGz6f_p^u<J>OEs8pbkGQ>ma`35I"
        r"TLj4f`;hec(Z+Cm0BkW;`t&pNIX)?!U>Dkm&)Re3w-&e0peVS8hKnD#tiK-FZvLdpxDGjFHdlpYtAo-KDhoh4VVAiSM>~_GKDy#4r?33^rA|rdxkyg@9^ReufxhJ5p$qQ=i^UyzmWBF%lE25|LrxAT"
        r"fvQP|_~~z}mr%QiWyEm?KwEPF&4zNLI#AYlgkMXRUWnG>f1KX(?1SuC(%p`smeN^E`7zO~x%3=A1JV4gh=x9PB{E3FN$RR#EW<I*1b8aCVayu}FW%>9hyamOdyR|f!{Mb=_g_v!+(ul)?}IIjR&1Z("
        r"aK<hT2hDu6kW_Fu`0SE)0<1y(B#TcLpYSSs6|(R#G(cR%)q;!Ri1nSQq9G9Hr*z9Lb_$Awsp7tLnO0^`Jld%SKSVSx;PjM?bxlt21$N6f{}&(r)XG&yJfSC*DyTS#3BDz7&^PRI1_M#r$*sDP`kXc9"
        r"OUX$mlvWa*V5R<1-tHEhf#;Vb8Y#~}A<S1NSWY|38`CNHreV+{;-PHGkF3_D6*`GGJB4A4eGz7%#*&ZAdybL}<|tN<cO!TBSa@MwC)s49s%D(Vs`C#V6|?ayUSEX6BBvN6iHfpIRQ5g~BT#+F!q?%E"
        r"vPG`+U7+{*6Pf+1WETob%F1F+fuQJ!pW4yVIdY?R(vhQsZ}g|Eg6KtZ$PO~u>_K0Ny3*bII!)~F&<72}{q1;s!k&W=%tigg9X!Q|vIf%Qd_R<S+$b9~wp+=5k|?=it2qMqcACrnSO-^=(|?4|IC;=V"
        r"tcx}>Eq|x1r5~k}9#a;HSNNK~5K_h8_^P8pKDkqGamHYEV;-v|%945twtU1Z3drQDZKps-G#(dqg7~gIM&3_T>9sDSk=1}+<13-Gvf2)n`F;*}FeXcn>;iX1GaN2A=zk9B!<MKb-+6=H7#_+!ukKWq"
        r"`*R4t)w7y6=|XV?p4b_nq4XyOX)>q2+e__#pdV_2d)s$$lHC^Opx)vLUSTF!M@Wb$2Bs}3#(oD=#0~KbpR<=c1>mEI!j<ICoRV1{iEd&=`o&iKDP<I#Hsa|qh_|U^uLp1*{jZabv47xoQb{@RR)1bv"
        r"0OgS>aKu^;htc2C$CsEIY_bWNEdBA1?4=LnDLhz{TX6z!3!EVq{$_QA*{GX1gB>dlzjoeZuhQZB3@ylq(C12m_ytIxNS2`scr7}II^$bu17%lgO<p-yNl{S_@)&#JnwX4>^I~AhH-F||BzdA3<mMA)"
        r"i@l4p`$y9Y{2<J<JCfGIBULxfYyqD{O`Og_QjhJ$QGCkNls=HRe_S%ac^qSOg%_eRet{^$_>Ngp&fu|}MHFr;Hen@UoSMuZlk3WDF$2cynMiB293Mn8Pz;{p`Avs%L{gl=k~}P2-xv=UMK9^T47?%&"
        r"PYp(rX!zl@!vo|~$NDqU7kmgDu``iwA`UN*PkJp%;PTEFY>W0{8~)+RB!6NU>{Z5yUAU)FOD1MD{2X!NQ;?Mo=HT{D7Wr1oa9G^v@I%^WrK#d#oqb<fEqqBf@GiJ0ybZ2nOlIM-;3bj^9yp<-F4~Qg"
        r"lWJ=P=zjY)DWW{Wo1DWi9uG<Q#VSxFYQQgC&)ZL(!e5g{)-BpXT!ke@QBnY%!#VBC&=ifr%Mx0<T8j_#iXN?&Mx)48{Tne+JYHq?C)t(tIJfr@>%=Dzw_S<m6O*8bc^|&W_dIP6hEUWP8;Kj)L*9mb"
        r"QZ|X&@Guxoa-c)_8fuB!;BmewqB#9y7GcfM0|*HoA&=1$?6YzZT|W7Wv6ri4yt7=oKnTp%&%k>zSJF^T$bib>KmL1=845TP@n1MT@K8)6+l(i)v+RAd^mgR6Oc%{cg#hY+YXllmlP`p-c5AtvU-468"
        r"6r_oE__3W2vY;F|B)KEaO{(%ccsed+UgEjPPb-!5lecr%I0H;_&q})sltxwY-9RaEl1wtM(vM;{j5TtR@n|WIv(CUqdD4r<X8sw*+RG$WrH6**SeXf3q}S$^8I%{l*H;OFJLqvR1K&pFQE7ZSP=z*z"
        r"3)VJRhpOXgb~t3hU4j$gwe*bEI6JoFCqBUk(@!E~Tfojl^f&%wO@R%l2+m+pnFfn(MV{yg&S6%Euc9K3kcwjn;VnPYXl-!^%_8NUG0Go2o-b3j;QrEE2EuJ;KIWn*s*AU!O<<v<gRRQj8ib2GRiPAC"
        r"yzS5?@|C|q2W6wLtL(;ecsHdN_FFl{Y#4|(N#-l=grnB@i71D%;g5lTML}{vltwK8oLy)PUS#cqE2tvwX$jsHCfM1?L~#lCaDIrtFm`Mlf+$w}5t6DWNIL&dGSwLD;RdRN8}Rkg8>%_g@F!7F{?tJW"
        r"Lp?DUWx-qQ|9QoN#EfVF*^aQX6z_Mkit+N+sXWImZ$9dScKjdQ4=*!!a1%VJfy}lCGAnz@91KSVaUFZK?0vF3%Xgk+c7Thxp?nU-a|2Jrekg)gpoX}Z6C*N0VH6a(adoRLBsl$XaXifIfbXHs;syTK"
        r"c`G%U0SN*4gKTXl@N`MY3I@I!H+2f&6lGK5RI*oDBmHDHs)1|hKA3`TqCR+#^EV!kEKv-XwaUokaiI(-A8u<HA{6a_<xU}}DXyYg*lQ=CCL)NRI|Xq@L{KR1DEVxi$b!E*-NXqLjidQUaTzZW6cK#b"
        r"I)&#7TM%5>@?(ms$e+j~33M8oC0%@&6OMx-1f?kl?b{*@skkVQm8~N?Ug6}x7e!WN3coVXVt6SUD^iq4{GJFXDjF)}0->);9rFlIRNA1fN&{tCv-PV^S1A~K{uQY`z9y^jeO2Qb|6Q@;hWvc6RqgsT"
        r"uHL2|o{6a|<360Mv9`nZ4Y50py^s2P&dk_<CO0@0@d;|U9~C>kvCWpartiFYCf@iOyXIlWUa@&^$Iep@JUXKtifz4hf3sJim*c``hb(KH7ivuL-Er;AbUgOq=j%BpL_dsu-+I`gn2QJE4rLoxisgP1"
        r"cY6AwTgK|^v8CqcE;O+qt}$y;SvWB3Tx`*6P3z7Y@I1EO#FUlyPTYz6opoZTmZNUR_6`;`o8b$w+0y5(=?PbARH)RT!lVUvVl|p^<=OK$<0^y=Ol0di#bM>|>F#ZF;u@W-e0zV$-MAU88)djqLaC9j"
        r"`LN^n3f+p0rav3p%Y7$qaDkmMw}#%0Tl1+`{<Te?$2INLbJ^s!SL2qfRd(-;K{edNyzT4ceH?qOS+9w&tKEw$K6T^X6Akai<vC-O`*QAFY*d%nWhW2pja&KahJ81PYLumWKX&|eD>mV7hHS+)-;3Mx"
        r";cmUz!S}J7|9bU>tlA#;=|#^Sqs|<RO&T@h*PMAGHfggu^1}2dv5i-pUYcX_i@3ig40@D3;!13T^NR}p)A2~Gx8Kmhg9l%ZZQbgaXTcpO_W2!S;R^mNcAHPjfIokTTNhP-OWe{OvDL0mdbVKE>DYrQ"
        r"1#TUjy(<=4RP{Bu`7AbHOw6TH-%iIxzkQT@e#T9)bGL=o$kc9KY_FUtDMRn>i(O_mI2!Mt5xaHcugv?~o{c+L>Gk{g9r3ZOO9^%Mkz=uk?mxbIYtoC@!HvVG?RB4uT`=bN{R?jw#;z>8eaqMit722$"
        r"_ZhwZ#I4wjgXWLvKmJK<)(oNg_t)2B$6gt8J#);|*!^)WLuRU5;zrK+Js!qwjAj36ck*326+7Ts`0acJH^y%6S!edp8pq>qj&9TIZT{1-tlHbWRi5mQ-5cCEE^XZQxPznj-s$n}cwD8<<!a2Hurl`S"
        r"y1&XSE_Xa`;?pO_`iPrxFD|{^o?kl=cX-8u9TUA%;><nAt352aBlhu#$mKhGkBR+!rCh#z124t>Dw=Lf<lG~1|F7Zt{-=V0!T@epykv!xvPYstGIA&@QW+^LTlUN*ZZ48}uYK)ni%1$&4uuNYQba~6"
        r"qL9$Q+h1^gc|Pa)KGXi}Z5}%xfc-)1+p|-BV67f4RcP;uLJjSM?Jp}~pzhQMy*V{(*No|o?D7FQrvug<&1tx<_fu+YEg2h>{h1pWI&o}sAhbrV6E%0J2N<*T!FpP0UsYo<nmm2`jjM`?%`%?UPj1Dq"
        r"vvR6_`9w2*B36?(jN9Q5u^$<wT0yvQrrwU@9uoeNe}-NP!LEv%avW>P(4DvKukQY6JoW2_;*aQR>~R}<5*bwhyNaj8ty~|&M=96($BL<_Z0IeSB$)uJ*Wv{zGzqXpQrO`vKn0g7@yGsK=@>Sl<fkMM"
        r"hi=QYzvq7zfVP<0jAKhA4szUjF3egE&qGhr1q%@%+?IXxtwB7{26_|JUdNz<iyc$nfERxFzT54rdLPKSKRVL9O$zQwg>}5uNr(S}b(iRU0)ec=VKojq80YVoE9jIBLmc5jhSff}B};$$E!$(vly?jG"
        r"Q}h_Co2BSCjhbPlKCWi+eHLnJF-jgREkJ|p!a#n`1kk0a;kAywgNbKsPlpAyfKz{ptl!^yuv-`wO$ob?uGMX4TxJWfnR%JgY7mdP8dLhl0!HvLc~&UoX*nM2<LhtAOTn!|zBzX{61-S2V0ru^0h$$`"
        r"C^*lManjNM302_|49BUI@K=_CI%Di}+hj7<^mlF8jXXrLT~4Jt!%Hw}Wk+LrK?0nqe)013QaEVc5x-o_;|rm&Dx~|Np5Rk!@$EEH(Q3!fRff3-kTR<MGt;>j&dphzNYuN8mtU4qraZEspn6B&*oh!G"
        r"LijE?HIs`E<Iff!Wix|Wv7a&HP1oV(SGsVs{6f5a(xSJH=RRIESkjQmErPGpAxjqp6T$iR0ZI(T3+7~*J}Bs=Lych@b3Jz{s+aANt7UJ6+I@c)uKc|N?JuaM0dF5*Gxz*^_smEPD%Bk(GTuaAp@-z#"
        r"KDVHJ>(-~(jT)?F8u_}LNgE8CrR*L~JOG1whYw9zWZ*nz^4zQ7CS;law!41J5zBifoJ@35K_`MGfAvfhEbevwvDOfY$B%i)o!5*4FE$as#*%1g?Up&T`z#6S^!9qTM5VxIKf-0^u42$nIY2ePLWbo-"
        r"e)pJy{n03r_eywWH<+uJ$Q&_<g$sAx^@Pf^P&|an_^ZbO1>awLlcE$3`qO3hOuwSAd7G}r5_2LLeXE_HFi*h<iL;+_mNW3;!m&u<+!WwQ?sERZK*F~zcIx&G7VtHs9OFbuc<j<S|56Wkcxb?PknT(g"
        r"5MKSInINQsgwU|9m~b{8$m)vw^dJMJY8lMDf^4y5I3~p>%>jEVj;LL!kHEv8+o|#wEKy-)Qb$Iu0yL92mIyHk@b)2*(~{EzZ0be>SGK~jemkk)*`GK_Bz5da`j`QX4x(?O%BZ-yR^N4D_&OF?WkKJ|"
        r"G)($FG_Xrp6FvL-Q}ypVqwRDZ!`0Obz&#W~XGR-?+#WS&eA%<1V5Vs(s-_!aJ--Tw2*rVfVY}UiY95NW=8))x^`W2sS=TKwH*jc+8Q-s-4{VP&duEanpg+$spp%b)*S39Y&EAT`kx%7hMQvm3H{!@>"
        r")=b4hnse6cfeDyXaHdK_KNHsq-xsK^CWEu+?N`+?`CxXvd60c92AKLzJ#rdKLr&Ux8#8hwN<HT}73xUAdLtH5Uve~3qn|0K8`<FGtkB!a{4^99mb76x?F!%eq~ZeQt#I3x%=g^%Ow6bM<M#ep6ed~<"
        r"wVzk?gL=W|k?vNeaF@s<Ki5=?UR!j1b#rA{pT#s3U33(sXvCi$kaWe~k5O8(9ueUFuy{#V#2id{%BEb=8mrkSXgFUN!nm5Rq1m3-&?uL6&Pp{E{%cs2SlykC0hii`u4aT|NJa%M-{WLFf2*s*Da9Ig"
        r"9Q4x>(xAZ4WW#_T_Y1LHIFMy|IS0d}+`Lb!7DC-R^Y>Vt2s{vfXEDe9DD-#yWoYao<Ko2L)tUH<@K-v#sWzPo-Uk~C8U-lOy>;qJ-AFcSzS(%h^e7Vt%^Uk$64EfDgkHRH)fbJ1m^nWQMWFI<?}OIw"
        r"#_&$l1;<QDV6AOp!Wx(Xd|fu%Znyftvm^g4X1E1lPR>Q+Dl-!NwQ_Y8|3QK$BLw-Rh8#?6r3#Hc)&uW=GbJxLgR#lO<F3DkDXt6ab8nd?K{@H#q6)J!rtcHWH+!9ky$jB-_>>dD?m6x>J=_hp+_iyw"
        r"8HiBhZbk_IoP#_$>p|2j)_85!K`q-d1HO4P9}O<g#Ibt+8^M1FaQMh+AJv!f$h99hlfGo4Y}wzB=^TkrAY(25$2kYjsdn7)JRc4$Y{^HRbyCp5?ARCUm}{^$ZF#CKFBOi6tUE=|T!;OW6+RqCB0<|s"
        r"t${Tn0oP4F$E+n&;m*OAl7ljFcs$K@^USkY5Unu$e6QaXHcn0bxLaNZ2V%R6c$o^&cmL9OoktMxX;*7Twr8U9<uvxIOfs0It53^I3c!Vf;=}^-X;7q7->1?Z4Kdpf=I7_%fMAQ5PPLK<@Qlm%X*LUk"
        r"+s;P=9WEvSO?VoqWi1H}79=lyccq}v4*Ahg=`Lt8Vk=EyO9T7OjKNF}Dz@=R|L|9jL~~Z&!6rWsl>0<*SAG+O*EU#$K{^YZZ*BAj&F25h`?+G)rxe_8*s0sqo)7ka+UzXmZ(xzv+nnYZBiz=p#wtCS"
        r"gPo7JdRv{Gfu#AL#u(F05FgvvPtqZQH|t5Yr_<qh$&GGz9A7*t6I{~wS;vA;*W%vB4FYO3^}MO#Qp8-Zr1<2g^0<6CPew8+20jwSbaH)cQNmHgV%;nfwym`LkN@kvg5rTnr)|!#Da2oCrsan^E3O=O"
        r"_+sEya!5jjYA{?LlJ7T8j)S&*vTd{94or2kOnP@Q5O^8b4HMrxKtHuDH<~#C8TL5YC{Cwf^$y{AJlg?clJ@s(UuQwW{@W#-M@x}pyqnWSE*6h%$v)$+C*a07bWa^|!@|qgjchy$APBGe%)ZLNsfx}$"
        r"thdN`=FRcYqI5E_n0njfbw*$fSJw-DX-_n<eVt-LSAvXe++z17LV&fb>|b?7!J#m^KkqC_;O|#qAZ~9B=N^}T-0CsFi-NnfI|q%?OY@1Hq8|ZWT`kp1%rB#qqzdl@#TiXfd(MiK_`>A<v3UzxSuCtJ"
        r"ytMD1Ti4}x>1#P8qN5`JgsQa^^p0rGzWzeM3MI$Gvl_vuE+?2}o<YFrrI~Q{Vn-CFNGn-qt74_|RbD+>SGe--?4(BYWek5j(J!VRfHyhT*EF?!!B)?dwL4}2Qe#>66YK9l5DlRqe~^m((G;R9e*t<a"
        r"S0{R|6k_L%daokuC@@)wNZU47ibKmEKYY>uh`gqp>ZXQIafD~I{ZQClSSHWD-z$=g{~3~+O41&|L7E@E?J5PZL%J(pxOV`Zh(YTH4+c<+L8y=3wiwS+era6ON(1A(_v?1vBtY&5&lmK{LGR_~GZexA"
        r"@Vt3Hm7pC3Q<EXH`f{%!hyLWr3yB#Zxf!4+c&P>M)00R(pDVzsUQ5>W?tN_42}xJxkAUrxJ-cU|8&Gc0f$xdlGu&M7q_yL$hm#LKKE76Y1N=8uooo8C@DF$3z^*1Lv=J)KypyiP2)*sXE;V(?Z~KNi"
        r"LwSI0%_OUVAAN9P_v*tffqcm8*jZ&3O2v#F(lLp0M3m~X{~!~R49Cr~6)43wA<$7l$;mYbH~Y`sUfMl`E1nT~V)NzLuro_>M86DE!WVvAj4Vc`n%Sn#_!u0ir!L$WD2E3-<*m2>N(WFo?rXl<g|{`w"
        r"=_k_);n#m(Mii{`fOCF7y@`xBoT^*@9bXlNQ%k<=F1g)!+aSZN(Weci4euvJsa0T*R?3_B%|sO0LFp-1s6}g&=A(mmUE#1>ORR%KD!wRVt4q3k2PQuc=@(=-;&f^;x6TI#e9wRK`XPZb$nv&OaPLn="
        r"!FX?RD&Gw}vGwhOpzRHaQJkjCbEUxhrwgi|h0CD!QOU+kxF;SpusU@?w-07?J1SJ?V!%gIsqVRLEPBy?tc`3-fJBkrftU0t_%cSIpJpi@TNEM_g?`_}u=Vi<jdQPX;?caqo@puuKF#O3Wl({}uevrI"
        r"_TR!1WnGy{hkt$%EFK^~N`tnMlNVd40dOa>WL=r?9OtM>Gc1C6Al~%Dp{}tE3<!IPjBldxxAAPZm9RI4Bt`2)uC$;)UVnBb1ER2{j%?oTC_Ma!I?7*@j>M@8-#mPi@e16XUjM6)S7n6{*SO!r;?Qr0"
        r"?-<_)mQ3Bzo)#)*UC+KD{;3{S6>d1h3>U)QUuiv;u4Y5SwD2F<i#c%qrEWxVC<PXjKA3v8kkMMdiz>RS1eeXEOxQK+Q07%XwaK*?rse`^;<bbE(=)DgNrg0YWbW-^Sd4*keu)5uqF8W`yUSjCFdi>O"
        r"zwKXF@PX0E+L<Q>wRn6cYoBQt5gM=bm+qcPK+4x&Zz6h<5i*Np@NhB|g!l*S=F5R}p>@AU$4h|qB(KQ#J^%7RwPMt*ss;V}b#Dce1YjMxYvo!If{S6B)Mg(a5IIW83+PV8qL%BOV}cJ*WL`v?r&tzv"
        r"UN4vFih6?Seby(%SIcnDQttfUwQRhWpPEFR&A_c?lX3Hw2T<nzRujkW;fo*|i(NY{QC6DsxFKs4Ea$P;?Yd_KL+*WEHZ9k2BP&(lt{D*w^bZitLdj@T?YXiz9tph>(R4L>7hyJ+Q(O6;5AU3sKP5p("
        r"#6vByyl!=5VCLG*64_@B5)vgc6M2q6zg(17cP|Cr@lL3SK8lB=PA<mdZwoNUVvJJvE)w}iZ51oe+oGU9MW^aeGAfO28rr$Lpy<Oz>bqYVc+gFb%rof)gH{HId}0fc>^Z@<E_eg3F)B`@aS}}Ss~p-a"
        r"yo4om7B9CS@<AG5mvNSXL|mkoVGl_y!#5P#Z+(?v7@y!N_+8rt3T77xKP5zvAw0~~c=S3Dt<Sv-UXBKz$!2~hx_k(oZhUg<;T=5sCa-GLB^Q12>ee;LvB381_WR;fkyzTmcbBQa4_%2X5j4USaA)n1"
        r"54>;%FUsi!_brX9zJC^0?)Ps$&Wk>$>%H3z^DbeX@(M{fO9}q0-H-vYL&v}Q6Vrh9cSSdyOg3s?4fsOLwn46Co4Zddk{~FXJX1Otfx!W6SH14|;oauvZt`OxNFWtxN#z^i5EPg6Ii3X?UTMBchg_U~"
        r"E9GU8><7xbrM8Y0k#Q|WU!`%-6Bs+Z#{1ZaaNvN=Y2F!g+-J(QE;q*t!bSXqxTZ)rVSQv^vxJI~(O1sjmI{JjgZu7;en~~u#P;Q0Hg{CY;gVGzHihV?t(!LzlVD_eWWqfs1I%kCek7Qt;BljEp6V>s"
        r"_|@W6@@y3mj*l?z&eX{V=9n>##99InA6-{)$1Ip~RZ=obi@^&mzlarq73h<8e($fBNqBkQ){a}~HMC?ok@_XGaOSh){mbmB00-C@#`RJmbY(Rt?U)f%trRDxZ1;rt<XoVONC7?vb<#Rl1%|%U{B^G<"
        r"4r`00I&AHUxQ`^j!ca;^<)s|0{nc)GDYf5p$G?9*ywnrw`P&v>^r=Wh1mvT#8^=zk!x2#R@nD?G(KPs4CcSipmW-Tyb(;edF1V1-KBX0!hrhLhi`**9uy8e<Pr)$)n^wXuMEiKavaWK%`cx2huS*=$"
        r"{&z2Zrit+_N<qhGk~fhn6Z{q*akp?MqlAlk*R7sHZ0NknBd?wgM;iJg483hZOK9s^iMuyWdUA;}w`Bvrk1uUAha-y3pNaE)5(bwp{_z&qAfuN5jlHzTx`AMSNa^EjI6e)L`uw3W6;$qT{W*7niW*;4"
        r"2(?VN!07tz_nkaWIDAY@k4N+-)V4N7+E`KXs{AQ^-T@*$5;^|v<^xMOjXEXXym8p+!+b=*<1&h?)@_C#rl4iRO)crO(XcJ+_&4o0Y3T6UZ;pNMznyl%s*wIU5$3o4S{%L?h$2O@`E5tTv9TsmvGwUq"
        r"Y<uC~$el&Sd)+EW4Pzq_Thvbe(;~9dy|DdxH3F}#`J5XS%YXznpYh$lQy@I~(>e18LC7!K!m{gH845L1FY;xRAmo<(o~4;Qc*GlIyI`M%uhhS?m>oz)k<TCIi|A8fMo?3VjzEQH_8MCCYnD*{S!d(@"
        r"$SsiN%WX6J=jU6#Dqqd+W?-s-eA5GB9^`Iu9No`w3thfNm1h2kg&fyr7TV)PY}TRor{<<Ya$4BSF{VPaqaSYBOT2-}uQyB>s75$hbNVCK`!Kvfx26@ReIDD@Hk-H3Q;~!Dsgm-8E5NlnDj%X6i#g04"
        r"0t>#LDBVsscV8kJv;wy^UfLOf?`TC2aVrJj6{qLHDhmnNbb+4kMQtH+RmdlgugBttMS*;^luVQkn%8P=xCUR17Uv#Py>PTET1K^*1&quYSB1DjVaSKSUB)O7UEDhQ6TG9~d0Qu&dyp84t*%%u?+e41"
        r"b9>U?@p|E|ucwbS5~AUStYVe6r4j5}5j&jt@hbFOOC`<hwt?E4KR49uI^gp~UxwVD`RG$-b9PIj1nTV^q$iEEalI#g@)h_))#gRZa&$qG&f%<5pup6wA^OcnWF)NFb2Ys3#Jhr26Rv6pbe8YEYPJ}H"
        r"U$jj)-qqP5NlM^cNo+Y5c#HZ>R~Q4^knJnNhhQxIuiD(fK^>)O{TGHeh~WDq@z1W$mq0vzjmEI(8lE(dC{%EFM!DZX+pKP6qbTR0$Y*UbFdX=|v7;#kWtu!&vYW4fJc9-Kh(iRnNt(;1b|}FU%2R&V"
        r"IbX2vt#b$!3dNP-U@J9}9~M?x{B(d|lo+#eF1;CyaTH}gOMf?<dG@7>oInDKa)%{dQxvoqWnC`ZNP#q_V(t3FnIPj;Gjz_FNiEl$i|1F`Uoe-}3NNni0qutRPi&<X;Ncy#3&UezT+&-FkRu%CJm0>0"
        r"IYzJMI~w;qup<!qKD4D|eV9VW$gRWE%I!$F|AN12@*(uxmbmE?-wdZ`R@!v;(W`yhHu-d2vL1J5{>S)TuLqkr<X`doMZ+wMsGM9!AKDz$-Zo;~jy%=(_SuNgspXKW2X-_f{s`Smw?I3Hm2aQOq(pW="
        r"Mswm(R`VASbHt!sJ>V%ad{ry{z(T8L7Uq7w-K`UoipXl8zqi8UTa0jEF%phW2GsU=6kwHc$@+e!PS_RMH)VE^R?U89GRMBV3m<NCT6$dF4&*&Ma*SG9L80Nu&kdC!<PHj**k9ZX%+XvstK@0adOTiR"
        r"^f>n->F*=%v#MS2kez2%YoHqxSbbRgSnGk7<gT(nDS$;bDZ9TvY1GO{5w0ym%_tz*P`P!m3s!13$(%pOQ9P>Z#8r_LoGGc^2(-_^_k%-+_J?f2m$8(BohLdm@8@-5nENo;bYX=?;B!29$@|aQXODnG"
        r"V)Zq9LJO+2UEZHFx&e|s+$qDm`jMi*n3sKG0yO$+>zF+J(emNCb?Ry(q;V8K^Q(%-{{g7YYaa"
    ),
    "f": (
        r"c-kzOWpowE*Y&IGR8{xA5rVtBYj6lUxVt;S-QC?GxHI?+&fo-hhu{tgB*d?^R=xH7*ZYaZT1j_ToqhKH?XWc^BehDInKqv{&u}(*c;=l!?UNWQuDo>ZBXRH`zESWnEsQ)cCTJ&MA`HIwGFubW*}cb("
        r"3K8ZuEk3b9*fr;w_9sv_xPbLhy_1xide|E>MRbAudNtM=r{X)J4!J4T-~(SS1{Y*^V4b;_r72lqwXdnR2eLpRJwVqgF<AM~J>w%Mla>LxT5VLUM8RK}ryA;O<p}iVH_1LR3g5G?(}8FNzF@C_#iB00"
        r"_2lo+yxJ=`3<yd>f~T|V22DvHuU*BTVW=oiqs2fx)!T<PSC-<Y{4^X9O>l+48kUAOz-*<fxQ73B-r*=E^W8a_Pg);?>wG?vy$ku}ib>0zK|y`AQ7I?X--(klETVCARN$=pu~LC7N!;bGXZF)7rG<nn"
        r"NB1eVifVay2D&WeIC~XX>Pl8TP{_%`UI`D*^0;Q!72vqurne5oqPqI`pMqi8l~U@7^g2P&d^e-tY6Q=R82a8EuPx*uETi|5>lhvmdG%y=9~FglU$=x5Myafjnbnnrzao}Txblieq?wV(g86vz{8y0n"
        r"41FdgMPIttNg(Y_jcrBma22~OSta)2D$!>4cyhzN!qYXweX&LLe<`1NH?FSrNq-Z(L4>P4zB~%mX(_tOEaZBpOo5gOC4<Y8#}KZU(l#p1Antqp(BCMUwY7d~)%aC1F+~Y_CNOPfmQu^{`6MRZt3Ad8"
        r"AxIRX&%}Kk;&rQClvG^889~m91Nhh5l^K(j7MhXXH~1rO$L=Mp4n2xyu(6&<_f>h`Rf+lCJ76CCG5WB(NP`9*s+GZcp^9;Y?nJS;Qo_QZ;o>u`WMtM#@zx~7Tf+q+l1wqiu)@3m$)8qDt)wL44o*h0"
        r"U984&`U5f$?ZVCM2e4F($3@OR%5htX52~2*Fr(ke?+Qt35qy!1Aa%_TY7S)`<opqr;Ww|Z7SI>E-`iDKglCRC_aN{)(PV)@U_X42wWU%tNTit=lI$w3+zH1rmKC?Oo2l1BiaJBo1aA!*Z28s7=oXCe"
        r"d9+tbH&|w5VgzM|v+ssvc*JLFne;6|BkU2Zy=QgsYsa9jKw(#$y^3D(9wv(&7mJiSd1owTHBl<AZx<)6#6|r4T_i3W>`Kp-ajP@m#XaLth?}NP$nd~1)u`C&!ND|=F1I4J$LI_^NQ!WmggbD__{jF5"
        r"vJmt!kYSQos9n~_1RbzzvI<FuLfZ50>_}jqi#l8A$iz!pRlJ2{;NR#%@g7HctE;aO$3f0tWUM%k2gGMV7hTWO%7&)dg|)>-EYGbiON$Av=e%PbQhK}Q;O!*Y$f0^fbNJ*buZ>Xh!%^b`O%@;U`XAvT"
        r"4f$d<XP}4sjD3ZkOWPTA)7eC;2M%i?P6fIry@`4s6(c$A?zERUh~EV=u#D(Du52ejYq1;`e;mjtRikC~HVw%n4yiBW|8w^wuSkUXQU#?tS@1hCs1zE_cF1dd;hd+ZQ+BAIl$=D^m*_lk2nPS!5;T~b"
        r"?0QN<a5WTQle~-EmH9+=Usp+S|9drBQAu~B19QY>=#qF-yW#Aj7kryt@q9aNp;PUgQ%nB)H!L>Fu+eBA^stK12r&@mf6Wh@wIqM<U@xzzX8Pp`?WG)3n|QYc-Q_WC=#S&>Bjh3(W_MK|AeB@~@oA~J"
        r"0Xbv*V5`t;@O%pj-i|u6p4Jg9)|o>)r8aTT6E`U}%4zSM`t-l}OKL3~N*43Q@)S#9hc}9aDyJZyU7ZdR{bB2uDIq@Ouu}fc?l!y)+n)R~C|*oqe(xh!6}d(066<Qca0c?;tixRBA6V?ItoBuI!ffL="
        r"{V5hg{@=_!OdO<Vj5PJRQ;cHoPwf$JKu78;)cZ~v*_$$%#i3*Hubqpw6J23r-~z3UhC>_cEvYTS;qK#w8HR`ln)5SbrUp2ht4sPnA?Z9tZL6=5j?mXl$q7=<xTaF21WEsM$Mw?5!>*^b3pyieu@Cxl"
        r"?TWnRy@A)T#Gh9kuKb2(_Ix@?o^!^JhIqK<@eU6j&4;TelHP@MM<Z3@=@L|(|6+M#E!RDWBDz^losL3C4qtAKD`Dh>zLJ$kcftE@RZxs*$MTs^<lOerI=(%wr+gnx3*^;~I!&k<-$7ld5Hj0YL5GSB"
        r"P|nE4B2g3+wQ|!Yq8oJl_5y#=zIzj;Gc8l!#|_O;L2=aU>7|2@^9rgvZk9We>?hf+0qR>s$<37CS`4mEzUUsdQ_eIfc70G0RE2dhH)+qDX|!z`xWmN>I$1BG-FE8I_K9uPhe`r$a|Y3=ViK(PwPugd"
        r"7C2z#p?yR<I2~U~nX7K~)(YytAF;T^*TG>(XG=YY-BtNw_A+skb_f?BS<MBk4!R1jJd4%8l^FP-mt|SeW+)h6$lY38q~S&`so}cxgGY0n<6UW(eonpMxM{!Ck?adP0Nw1ow2SBr+XDa5S|}3oSf5A("
        r"InkEy-?-PXI;lTgIpGXhXG~Rxqe>)mT;q_fe4?5sFi~#rb>{K3S92=a2(!=8n&K=3QjU;@Rwk98Lgc(JRgF}N5^PLmx5Q^i`xq4x&DW_v@p1beyT~_^V3_5tN?JNMX<2a-xZZ{plP(!B+tM(x2$p{j"
        r"b<cr+$sF7YWg?4>UQ8iP5|^k`m0YBYvyIjj`(TD|AzO@Y!)U85EiPul!j!{oyS)1uN<lFXdOJ}t64!k<E;LdZq)zdvL6_ytWk|WGCEyZdwz-*&Mdu)2Vp;bIae!_$0&1d@kMi{8th}-x)=RAq7j59_"
        r"@3!tp-jGG6%?$F2zu0=;L|0w@j(#xy0q%FHy_I9|)3{7Oi%~EjS*Smq;<T$jTKmaM(Cd1C^_>$#MjAcffpLH~L%m?7b%WFw#h~QxUrIA|N?^JB6#t9mNt_$J0c~e%d>+>tE@;E}IIRT~A-U~ttP9!!"
        r"JJL6*Lb(eCOq-TM6W~T_Hgu5s%txx_V0u42%vD!Zl+zxhra6zu)}&~*OgRkC9iXE`J(%HtL-(TIz^!Yfi^vBlN%DUz)j!PDnct@)QqQ}uh$Q+`=2HY;L-!_6RXxfzC~RG%Nn#ir^Q~t&m06%0W9TE%"
        r"1PUe8aCH?CG{qRGCOc1v<E^bd=D)}*JxGmpc9V)}COwZv!AbizX)B6AW4!|{gsQ+?YZ<94C_Ik7OIHM$WW8wW8seQ6yhgqJbFF%oPOz)FVwDqQb7JP8&E$uCURABV(wemVJynTRH5=RyoZ9R}%G01%"
        r"Vl;cH=W_k$+@Z+{Lt!0xBr3DBQe{uQJ=C3w1B30q=^U{cdM3SwO{9a_LS2V4lLMYET4|i0bkr}hRwxD*q?{Mc*<5_W*-L*oQ;8oZrH@by$nVUfkzy58*K@O>Xd`5?^3$fG2b6!iCa4wl5*JidYLScq"
        r"u3BVu;w`ld&O{uk$wguvbn+fyA<8AVCp9@tjDQ!ZYgj5e3p15&(y49x8Z5-a-o`?VM)mc<WkpT3TKwzKP0Dh$vae~-2fl~ZiyuT|$RcN|Y9WmjNsHHVLwPdD{Ew|e7a=LWfHIoRwNGgZpGGUCS8$&f"
        r"f7648S50wp(veA5<oWiBRdlP|q2B(bth%xr_So5^4w^yPKkbwxRv}PCD!LTglo}b7E^4x6zDQRi{*-o1KZIT6yj6r{Mq8nZKft;v`{1K-f_@c);aAEDv7JVlPt;%1KMwh}YhQRa`bcl8espe=m!3jW"
        r"Z&Mvcdy1xz*;qyEp?0vwIxe-I8{&Vo#Jkk)0UY##&tx4Fs)T$&KUsutp!*oF%vz?MgNCGr9mVFL6VNj)pti%`Aj}MBZP8*_kQ#xm)3R2ARC*Y7(ppRHHKQ$z`BLd0h>@7g&MW62BhO4HNNv9GS@fn%"
        r"ru_DE(n}PDMajn`4czfBaCPHvXkyBD_d~&Hv@gunknf~dl9#Cn-+~O*ZR(M;>fk%TN-Faq-k3pOi59TW(^=G~NmA#3oTuc9w~_XgCy+OKsNC|sWZ?hT`3d``)OleD);rT;C>$1A%m1hIb6+mwf7Led"
        r"i;rWsjCJY(vM(t&=|FNjTV?7Whqa#jYBT%<R+^YapfTW2+>YK+#WvJXo{4_+RCY}emFOX(hsvEBWOZs5d=Gx`0(61os`Y^s8iV>kq<x9>71_Z~?I54@*}6#`xv@X|3t3TRJd`tg(x;*pkhC454b6@%"
        r"=OO9I&%g})(rcrsFw(h4dWb?W()f#(MWx`RHC4L5fww0A!M`Chu7gIyTC*GN2km_wB>kV1-!V+&1jE0WE<{x!lf8s=5*FT^_OGPzCeTD_D==(!N<cBZCF((*3D6<5@}HVn2lG<Fn=N1m18v;7a0R;H"
        r"+x4*eg1T1tqk_lS$?9YCB3W$z%Vvpkq|%$T%w^F*cjcr?VU?T@uCwXc+)4Na`R&KrDl~yCh$kUGob_r0-zWEUJA*phpH*FsvXiyu2U<ZqhUbq9lWieKQif)3#w!QaPramM2%eHyAyX*d>CT??iM^!D"
        r"%!RHC%6C#U{zlMRQiV1N{L%(0d&&2N50cy;>A!>a*bCI>2^B*(@jq%2e~q9Wb}98q+9|xBG~<2QOo7Ri^ncZMN;p|=DXf=x0b{?1E34ewQ%+<U;LLJW3|tdeT_ck}hBk0=xNiFn!Ao*Yf2M9gUC5`@"
        r"{I2eJ0%;xSul7MDNW;{*e65=1Kj=PWe`jS<lY?G5s=CjY-@V`7$_59*lzcK@@6iU5NIUuGvDWB0Y%r(O(vn#6y<D4NiMXd-R%Q{^AL;tw#L@lYKgjswMd)YrSZ$MT2Myy@)mLdpwK<Yadh5R=wf+L0"
        r"9P47@Jay}}v};a#TEW*+=H@}DV^yc!<*xU6*O7d1#d_O@_7cUkO5cZPtckB{X4;UD!s3EjFENb<(<@eSZMagO%u5V%|A9s1y1qv(s05KY$v@C?*2~hhbje)3Q!dGLO{8D+iP{gRFWr>7S^CpSewgl&"
        r"UYYKB$l55;P{8g;=Zhh5H2#coM{Vvs8nlEv?Bt)3Arnv;HJc|mXb?ZiDtJpmZ9>f3Y$AFF#PdzXI05$QgIE)E2%Pkl;wqhQ<kLPnHRu*kURNydOsnf>)fX}$Kl!pNCt#~xN_uiv=n{BJ`=b$1)run>"
        r"L{%8|p-bp-@mj^6%RxJxMk?bf>1ecPN#Y80PMqZ)#7nZVfk#>m=Nc{G?1N5LVOmiPfH|M%;|s0|zK0=QctLHM?>;)N?N9dxm**GN!l_fq1=7gwsGgO?KPV+h_TUC&zwwn#mxNL%Ns%<y$DHlz=Y+5>"
        r"DRqMUyfZ7Pn_7409!*IPleFHCFQlWzGPvVi!&1;G$Y58cokTxq@n;fxuU_>o2)gFvRI{1GL=$zpC)s`2dBO(!8{jbVKytn*{)J86ifRkx7EG6%|61ljo3!7&3VW-c(YiQ?Xg<#cS9^Yk?g=!}Iyj?g"
        r"yTBvK_`B?!QfuAdK;RrLA@8WUWc+fX8vKc0>x$$brN2ypt-kK6M|w$HQ33}4NX6IH_(0{L9AX~R{cV&qHr6-aoyaRl)@nogkjwUcb{<`V<*9#ZXK*@HF?+GOXcaU}If(AlS5~r`pKJ6`TBK{IXiWDS"
        r"v(!xdDJh+v9p8cdyeM5Mop`)2KjUaD46r|vagv@kC3{d0RyZ)sHJ4wZrBd&>P4R=;zGQ7MpGRx^!sYM&Wj&xSGz|Ltj<cr99B`zo$BDlnqi2~YPn$|62;vur<t?T8_$v}-q%egqBa{4}q^GCYw@4q6"
        r"A4=<8XdP4$_F9WbOCfNdn2pLs_dZdS_j3KRUy?^UXsXhf6#5+;@`FdHeF9b8Y4&nf!?t8Q+eLeet?(}Cq`0JUXQWe5OYrv49HkT)q(`%o=quDo%o!BMm$7yJ0j?ywAX^)#EXm{mP%B(2Y#1#5R1HsX"
        r"FHo}aA6i%63N*sCnkPHcv^nXc$z5{A+@roh1xeGC%B~N%Gg+aRRd=8?D3sD&gsbs-sw>#(#qwE`_;!{fFv6udIoTlJ5y?j*ow>B1SOU|1qu2>_1Qu9TX)~#<GjXfXb8U`T<p?#mF;Y~}J~<N|*<=HU"
        r"aV>J+_>WaZZ(yqDhPqElfhfHf3zeDuK5d=kmUn?(@(o$oMO)#O*iC<uMx1wajDAZ}cDU4T1L-Vt121S{GzEm|ld5V2xxZx$&LBX2haN$9zh6Z>i{!RO@GZR)+Q!y;v$}`#qAbYUN4=?BkU15g`O#!p"
        r"mU=<6d2V`5@1`cn3|r&hN&BL<lC96nJjw~NKUd<nYES>zAWQnjm_SA)tJ>Fl-~EF3W7E=-p)NUMonfb?+6Sg()aKz2u-$0GW~2GAEiD}Fpq6=0&A|QSq~z+Zq6DpO^ic`FPU?6MD?8z>W085XBMtMv"
        r"pjS`_!1j4ETx5bgi5ZoX4Eq)L0v^Vun3+*k=6L72hVU2ktFJG90O!nfT1Kka^nPOFl*O>p*he+g8bZBeWzr`Z-BpF(Af~sn_JhACuXUvA&U#WT@ErAn<1*<7%A{|oH>1^2ahPY#k^5(0cj9ajtiIrv"
        r"opr1XKM5a<YxKDo2icQXxyJB=)CpwMhB>Y1aHlUUwr-Mexw9SOMkqD3drBFeMJ=c2MibTMB9z}`=RM`2IKg&L)(q{2qv>1JKgt8hY$BFd&MZA;v#7)hn#;7s&Mf-Sy2nq`(RwazuG5&#_l;7Hz-5QZ"
        r"?%DuW%f7J^^#z~oI?Y7^7?4;A6<3R(*Unt_%xozRvHkp}Q;$sye39;y#kxwriIH&9w~4uxxsYN^q}S!nuTB5KuhEi54sEvc7cJrR;eBat*<YtQS!h*#pS;KY_Fd9QQeJDlBh4szWTv%(R1zv=O**EH"
        r";yop|R)f<1mn?)&BJG41(}cImVb)SV;(E)YX*FXj3T89?`CaGvOnNpwJA8qWb`otTZ+o#PtNK-00xQgov^c5-N7Krns&teUu9oGyND;fYcu1}ruUTO}n%weERYrku&XDOM7_tVYOBN~#4eW_zkVwLf"
        r"QVyfH^m^c+HlMepORVQ&ERFWp)J97E4)VX1v^m%6NmE26=;N14R~kcqGdq1IGD9x!WbvL%FkiC*d@On7+pVVaC1jAXfMw@R$gsc}R0ERj>C&e>I9f-NJuy7A8j)7wHP$cR4LMHs^GrbnJVMzOv`N(9"
        r"nca_)<7vDV<w{iEk#~O<2JI)Iw1>V_>#U3;5901<HhpFHRV!NYe24l@d1k+4<5G`Ft@mIXMF94Am&x{>jZ~C0GFYZd>i2MW546q+b#*rGiNdaboI%cfE!uyHBp9pI)u=Kl>e;VV#C3@g(50e0a3is="
        r"ItahDcd=uR;~ZtN;<a6m74wIZBzrGyBlbX;URM&%QAjrHNdFrJ^<$z!Eu|d4;Zi*_gI02dw{qdMo-`lbYPQtEmEPn?Vk!43*h9kfr>X~)CY6#GiSz0Vh_f%TY~}(Us(wV@?Qv|4m*LXnwsVD!5C@^E"
        r"_a#e0FJQYhhPD@T;B;(xcU`f-S)k?9J8A2kp-x4uTL8fT($)x3dm{rnrdQXJm8>L}ewtO0zZsf7pMPO>l;3tU*4a*TMzYf)&JJb!^cU!XB${^8?<N8Xn6v^~2JvP_T26EX8WZBK>K_rhQ{>e&|1dmH"
        r"YwY<H94-c{r<00M-L9)`RqB!}Iw8Z!KBJeKUHJuD|7>S#ZLb!_qo~XNC2rC!Msdw{%F&f6Wk`%TOwWrI@Y8peO;8TW)?Jb=6)mA^!X|ZxuW`_Bewn41BheG)ct*L$@{TOnSC**OMm9nEvh7{0{!nf}"
        r"aU&ZGM{{6Y>Jd7@OjNy2R$7Dycz$|B@2CED9+P<QL75sE=y;i+@%nb@x2>ge&yvm}2R!+<QoHJ#99&#fQvdTUS5BxCJ=cN^{*eWx9wjr#L93kVptsN?<+hd)!sMOaV7KIy^QVnNpJlhpu4%j=^_eq7"
        r"Z(7CpM|GS8($8ZkSD-X6OjpT98R^T(JZK~ovcHfCGXLNH`AY${t#7e=8Sg6FRV}obHTM$tD4vVG_wB^rVTf5$YHkq}^Ojcs&$a6qA7~LY00w)<i{|vHF<mvB81luA<>}<SURbutgQQmAqwJ3R?R#Xf"
        r"$Ok_I{b)l}2_{=>NPD3`LX6^WM%MGP+LC}vS+0en=6trgAoVrr>P%MSked`W4P245l}&vPx-4lnv+Aa^9F?`UD~T#>o-)DNP8X%+CzE79Un~~GME@d|Q`rlv?5vU$T0rxJ`)XF@vy;m9TGIqpFY&9+"
        r"ayG&rO!ivE7)3iE+;6bP$^m#~oR$rB2((Qu&YI(~&N5n#50m<!XoORjhWd}dU`M5`<TJAxt7W%q56i8Sq>9K3ixTtT#=N7NBT!r$BsoS=qx_9X9($u~2B%=GQ5F9L#jM8aqor^n<(%lqOg!INN9$Q1"
        r"_%nJ5&2YNW;=awwdGJdg9w?eYiqD`&B`IdMUy#<KIK(ARQZu6%nMX6stZW;<;dEsG1QL|HfUJ9xz(zw)-(i+rSp?sVIrOe*1FzD*@|(1-GR<j5)9v1TFnuE?IXUQ9eXs1r`|R7Kp(p}5C5vT7)uifH"
        r"l8QouD<8R<ppOh{Db}#(`Xc2mtL<;(=3Hg7Q)ZAmP7;en*I>2z75{*jW=*z0X4sO%pETCC)#_ZOr|f5<EUj#|QH${7BqjANoD>!4K6z)Mft;+k(jPw9*T^*K#E{&ch3ZXQQG74$V`FrRPVsNk#!El%"
        r"?vwdtU!a*#PZ;VnPzFP5vo-xL%EIx~QZ&0&NzKFelM$SX<D|cFo@L~NNFUz_I4;v-n0)dwBb?Slx#6QVP^Ni2p7A@G)zn>XKaZzP^^d4Ai||i#z2pbzXkP%9+WBPn83S*PVt6OaG4If(s2RLUYfg7t"
        r"&DC=JFgavR6radD;}0vsr;;Jwy|T4e=h0-2$O!ZOo9IQU=l=Fw`R+9QKIIhpM)w8IX^VJQ8ex4BGw6PQYi%qqLZkfOlm#%>>QB9*GGy{sVcC>s(8bIzdqh?k<eenmkcs9CmXD7iH61TsN`@KpWiI_i"
        r"_5@DLBu=p>$y`dsYjj2CCx+)%1F4NyxWosJ=c^n2<K5-N0(LeXNsjQT`IKtpj8PGKl8i=W^*@vV%AYZ6Nm9fa!G_r9_(o=;d=9V;o_u6A-$AE|wXj?6P8>Q6mQ{v!kezN-@&L4x&NNr38D*Q88)!;4"
        r"nHOX;d<8S@!^#)<qSukEx)a(YA7KpVkz1MS<l&iEjL7MnqmKVNSa!JFnEr5CkEZ2hZ>Vm4mNXF#-xG=}16g^0A<5pc)Cx=^Z_EPfKPVQ0j0HG5iPtZ&Y3L&S?H`59I0}ojPLaN-gmXu-*DdJiRHi*e"
        r"56JA#z*eE@u+K^(O+*b?`}?RiT9lz9jogy*o|58vKa7dX?92+uCO*WPtXu`Jt}!7NKx+Cs;!;XDx9C0F14l&>XALc5?3Wwb)b^4FqAolOET!2{8>nbqA{8WYjrr12s~GSF)et|}R(-HiTK(*eai{QJ"
        r"Y;oFHa@6K59o>K(=5x6lndCd8&}>+g{EWJ7k6K9XM!;Srx%Y(8L3XjTWN-QvNaWe+77+o%ofOHuW9(C8ya<Bze{QoUe$~C12eXS-5tN5@@wIo2=VvMLzmd*q&{|Tj)S0eKgNMd)NxSu6cv?Mr((JB="
        r"@++h*_wu_Whit{bXOTF$8N;2+WR%p{2%{FQkMhD9Yb5C?5^?q4ZPlCp<MIs6SZ4h_+Rwn3$Ni8KHqX!DwAGBQMl;}#Q4Jr2??#&J_njdzy(OhqcQr5nkJwgo@smt61k219lkfhKaKX7iW{6No^3S2$"
        r"QEA9&&mxf`1rJPa$ENznyOv5uJZU;2j;`=w$<j;dLw{ks6=KbOG?&~v-D;)umb=)CTB0QQyn{p<$!l`C<I6}DCzkIe1&w3O#ru*pxf3<vqCJlckQBO5chgdc!cnWW-1+x-T5M)GOj{a;dPgLZx}Gk?"
        r"w0Fxkat8WaRqzX#VQQ=rng~r3hp}(4MS8Je3x0-r&}ye9z2tcacV$XW6s=%|b4{{qPy33zv7AscJq3-FH1DSmc>oFoUcv+GK24KUHN?rLOok$6e|lSLXL!nUO7IG&A#KXX@zyk5EOrFB>z@fdWyfzV"
        r"({`lMjOIaQ<rmK&RfUaRsbiHd<dhC-EisFH2qXcrF{^;a!!GlrvJIM<C#YMh@o#@Cyv?aag;kCWK^tWv#RR6qPUjBkDU)c8Jyza|%U({J365uZHI$tg<}P}iKa?F{6NFn+WezlfUUrIf*D_``dP#Pd"
        r"<(?iStFplfqUD?w@Ib6_K9fKCa?~7-*=tE-L1BrWlQNVI_E^1S;w9joKQ!58v%6g)fwnY%qJr$ZzntqCpG6y`2a~=|S(ywIq=Jg!)sQCNUsH1RndBjKxZPi^%TJPK&KmKQlro>O@;s6h@~i?7&&e9u"
        r"#g02qQ7Op_<H$(y8#hl*qvQ4SS`=?jkJ>*)Kg#|2v`O4W3;NeWWjm5`Q3bX;S(Q4l&Q$43;exek38b|3k(J`($Q-VS>13NRLh^n!Qo!FBb~|&(P)YZXc?D$RfE6xV%p+VZu`!#c=as22p8jo&Ll@~U"
        r"|6c7sUV}c8xgTk7p*7?QQq03jFSum3qFGRONJvj7qpWwV1|Lc~*lopnl4>ks<#=7$E*rrYXPRV^Klq$I4>4$OHzfVVQ~WA*Ee+P|YD;-$deFKls?b7#kLo1;gZ$8Yzz!=f{V7u=%1%W^V6*v!+?U!O"
        r"=-o#)n#*JpZAeDST<Au28}(!s<t4@R?Q$j_yE*ACVz5ttKysp3oM`2g3cG}tJUv3UnI&Aql{@5|FC)o9*9F#Td6i{kkuQn_^CoPN&|$inPbo>JS$}8~@c@>mUnRD_MIDI#A|1^zJb-KoR8T9U9OP;s"
        r"I}z3e*&xnAnq3J!g6-yLnoFieudfY4%8Q+9g7>acQVa5o4z_qLHOdYl^8*8+1*v5eRzIQlFf47W=5<EX73Ml|nuZwpwO>vJI>(v-MXiF$4k%+6q?09O?@a8d7W8@ClleAw*{F%`GSkz~-IaG@{{}LU"
        r"p=Km&fsQ~2>%3&_Tt)^~04<QcdJR2kyj8zDVf4HGk(Z&9^@-|R=M(7?*dSHR<?YvpR!&RlvpuY6(o*_)t)xA;8Chj~XMNFU_-wwAe3@v~r;Wr22=e77$IWK!w>S^atSZVg7;1RsX0L?{{);e2_JK-b"
        r"5cF}fO8%*0{UQZKLl}{iTY1K|`&zhP@f=L(bMa?rX;xv8G6$jq3q=jO%^0q_`5m&xj6;K@r`#vQ<<6E%YVI1xkJGHySMiGG^*`6T^NDn#-3Kbz6_g2((;PtGi`tMky`G9?a#VJH@h2pU5z8!RAu+5R"
        r"u*Rt<+woy*DrqWoeD7B@d1%g2kD$EdnZ6mfBggeHbv#Oj<9>y7bmr2wvfC(j6gmb|t?IOf7!3J5HOV()AIpZ`z(8w~k_>0{RxDMVfM0<tP|~g`&pTXtR|Yf-4AUg}MRUmN`NBuC4Eif{pEVX2c_DV$"
        r"-T=RhIyf4B8=<V5<kvpwyVMZ=mHe@qi7?vHsHp<~m*`e87+@bljUbb~TlzNzEqNl#g(mWk^tqWN6t;)=lw3GkKLtMX3eAXmL00=OWvpcMakAIff;pbNR5h!s!Z}VFI3Hx*1@v!Bcjl6EdIz{_?~@zh"
        r"mb+eBa^PlbIB71D@s-qf%17`RIar8H`N7sqG!9-{??^3C5q^4KgU5VFUx?XI&$iG8cy6qsr$tZb5SR~(WJ3xU)nTgxs44Wb_K_m8p%qG>g<Nc_IKXF0P2W@I%Z*(^bE4`HrMD8#$XVk(%fTm*9oBkO"
        r"93t$olHUH{y8a2g9o=MI5#y-M`|!N<pj{r;%Xc<_QDz9eC&J)q`UjSkPbQ<BIKGPXFqW|p-jdX`)9`I4@BjWHQD6Fd49*eL*tJ`^MN$J5NPs*>*_HlevacDNCDNh0-Bbx9S?o)+oj3{=0|QYhg6wpq"
        r"DgjXlB|=O8c3Ma5gHAkLw#Fp01}!MYKuo-wUc@G9NBRdU!CLZBTt)fGPk(W;)j31Eiv7^Qx`&>^3Tp_hC+}*Er#l&ls-tvxY@Ss@$yXjGonfy25VF~Aq*qLaOioU;0)ClcG@s}Kmtq~oQH!BaVY3l|"
        r"B~XJ{MjHEouELnWT@gjsD~{u$>x`z#N;qx{GD}p2>7JE*IO}IsM>E+LK0s2@V{cQ|3T=ib_TRGUEi#_btg?j;)%}j2ROd+?Q5X8-oFv`-iE_g#!$#g3)q?HTCdmdWG)T;jW!kWV{%Kkp@t)6PEqyJ>"
        r"N9z&0jZVXJ{RI96$Bam}7A=EIX(y=*TwIVw)?iVc-a}mG_ebAe$jNOoUuMsJ>jmlpW$nxV`+MabuSZPh8CiX^DVxFj^VjrW{RW&fV`&LARBq@PWiD(sw#iP}3_f{E(>jXjTq4-{$X}BWBHdX{y6Iiv"
        r"tbIgkB@_lal~Dm$Z%vSXm5%4dzr?jkIrADDg6>0ilcVD>*e*s}OHxOk8q6!_T+*qmoP|rqZF)=I{V`u|T32+39XyX@m@(FEQdE?Iik=O)8;XYIMlPHRu|{K725p2e{~dVX6s4U+X9!qPXexNDA0$Gu"
        r"`WoMB_-=lb+%OB6&6Fs(XRN0eL@(GEm;(##cajLIz-YM}O(4?REq5au{E6?V++ZV6EZ1pg{Um+`pUj+WlyrnPfpelb9jxS%J`iGNP`b-0o+jf&2>jz)$hXn)cDy)3vxz~xIW25a)Cs0KWhE2#Gi%eg"
        r"q9_#8Gt2fjk_TkJ%z`vY4=4Tqkb&~HuJfugl|NfONedB&t(3y}3;#sd=zrKr5iOs5(O81}qQQ{e1iTj3nn!6hNzN4lcX1JZh}^aMi+AJ<$|XBqcmG%@#7~o{A{c7ghfx{n)sv-9CE<zwPG}16K)YLY"
        r"sgDoj1?UldCQP^5(RkTU``Dl~fFV-rkLCA#^1LOrlx(uiHI|OOjQkd%yeV0rSAswGXwpqSZM%~Xas0}vEq(h1&iAXO+5k<JN}NG*EBkQvfPgJ_e_BFpki>ov&)_Q|3+jg}dy<rqq=hkv9Tk~L18WjK"
        r"jw{&~tU^<8YG4pL2}`ZaRFf%|$*!hM!+o4ykRY1lYKg(xZDEiu#&Ucg+MBu97}>}=>N7=F>PH#)0rJWGAZIw)-bqFX1)h6`NXJN~_jo!?v<jl$P{nDl3;|U#Zknh7yYygwjP&4t_<3Rog^wkE|6xh{"
        r"!ElmSL0RCooJ4E!6HiMWrzDV#GJ~p%#WGdXl@VwNG&O~?1`11euP<{Tx84Hh;s;3{J0lr|!uT{Y*F5hWAQJ?EmG*ME1x4)<q_3Q7xDTU@#4$J1fA}2;GnT+Q1k!WM+r^buklCzCV?{2gU}RN7`ApKp"
        r"83)e=<DJN3y#m~p9^6yj`)+yf4!&eXNTs~MC@F|dmmU~v9+!=vmi<N&ZyCsI_jIDjY{`>3{Bd#*YQR4{6xD}9sHB|jI-j8&l78Po-b8O`XZFIa<c%!1`=eH{8r75xSJpTz8Lorff%KBR><RRSno3of"
        r"8e1JhHXBnElgwW?Ii3Zfy5zbMhF3tqTrWFvHOQjR7OzPfD$GX_Y~7SCYNtJh43RV}d{t>)F$wD0no<k4m<oL;{cN@2<?{(aS$PDxZ<jz8_DQO3DIVkX=}}5Ga@EMjmWc20x9L~Pp{k%+8<ie#!)zp7"
        r"G8?=K)W&6{Mtj&FV61%SUu3P>8jq1lb={sS$+flJK%U?!9_4R>)=Q#KAV{=>-u8L)QDlI<_77B8Hk9||x@2lc&!rUN&B++2DSQ&Scv13I&kiYeGpY91_=b}i#o+`ihs>_axcrMYK|vz7I$3(&HvMna"
        r"i?Wjb{sXkA(pH}LKBQWGX+JR@2BjpbaZXD*$%#<{utp!pilehoPj5+Hh#xrCsU@8%pXDRfL<4vddpIbIxWk^wX+HBGk!?6uPOvzf@zh7X*%j|~*HoTHW30W(Mwo2eqWMra*=qxmzT@-|l{=fsBD*Cj"
        r"4;!qdq_c4FptR!bq~z?Ld?_Rvi|JE&@=p3I_#>k5UZ)nUveuF6QXxCidTWy<bAFb}+vH!va?7-CFFxR7zm{q7d<xZ_WSAoNwLgl21A$Fs7J7plIRoIE^;ou#f)JXvjWv;^aMtOlY=*JMC7LYy!a@0_"
        r"8)64`^W0M3L#(L(y(_!_CBI8Mp~ip%A6a2Jx#4mvCV35UlwRS}cw5@uuA#Jm0%kZ(m3=Cc>E%mES7Qmw$(xW^yNuMwL#vK#vrqB;v<>tYzX79pCum}pp;tvAxUa8<H)14y<Ybi7?jq^vCthyO;2+3i"
        r"k%m+KwOMJNQ=aZ3Zu6#H&_nTqIr>$YN=6#P)Kuhybl(M;;x%RB*Oo~%Rg&XS(F2a9u2Rc$g|=|6C@;Znlwvv28fc-HCh6i1zT(uCgg4N7Am3ITzW)BI>|yPE+g%Af7wcy2#&6Lt=&ZlT1xRt@CEJ58"
        r"LAXB?)RG&UM6MtmKQ{BhXqj6_tlMaYOs{m(MJ7_;^i84w9cE-!v+^4x51)<7%AD(CEmBTEK_gYFe*$;{WtFe^ww(yK#UbpodnheLIcV<`k~G#!a$XI&$@OAWlsU2k6&0)4u0Ss!<PUm+*1@yDTk#iN"
        r"q7>ja$w{NGG7#R`_sBw#8FqN<qulHqpT|$q`_@`z3Vbk@(@dxi#28FmCZW=8$C7DwYm`H_i@|a`e&I<exkV(a6rkE5;o*7N4kHR*LW`x7t;QDsWO^<^ec@6d4VUH@$y{riNF%pU0lt*1HEg_Gey3?Y"
        r"MwMhzEtamCh6ni=+RXo>8%-bG#%J?6w2Qq56-5o<yVXbO27ipMlt_naY}8Ql^68|6<L6Q2yU5Dhk$<gj$`I+3^PMV4;5$|$xeYIH#h=kydDKGo<9~4yB%#4*KD6*N+DrL@eWpMo;iUaYrer>t>IL?J"
        r"TaeW$p^S%cvp0PrYQg~h7ErVR4|YmO9=;{1rjGF8dZ|U}ufR-oytqW>Io;885Hd^-L1k24W`9TjbsUR#TD{3(bQu3@KF7mkW2$Ozm3LX+UQId)j&u9+%YORDJRtS|2wFO~&{t7U`j&$_Lp`&+B%wkO"
        r"A1JSE$HknL@LmkZ%k0i_&JNz}WJIBG$!afk_YH56%o54QA<hrdiTYOj4|vdU)Etfn?u$6mTd65$R?rMms>{Z`fJ~Q-;+8)k`qAQIE@#wh6;tZK-{PZSu*nD&lSmF!oL3~P?HW>{Zo88F*8BKXy3SY8"
        r"czqYUBHqeft#0>`6X|4nl#vjDs-pZ*-E1g*-)~J6JIE<igV!f-jGK6_d|Mycn1W$}-9o1GbNt=k8?EOV=sJtZte?%lkR0}7lqflBp*(p(>Gq$=GpPeZuclPtwa5TR@b)BGl;K&(DXXJ0KtAKN)cJSJ"
        r"t<0o@_z$=LPF!QfR(jezigoCMrb)jq9(X|#&<Bj{N3yXtvmcP|^8R<EZDnKmU^3I`qpXHDB2{#RO?nLckiPiADJmUwleLi4ma{39vXE{M{8qp795frBfYyTF$c`_=J<${mhknLy{LyMg`k-T2I0IxS"
        r"pJvaLlMPrKNgGKZ;hwXS7}}dPSr;Bog86hrP){&qA0G=9#7|KNs_Rraj<Y#?;F6euvpbdKTvb>vduk5p&Vxx!nPW@-98hD#c{0WrgLi>s9?2W~^|j&!@u2d2C`mM5qoR;OnIOL7Wbc0ZonM1ub|a-B"
        r"OcrS}>kR|M3?f89UY$hS)sPo^t%}lN?%?a`M~JQe$6AY)WW60JC%Mv$SBAlFQCAYn4zmWA&C~uR-&vm5BX8^((y33{OA&&0c7#my`#8q;85&w0=pDWZ=GvR&`Lf9k&ZCrq&f=Fa@NgrGQjRwwkxm<U"
        r"D~ic13RsnuLE;I%<P<<(WSVA?PJR~m|2<KCDYlY$GZ^oMxu_Uw0c8V|$S-sNzqZcE_7kLZ7XjSMyN$;2%h24xN*h=!Zit+4PG1jx5sBA1xlj;%v|5n5;v=4$zJ^pZ*0VOED!JqolY8JX*DIsJ5g3(#"
        r"`o?Ko-8Nwmnu-5$`U?wRv4_iVUxnI;&$yxQ9kjGs(g%D!6yPuA{;jh=qi`52E=Zn>&_k6uxTDNJnWs3~4p&-=SRCz8<ijtmvQjq>@vWpiEGx=DUKk1<3d>PBN%lkabz&PyLG^eI5^UX&yWmpBibr^^"
        r"AJKB6y(D!|^1xp4RPxqqBS^F&8mi2L$sL(_UvO#ES)9UGylz6xw{(NJ0ITi)dunxSg-oj;6odk}wb`84CUfiyl7#B<%;c>-MLffw?P(|;uSSE#8C)VT3VvD_NSG)On)6k*vRn2SL}0GCD+#BQS(oP^"
        r"E1c5sT~y;9NS8|OFInfUlMOw<S?qM^Aok+jF(rfMi}$RqGn#BcaVQNM`Pa}MN?BNM{{yp>exeh6PuZqs;vsaS%*z*0K;)L2(^W4*zKL6y$j06s3ZUw;4P8&z!^Zelxi0cNtSx_mVqvEKlf4kz(M9NL"
        r"RDxhDhHOP?xEdcKI=~C-1eyf*P<v4kI;54O9gU)@;XEflczM~TyI3`-;6d^yN*JH<9jV)MG85PErn1>|cJj!s<P%jT^A$;5L$6BjpUj`(InwPKc$>4syfpDzOQb%!iHvg6$UF%Onv8eZf1xlaiMom}"
        r"xV>*`;Fa1?m?Y9ZE`5HiF%};ITg;X||J;0yPe~`(hqmK$_9FSzQj#!>!7VgKW@8y&Q?k>Hr>nRLxtt=XHvF-=EA60$0F)2*n5%ImXQteb-nfV}SpNJ<r>yi`1$C6_*pc#uzUFbzgAaxk;=WAx#riSH"
        r"-;?pbP97+WYKcVr-PcYpul5w{i0urM&1eM8f%2ojB*Q<)F;+FQ3~j<koIxTChS&?FyPZaD<>X8H2%*+edVybr%KW{k3Ipt#lE$t|%CBUs!Bw2;@Iv&(3U4O7c)z0|D)X;~c!!JWV<lr5xR%obcNACg"
        r"+dwO$BReP%IcHad17;Cg3>8NiAl)u)|A8np1mCb{im!N$y#d+yG#V;y;_88waNLR`Otb*({FZLH)lQSGYo>TCx2dh!ACGhDLYxT4g`9rUt8O^C(QE8R?Zm%$&zDZFM&czstJFeeNaess@*e%fsxu0x"
        r"(pjo1I`uVc&exDLPAIJ|dcrFGtGwNvI3q7C`$=Yb1_r9Pejr@Cz+2H-_@-gg<Kj8=upe8UNPBb+Z*xk(c>5|WKrJM*mQ6oR!pw=R67NIq^C?n?cSugzsA?GJF?0TbQ(_^W$D2rPEp^I5qNpbCtD@&A"
        r"8HbudHoh5;lcc}WdzC)oFJ<;e$&RUuOpwK#4FS;|KexlBbL2%`#9drI@LG>yRm4D&OLmZ{vZ=lijirtTJI(Ak=~iQKq#cJ(+l!C_i%_I^fTtOStdaB-KLX_(H_9b5uA}THi88yknd5PPr>&e}BV5}V"
        r"D4pOxCqMd%b<t6r!{1Z3&`<mloKlv{iAL)yAw>+r*BuuWM770x92Tf$EMpBsWzs|urk{A^y_!}7I~BU4skpdf;CuEYc|WbB*HWXI)tuho8=!)+&JL9tx{Ny+GjS)`+#iTGI8-X=C%)!*u`O!KZ{DD{"
        r"h9^?zb)1?~KgaQFJ*#=2E)%EVnVkumSm%j?G?`OB>=pLE5Q$ph0ro@u$L<0P(Liw$uQubXQzTfF2E$I4oBm0v=C*i+FW9S{BJf!h!_}l_&dDs#jPA-kYA<%-Hz^a~jPaYEhFDvL2>U5qk~;j2$J@Vg"
        r"l#>_o;4QvFw6NTp>~PFl3nx&2xqZt`7i_T^nIZ1TJ@Z*lq|bY?CRK43Z}nd!4*q8KkhjoVT)?(<4Zm?dVXxBS=K{^oN7EQ3UL=4Mm`>K9t2hc>LOt>Iw2`tabtG?`Tco6@40()0vL(&JrFdzu<d;A3"
        r"tt5SAXU@l`;j!|rviT;_%ls(Jv3ttak}ga<!E7(j*bs+07>HEODSRTmjnvi#IHQagS8!#cH@p@taSWme@Ex-pJd~`|$ti|AiS5|`dzzZWUywV>T`?af=-Ej}v=$#lb5S)sIX#h%<d`Hoqa=AaxS=r("
        r"u80BBeKqiiFg!Jol~jdTrwbk`-#XTpjmGfNaLmq5dW-9Lp;=yTSvg$M`61`rS?s}I(zDZ7d>kB<-?bn2HX6yP*OA}Fg<o;ZjIaoIc5+Gutige+lR{5uJCs&R5bNsw$r|8jdB$G26ub#+VN|pxD+1R@"
        r"K6vDWkj9b;ekJ{-6`_ah`=q4u3~zN#z%)ECK7m!ENYsaT+`uzbox$Ierq+GhR@{Q+Mk!JlUB<cW>(Claz>DHLxjKr^G+M8!mPeCFv>r=L+3wex!$>Y=3(n~|$-2o_q1m-)0WlMbnUCR{Sc}ivBOzGo"
        r"F)eXBd%`=BZ^~BD7#;+|NN#i--$d<DXFS$BQ<SCgW+~PNJpnCniabLvak`a<81l_mjs4t3COhjSKZU>?{UUr6izN*;gp8;%j`KZ%>`=&=j_cyD{wHEC*>1d~J!S8kqjx25Wx6mc9sH;puH|n@O};`>"
        r"Lnq1dKk*Y|BBYDX_^Dk8vZK5hC-<cJNlpF`&%>q7%RE1cwLE07XaIMOi@+rJthIYXIaEisfb!x$GS$2-`~LwLXXGbS(Q16fx&YfyOMKDT#=pY^d!3{zxtr!Bcq!+iIR&L!3*fi<27#cHehuc~d#DPk"
        r"fKU5t(N=KL+5?+V1fFGwK~~%~FazF6&*+46V_j0vH~3%%WQ!~SiZcxj#GkEMumzRGVHOq5VYv<RM5k~Lv!1;38aPC59776T`^!TcihF1gspL#l67f{NTG@$*$b26Gcb%n}i<0Osyg6+K3n5)>m%Oc!"
        r"xTI4DDqu6cGulDE^S9_<+2|W9`|(2FTNxlZIJZ~?!_Zcl?xmbi)Db@yl~8W{*8h(vMh=MzsJ;BcztKdz)H(v!QFYwM;=B(`w)2pw;u`Ml#EH6Cak$JS6<gjg(p5}Bjo}|ji<59VH&6}Sly8>aP|K-<"
        r"zlb7;;zJgJzr-Sx18=iGORt!fm<0_ddk|Ju<3mn%F;(6=MNRNEPZ8>a&io%d1g|uAa~sl8Q|ZBvonNBAd|w7s6gRN{kNKBMV#$f8nBCzjZYtlyBvC#WN1y~+hnnLOPPoVp#gSj+$F;34@Y@-R%i<Ac"
        r"SNst55O45N=e^v?Oh^cVKUfoFkD4PCgfZq(xTRABrz&d`XOlz9M!B~OQGHxn_rXkb7e(S>&Hy|WS)w#9XH`JC!G$uTLb$DAieR)CR?7sfCvKvKIL%H#ErpI>N(ah<0EObt#uvO%<iuZ{-r@`j$5r?^"
        r"=^rZvmG|?nbq+5QwxGC(<(G4>A%CKv^wl|Np4g2?IT>(31fg{0kbO^tAQvvi>mw{@w#LbWuZSGT6ai&{rApqNC{mRt{Gt56ibe~B6!b%>XP&}IN=MXNX{O{$TJq1P7I`B)hf9xn)0ovuEuQdx)H6GJ"
        r"bN-xJ3N(BXo%_||&Mg;gjM%!iQugGon<75dS3G6<%!wYQF5B7m8`Rs@rn!Bg;ErhV=gbH7;`fN@9VR@$7w<*$rrN<Xp(i8qT|Y5CvFp`{rWG0_Z!ZY-3PoClPHi|H(e2b<V_&a(5^*I<`~NByI}%al"
        r"vTs+_1<#{L9az>N`uNT0e6f=XKPranp}q(HE<WvIL~8P|@ge<RMZ9UUzG1G%4<fQ{p42e+{<{%q^of2~zF&;Kb=1kWIZUZHc>aTLo6p{lm|I}ZfzeCuME^}nkGm6AGrIltPr+5^%#J>D;6z_z*n^15"
        r"o%1=aa!S3xv^yKWc<)BM85tGbHs}55Te<tE7w>g1;$XXt*QWG&6`f=J+bneD&4`42t=5FrMD-%PyTY6%&mwZgm%IC?-^1wm-of{p*1I3ktJ8~JVKJ8?ZVJ1|;pDv$rFZ1~k-<Xs_GDi(;NP-$Bfc!H"
        r"vgpsJhtXA^95N?8`52wAL(5t*zqdq}a^-G0Y1WD8es5~5xUf=0)ZcqNsa3n@5v@Bpr5`MdiC#P62z&ltbab2c-gZN?ACGt&-Lqxn%4^Z9zvQhj;fWJb4Cl=={_V?%)rYqXe&+iW-JDiTC|hB7^yt&4"
        r"N7=Xji&!>e{Gpo-_C~KH`Es4U{W7BV+HxUnSDcHk7+&>m#gJ_gX?gov7h*O?+-pC5?Z>AFBc6XR@@%^{KLUMzSLW^D3(+G+#%`KCATDBbr>nVNRk;xH_C?FMR?#mbid0M;;9NZ$QD9@%+;{Yq5$%0y"
        r"(Z7qWj~JS#{r8uR?nPvR2mP+)dJ!@0Ve7UP&)<m1ns)fq^Ze5y7G$d4X-uwN(bwAlJ^S6LZP6%xU2S*wv(fL)w+U)ocwKbC10M$4Cyzz6-dk<m<*4(~+se&}MBxXbXIF3*Ev&LTIwIji$rEe;i=MP|"
        r"p?fi%6S1W1<xOKJ9**8t^VpEaHE&1HC*PND{(lwM_dgbl+s1J+l0u0TlAYBsBjZ#k$tZhdugvUy+1o|NW$&H6SH?+Mk&vQ^;!dQ{AX?A&`45htj@SFc)r!BYGH-nz4TSa1gFk=FX5;+%pF-M&zF^pP"
        r"vEa^~UMQ4zyyv#l2(+pVgu4^%s8nz9ntN#)?Dq}%(3p8(#mmi3io|Nrp2=d{>@dbcXPf;O20cNS^N~{S+jP`qd)G)#pMw8F;`#3}j-qg{>92r{M<_w_jO9kkG}N7|Rba9!L&ru3X7Ue_C=sh_*JV=%"
        r"Rgx3gBdL9;JpPl`UStF$2c8-XX+4CdH4Go-Y(ZhN;B-oxARN~?lv7)pj6u@YHN>iTko{q9HcF_21>fux>E%+KZQhY$Q0vC#iDzO=S5x5}t@milU?S|so!B+f2?nQfk+v6N#h@n_!Z>g@6(>cF?z-D1"
        r"pmY`Hm)<LeEj@i6vHcMs^HHVv#hnUVIvf3W%aMSkyPD;P=7~6ceKqFTW)#Sb#%;JTdjsWvH1Jw+8nlX{b=RypKqbxadWd5Ne9rIYIj!dn2TB{BtVro1$EkFkF^62pR=#xBQ{4j-*9Q;c_fF&qY!H4K"
        r"b|1%lP*uZm0LGR(c@u1Mu->?7j%>OJow%RdHHsuc%N0M~<56|UsGC&1^JD<TK8Wlz&9=aViFIW4)i&hF-@W`ksR(@-M0<l)65xql(7tN3gIH(NPbdDe3Jm#m&Rg)M!2HZ4!(q{6e6|^R<mqMtx(@Z^"
        r"bUjbQ**?V$c5@q4`qCjkQ&0f|XVc2xJEfuRDC_RgbDj9Ue)QZAwQ^KHJ=i>EN<`V;7JauW{4h#<yks4H(PuuZU#QOsPh=LX9P2FugUe*1Ayyr@XZuuG+F=SjR1_G(a!qhXMmgbDcQ#z{%PM|z)(5^7"
        r"?Bi?1e5~DDl0VgK09DCb-F|h!aHB;cly5B$KWFRi-Z|EavV<2az0_q8mZN-`H7p6@z7*vp*LpySTk@SRAsJvJ$K*<Xpd1r(qDqIa4#KTECe~XVH4sR2{1Zjdf!_{S-mJYBi8QbNs7mI<0z0$LVPo}J"
        r"{L4QO{=uRFdJ9ik*sZwXI&I3)ZEVNj;mHRo{%L4F`tEJotr#ffn$Q_-_d(lrM^A~K44BK{CRZhof!Um=Ix&JowC|)1ymTZIs?x7ow#vm|U#^?*VfIuM73HMt|CNsW{T;iy=qhl(d628krBqa?y=nHl"
        r"(;6yYvY7Q%KY_3c9`OX4c%W*nWI9dC#v2oBM+;9`V!&!c=wDI@433K|Y(0y@sQ$@d8I~kqThTS!i%&t}(x)Iwk%<Wm8GmUyNwBRgSKB0!f{!jyx|x{kLk*dkdL>y38r7yn^!d7hmS$~?-qUhOK3}0}"
        r"x|;$Sxpc>@GO|%>ccDdLHv@f-dtAM{XaO=0cbX%soIov*YxT#8Fc|vItS=mH3gz);RM9?FXeS_WxjZNiuXDc@IcVtuqaXF|`ACJ~pO2;@Qx-%xs^i9)Zju2S;>2LB>=LZvqa+(F48@Wvlc8@f(t)!}"
        r"eD71;P1rtOPB6%Df%_Z=*B-pIK%U~(_T2h-XzzUZLCQG~6P;ZqrW&6>owZ@Q9~lvPLJlvPe9p%N&$M29WkXoHRMAVm;Rr;5a6vh_LRgP`Wn%g#5n$O_T(ck)1CqWuxBN=Li&<_*IYKUB`zK8`)%G;B"
        r"lsNVKRC59jw{?%rTV|moo!^-g=Tjh?s+{MwXc6e_TO&m1M8Yx3Jg;b{3`~`DWEg0O!6Uh!IZ`*Wq51cEBH#c1XT5NFK(oOCKBN!N@2}2;5UY>_##3Hs;CqCIx#SKyUyjLb-OfTf{%EeYtI=5h(U1QV"
        r"%^jH3)o0_5;e|T4u`5((8qw@*y7EqZ1+u^MYh<J}0cE;xfvXZez{9Cfo}U$jo$Os<=~Y&c|6n2}D$@!m^pt-WT`a>%F=vrVwh5p*`^?Dm5(#?xy!})7axs5a(2M$0FlMEkx^}xQ86|9%BB?6Oq3Fzd"
        r"xt3B6(5m2(q3uGPWb4)oIG>9b)OEke78XNSwHLouK?s%&&7GJ!w5>ppyt|Nysd#T+?e&mIYlvb9HJs8eg=hg!=0Vd;NX?c!w(&R@KaH7q<z2|a+@7e%W}fNbA44(dkm?H|@fBSp+AtWr^PiIKfm;~#"
        r"CZSPSAr%>DSFbSnX5fWAuU?H&ci=4hKBz_)fXC?W``d3PgJ!gu)Hl@>u;`F&IVzcpsnwD$15a<E4JA{LG6q7Ff;>^m&K`!zFO3IUCZSV@Bz`rthVW(=OIC#>_;J-pXIe8EhX`MDI7FX->$@T5ON1zJ"
        r"<kTr%kI2K6T5GBRc>}zDWYLvBBoiLH9!plt%tBlpa9LCchch}XONZVk<3;HJp_POj^o-vBdafWHm>3Vdqvp)V=;f11{lk9XBUf~tL`uUrHv5-BEN%eWC(rR;B|)hQOU?N^p+Iu(DK%7#0E$ZgKDH+b"
        r"7$=}+)1+U5;<OWAibfN_lx6;++;l9KZXaeNf9r}KJuj+P-c{nKgyz@z=>@>`Dlg+KODLG@cSJTAWnxi^QOKS=4LaG_eLOYkj9T3Hd}h;i!QF_;B1f74d?M99CmSM=;e6+HSu$_5qx08ZJsytF1Pouq"
        r"|Bl1KLE~TEeF<RnW8_ynQx+J!55K@B@)!c0x^vmZ)1hGNo{%h42}aOKmzyMn<42<ARK<uZMy-}{2YvC!eaoX=HD|M-O*7%X|EGNXZkztM`AIgOpnWv1##;<$)Sl^ms|-h>iulzU2P3rIriDU=e4IL8"
        r"ew^o~3k2lWcMA*0!6h+kp}Nz_5Wf7PQ)Mj}E5$bQeE)ynF{cA2=VH-8{JT<%YZwSDHsp<ms=|`Q;j1g9#%MfwSe>UX4mUo2P_bk-gsG8do!#Fe;l*RC9r|h_N*vVRZ)|G?i43Y5U#r}4;`4o>+wtMR"
        r"_|ERYa+E!=in~8fTu;FK7HMPKGiLBjMdz=hjvpHMtoY7TIwHYq@cVd21k~3Q-x8A`LWOY2*o68R%u5_oruvu-BSXVQ`Tuj*^TQFw1xB%Way!mxH6;uy2Pr78l{=$`5tH<YbrA$H_YAB0XJB-GV|pQZ"
        r"Dq0S4?KS3+AX=99jQ?IRy3!22*A{faruLQ@x}7rA`0?#J)qg>t?J56TpCSf|D2i-6>61Z9*PRr2Uk#4SpAYD5w82TzbO`9^f)jsioMv<=Bumc9)XtiNOvkWZ47Ul`^|rUh3VGwx?kXS8`YUMmFrO^j"
        r"Aq+}P%@W_4-o@??`p8YrUwspjn^z{C2w0VN=?}AzCq{l&v<tdRz!i#UWjmq;@GL&49>_NV)@KToiVL>5n@pT&J!t{v`ToBa1cKly<&=2(wlg-@3C$(O%s@QFj=ukLJ@`x8BzL!!U>sk;!Stpg)PJ_A"
        r"%^+J0ZwUjFJ|Z#riC~brEM1QOoMp9AikC3Cd2}e2x(9W2ML#}QZ-#0K3ga9y4=`ibb+?!3!gXKSG7;%wh@N~TBYbWKd%Ie**b`^ak*LwS{;v?z!Y+!hv*n<3PLz;fdpbTb-CK7i-2;<@mwTv&o&ovp"
        r"G<V-zDijVs7i^gthrl?89>&fhoXd02m=@^Acc(Ije)m>^_8lIDXQ6HQtU&Mx&1^96E;$F(4&6tIZ=SCoe(Z;S;n#Ey?QKY{N_Mm4Vgy{c(eSOHF9&azJg8PBmcp&@zM*=N8a%g{5#Ybs48(x<?Ma>O"
        r"Fk-0A^61+%jJ>~O@nf$53hhJ5yoe>}`qr2`&pHA>9j1>{kxM~AElY0o_!!*U;NJfFBOiq)>g6W|XYshl<y88jYLw!?-OsjGg?$BLW-fc>@bbVnuQZc*&@^~%Xlif|_|ybVh}uD5t}Sr=_R0iW@kpGp"
        r"jwpf<FQRl0buP|W^>`S*(#M4C+1I)pG5D*4?8}7A1j3%u%=ZruarI@QN*6;FGV|sb`JPIJ_PJ-NNzn};=)Xk&=AtWvCpI0@yOoN+>w5);8|q=spjO1e^FFQ}cktdiBmjPn-yc6XQ;9FXQy-%GNWvOB"
        r"h4{wKP}JjZl<y4=2cyM!+U})PSm|Dgq?jp3_LhZz-fe!s|3i{Mt2PZYr&5X^Y{h`H79n>rG!EGsmxX?RB|_(!9?JZcG?+YgI{0jC0vz&>XM3s>k4kPcLg+n)^{kbK$G(>0mkTo|C`PL>u`u=WKJp}R"
        r"XD{1`UbBZ&u{U)-h^E85$MSH;uq%3Vb@TGF52A_OX@a6-K9FBxU^6CGV3y5o%B|5Pi1BM`Y^w3V$T#s89>4mLj8x7jz0iZ5|E4F!%)`;9S#?=vI0x$O|GXzLC4#E_jT1Ar+9-b{z{6EN3MJ}fr*Z?@"
        r"AjmG2^IB0Usvn%LqT6W!!8%)+Y55W~6~+430lAP6Z8Q!Od0@vUUBlj!4OPxbSLWZQV4b<VXP#9#@M`a8I40W+3#?(?_noF-Z7!R}a3lcXP=x5r+5a`Uk;S8#-dOk^5$Z$ejzOzWZO+jjh+w2<z^YQ|"
        r"2GvqNZ<nK+@W3^P#u)hsP+ByWYyX^#byG*qxi=?+|Ac9}Tw)TY)eue&$>l*COO~nVd?}nZVN3IlAHqes_ahVyjWFND<vK%%N1daoli6+|5dS2%;+wkzY!HBK{SygE#f{ZenXOn=+y7`X%>=p0$B0s%"
        r"8n_rE>|uNF9_W3KOu9*(hoNhFX{UWMk^EPjn>S+zbWTc}>`!h%-`8*6$lbgNe7jP-{M6A{{jfgBdsh?6a(JrO%L$lB8xxZBJpw*|p1(0xl8OsIMor|m!cl<0E<$sj8V`4wQoU+;0w;tvec3FMP*1gJ"
        r"wX!7@7$ti@Fdnsps*JADI9mrKXW>@dYe++$Khe%~?L-Lla1x&*m0-qX6044TG_I2OktHzR!57qbkNRpS!!Wh9x<R-N+%{5i=wQvl|7Opmxo_FRe2A##^}-Sq+8!Ylv4=uw`xH}jRT7prYCYEddK*Z;"
        r"b|j)mZpi(6YJV7iGCBzc^&J$d#4E*i(b@$;I5Ja^k*i>Wf3~Fz3J(0}+qtCmB!NBzRMXG6$S20Y8|+_y#aalNuhw36y4K@R4+{hDTn@ziZFjOVNJi>Ji@z^8Baot>zdkg;3n!SB80kH;p{qyFem_YO"
        r"Z}EoI`mWx9uCZ6|@6Hv$t0ex%8%<BZK`n?QUiB_ov3?Sr>dl1vhU>8%StR(BqxidEDHk?}WhbTOHDF87?BAv9$)L<(t`K8Dz?R4+34SU+tf!q+`%lIndCyA{&I_49uiDB+mZdyOlvadr9?8e)uStJy"
        r"=X=A;2(OQJ<Ro;TWDohw;{mtIv?b)j!tvL02AdihV@OGLz1!q^4Jxv!{zRuo!9x>Y8h4WtY`8$XmA(`N7AG<~>RzYAzm}^(YZt6wgma2>HQETWUww7uJ)8`;s#nh{$z_3^Ki7pd*-UIHeRaERw+057"
        r"$yU|QMB+I!_T}4Qg>W_U%kI+~5%Bn6@t45tESM=Q$?S=YM-q+O*Vy<fC}G|FUa^$~41t3esJJGeV|&pkQz#q1zS}%6%|wFPcg^DO^+=$ec|7s?8lcj(QO4W)Zn)I87iiy;23L|j12Yw?P?X_E^5=9S"
        r";)(D@^Fz^?cyO8RWppaAZ>w+__SwLc3yS}zo`*U$zFj3<?zp9Ep*=w?Lc5i!8w<k(_%A2+%N9*KI{afL9ivVIH!p>VS4Q^8+?IWlcs~c(Xa#6YM=LPQnvH9o7=SZ=tYpv6+F_+?E{9&DH!yVxxjyPk"
        r"MZV=f*vzU1D#F(uyqnI1%L<xQGfz{no}g=HUS9;{OwT_l^kt%C(SY6aF-y>YqG@p3+8x>N{hiy{mkZ`Tyl)tDT=4EFb=HYTfyix>cgLJF4PwO>bXUZlfNyMM{IQ22cupdApGge~Ld~q(XpfhmqcFvB"
        r";x-W{Ml1gn*1CZiwf&2qm9fA=o2jI3SAupOxHc9Og`*7~v<m9_&|CD+s4ycD0&Y&FO^N7&^1vCk`=UA6#dboY=3xYAg`0NIYGt5e{szy_$TS?=9vKpojKUJLIWud&V9?3Tw;lHi!Vg1F3z=oY@qJZZ"
        r"_l{o)zHVVzy-JM4U-Vg{5C0az)~e8ddLuzllmF!cmqjK}aC2^QIg#L0#QFVCh5Rr>jn&19vl72rFZj$Xr=n`U>49sKStuS{U|&q1jVp9NZ~w5oi#vqHqJd2kR2lrL32rTcYRSQdjY=Ezv7mdD`XL$F"
        r"mU?WKgdYQk$=<L~c_wyL_#C2)DgZqmGQJ(!IJ^=hesk|aJhBM315;!anAo}>)O|n#+v$`-E9nxX^V6d#+lfS#Ny}h0YirziF>S>p6b422^~kssq`{aZx!fUFf|px0wz~Pwf~q~EnTtjOM*2~F5)^g9"
        r"$`IuPr_>{nLg1L6`u+cT@TY7z{r}vbC=(ybXY;>u`^S4})v_2DpDRgfjK`t-s8VlHOBT$X8`jPA4nk)wk~~MM8?KSuENcBOL)%FLp|#i#G&<Oodi%Zb<fm)edkf*1Y~brt&kq>9)J${YAps}O4ITe&"
        r"=ZF`q3V6>xiiC<4{UGTm0~AfXVLor`f;8aqc8$yerS`{qMq7`805^wO=x8C*Pdgl*y-*IDpz@?;L=M$Ub@okm`=DUXyyN5>N64$@cqA8`1DYJR;xl#WNGn*rFzxGw+;7cJnzcHjoo3AVUkw8MKDt*#"
        r"pKS;hA*_bn9`{hVQPC*XO%gn0HWEQ71TD104()kg!D)Zl=2G!+d}ta|7$PJFJrl#O-*(;c>;5^5-WfMk${+vN3VB#16|-q2pon}0!GQ)c=}>d$U$$bm39cRRv8CY(#lRD!!w2_?po&-S4K;Efpi%kA"
        r"IV(dzDzAIo*S<JGAZfDp$R9VLlpAROr4xYXkN(n{yK06ka~f?~97&)hO!3F~Z8&5)7l&+ZCSjI%^64K<sp!;celXUMT5*QQZQ*qBZ_v8Eb7St@Brwk8dtAmUaJ%u2WkV_sgJzd|_2vo4%%QJKwMd~z"
        r"9@;4>mEZtOXKb%sU3ibXAtyx+Z4Ke2OosbYruXsl--i)NH2qjSK*!y{NudZAyv^A^v|uprk(f}aN&KfZp=sJ>1Fbp)qQ=dqz)e)35px~_`+wtoL45lZTWKX9&}j8zxLL&9nZwWUtL#zbqKI+eR^sI~"
        r"p&G_gg*>4<3%!t`rO|kto?Mak_fwg8n{n(uVojyAe+ZhFxn?T-!a(e&5%k~60)?*`SDc*2(YRgMH{dL}V#(=ifhOjUQ9Rj_Af`A1GM6iuP3#`P>WNo%SxV2LzU{Jr^0^0S`iKXWq{$S|UiYSOvzWp+"
        r"D-%vct;g_F`@27hZW2u1h?18TH)G{)O02I}KC))UNs{l9DMpF#M=3V-qk{X8k)r5hP`lQvZ#6xS%aMjcW%Yp|G`279aeD!{94;3Z5B&$Ou64Aj0^?Zzuw9+pa1NxUZd~-l2e__FJT#`)iOXrL)iRp{"
        r"pp#f2_ip|VaPLU)D^os2wNu+42W1z5{#nnh2tQ}MR&IT@p{X1FY978k`ZWdq5Amc+)B"
    ),
    "g": (
        r"c-kzOb$AuK_w_T`N#>kW!`-F0OYtHXDehd{p%-^|cPZ}fZWk#~+_|{Bm9|umjwWxuzvulEo_1!kv-Vn_RkpO$AV<Zl)G?1oh5eg4B<uE|-YE{2TY2u>OMbz_#74nG9bx2wKHhN>#zFMGXE~x!C)XZp"
        r"ZHO>7JCc$cWV&WQaU=)I1s5_usxMRW(O>K}Sty!8KCL$EgfsAMQIFgZtMI-r7lRA4`>@K`%QBSgu*}!Ou@kaGVNIi}l~-82@0$6Eoy8Fbf17PotgM43*i6^e*UE9|%I}grVg$Zz-l7B0aD35P3JXO&"
        r"{Nlg0q4^yz;SeAw4T+x4&KoqvJ=Spre}{phDvc8Z@HlUO)?8VFoAR@8STx0D1FKjDS_?CkuHqKnVSmQ!l+e2ivc{V4gDZSKoU;r0?R=GyCk&%rjyY+k)Njed!&cIFbZX#$>w{91EJ{A$YG!nGl*$MV"
        r"S&HscFpD|z@i4kA?IimzFx%-@enAD>!CnXt&i1%w_T^wZ-?-a`Dx#*k=TDJLIh4}s33t7qIKGo*{#Ge?6+EI}jKPle+@uA($DJqe5GbvEWA{-wtp2(wq$tW@g^e7}Z2ToLe8`nwJR;5X6c)_Kk&nNz"
        r";}d#CDu@pBto@esGAz0oy~7QxLS%*5gR8{pITOiE*HTZ{u=`?@>ibeL>rNcu=<R+RyjE0GqrY4YWh_74ET8{QnFN0)<qxhyu0sPYzhi?E1;4&G2u(oOSR3=FqXxf9#-`z*rvhjzqqJI{&n4dz;~npC"
        r"SI8xD)2HG-&h6!_i;|A3*}cg*u^-33U7k5bY30z|eS<&n_Uum5s?eio8XM(_c3tHmY<Y4)*LIi#0lfpeiyY9}qpM|ceyFc+r`yplTq$Wm&=B#JR@AdO%J9}C*jvj9VlbJgk7C7mA(B5MLanT%;`VkH"
        r"vQ@0azqAKr0NR10tcS2zjKxJRJj!)jNeZf%_Aqn6F6azOX%QSthLgI+M>Urc1G#?0hb8caYC&y*>%CQ#)%DDAtXBqt-;N{mg}~Os``KG6#e+nK5td?Acjityp1GX3?YNPCBc!+;ttNVF(IC^WRz<g9"
        r"q|f7crF4TudR9hIHaPPxI_wdj;mE9Q4jN_+W9>YvgJ0P?bp(nze_Jc)W$z)f&~~xGQYUZpC9F0|m-kkJv=W!_fA6AkxnQR|Pv%Ybe5dUhgF;;-eSFvh+fdj1su>(iqv;Ye+VKee3-?kYU8Ug;T+%<Y"
        r"J*XTwKL)}ki207o+UTJDR&7>3<zPsA-klu|%yCkCGaZ_I*-;H|CZYU0T_E1$wceWQD<rVfZbn9n3%GA$HWcf8no%w^!z%8Wum9rt9E&qv2iLdXvvz5{owM*(lB(xYJ)#AC@KkUNR|>-+{Sr-+&szPX"
        r"TF75~p_(hu({;wWO3!8N47zS_qSXUO93gf^y3^f6eSpGAZmT=(DGuT{flMqjx`3-#Nzhs>#l;`{Gatae9of85Az8#B^;zP1R}b=%)H7bGpwu996Ow~UqmgWz&YaKei}ZBbcJ-5zn{ewgog)sxfZv;g"
        r"262O3OG^rlKpGqGUFfR9$FuvIN=o?Osn-;hbdy@M#TDq3e9Lje-a#+;HaQddR@y>ij(_diw57He7U<>J2(%ZvnZ;;*F#u+LEd-k!$^Kr!US3(v{M!@SQ#qkF@oo*e!(X%LA17Rg$t5zx>MBpCl1gcQ"
        r"M>=ju&gwtdO7sfc--3g;qRy<ldBpL{o=rQXH*?JqH!0OCINsR}=()sLwHD4q7Vt%MwpapNz3W)0at88SHR(Xn4>o?89O6ZsmGXCSwc%~q=F}HKNn$eddLKKh$t_xyT+h)Phmm(iUFJeZVS%@b+DEws"
        r"GxY@eQ_P0~3CuM_9HeLT4E4DkP8IJ@$79}*4%3#a_iQ)WnKqflqvLSQ%0t_UzhQmgBCUglL2L6JsV%C*t;h4jqQwJ;{WDXRMmUGFi~DGZho`D-wN+$%S|1lBr${;dx=NK&B>m4_=W{zhyOz;D=!~et"
        r"K4{MzSL~g1SKu`)^cPTvDv8j{nn%aWb58lu2oH65yhDRW@?q+Uly@QB(Qp+!e+NbI1eWiY>AVl?NWdtsPD7z2r!TLAE1AeiZ8@ue?#ZdH2zn*jv4X~bj`Q|jTHCkV`GoJK>45@{BX(1&C3aNjD}>Cn"
        r"m(d|&EtJ!9vcYH_6gTtIrlK3P`}Q1vaeVhC2Y=*C)pzm#gjH0ydd*!n_yn)0I^t)#qRBpz)9kOlMU>o3`|Ws*YmhIRhwVVG!TD=#P*GHkbul(Np4d}qn+$MO6Q}3|t(fDsU7xm1ZmT|2l3<HHh)xm{"
        r"A;#B+JwlscznP!*67Ar0Vku>gy2)E7r~`k@ekQ*T&Mfu1*mKxboiAk1lQ%dH;=&}GF^|<laq!%;P~EG%hWA=|mR&xjU}8~MD-lbp>UpJx>(Tcfr}JOlm4;~-)Qffy?VUcHeL)AHtCgR25uIUk;5@C3"
        r"q9LF8i8K_|AnN@a*D6*w{f9FToFy^(WOXR2OtQo`4%y7dtN8*GTxYEtEW^`Y&7<TX%(_5pihseMc9=9Wv#10WCI9*|)WJ$PQS`~|w)hNbAJ>P(@zv@te8RfNF7fpw1g3i<NDKQWEiZ0@t+i$0(k1;y"
        r"JDN!>fW_ZKU9;gBnT=bbtYm@Siz%c@@*;JL+~&WfOGS!3FwHlgEkw6rq}i616w_c{+F`Z@y@BaUAu$(v*=u10uJvwg=wM}#I?<;FUEzyZNLs8T36~@@j7@9|IuH4i%ehX919X$FsmXQ$YPpxOipoBS"
        r"vGPe(w1LM7?OcO-BQ`i=dXQH%WvhJ?oRRz;{h%KO+wW9+OZxbsU!kAHNa&j?)L(W9+Qom(@spRN*R=lXJNq>mrgw+?`T-h+dckt@x}0!0geN2@QR>9NGS_L|l;ugD6TB8}WvhH%=PE8}gT&vCmQal3"
        r"vAVG?Xd7&CZ%`4w2L)w*mqz2^T6#{jpZbkQs%c|-&z;#>PgIt-JxEQrACrwK*Vq!}5InPiju7=>n*R;mBj0VycXts5ASGot>dn&pL!F)Z13D!Ag6pbCp+9_HM}5AM?n<4kdX;NX)QqJmVh9}btzmhT"
        r"88U-M(Z`b83MSQZ{w?a$RDGbDVm~34w~lm+-{h4RBu~GSRLC&t1vC;)TDM6%Q4IdlI?$r1D$FvMl6r!|{kXeyS&%{2ie}Ei-l@T>)k{BP)N^#472*7)oFeO!vj%M<KgbI$!qHx7O<E>QRtBpM3tSKF"
        r"I_yN+)1Vh(6nn1ab^dGLp(#m2U^RIxs<3n73q1DrP`4`_23Y%~Q*MOrDX(B7>0mTh*Pv`<pQnqX3@%7IYO$=P+|fB{7eos-8=tiI(C_vX;>XGEVTuj~?Kw1BtbhnDFB^i^LpHM@Z6>-y*|)2MT2U`?"
        r"K_#U&$rKQ(NmeA^l0=e~*!EUBU&KHs?_n0AT!wp6lS9NXc$U7JrO6bYE@`qKSk`rzj|ac~1+N@bTN7MP)K;q{z6sr+EK@7{qJlo~T`V$jAbm|1*ppQgIZ2U>Bu8GTNCp_^*=iIEe-aBTBiStLj6>m5"
        r"X+?J>*9Ebc9?-q==5y0wDOcqAc8isClUN8n{YzMcvI}-uIiwDvpzNP^N(!qOC?*wMhOJK@9OM?Y*<xR`vk`wvJGc*G7r9^-V_DH=sOk@}uF78cpr54Q#31;Uc2aDk>x}=@csrQx_ib~0;W_9dt(p4C"
        r"zD=Haib}mrwi)dq-;-HiMI%u=SY@6h4Mbju|IrffRJ#Ts=sBOk+9y>D`GS73NZ&x$abAVB$T$y;NKI=!n}tq7_l$trPSSapQJu9#3t?`0B)UP%ntxQo&P=V0)>3=TX>)zPJnu&mNKR!JmGh99XQN}K"
        r"HlO)SdJ7GKLe?|VQxu1JsVC3~cE>;8*_FScf6{)q9tgy)_%h2A@1U`%OH>8lf-v(o^@!on-nXBXR^~#2KApZ0En%0Zi)cVo^a1K0`zg8X{mb!${~@onF!hJMhxE@d{=d#|lD48K1ZiDpII0Ho&1Iyn"
        r"U~uNkWqe$11HbuLc2i%Y?kBra@{x`tkG+L0N2g$g=YiTB{|Czr%p%cf@Fs6X?<lr(HI!$eA3Rl^<K#{s)Vr&~zCo6!XP5i`gBPOnBv-8tq|;ZZH$+>pq>so2MtTSNq|dVb*m7gP`{%Q8Wh|64deSGN"
        r"HbBNU(T3*2hW&{2kS%9Ae&)5%6c}dTC*4I67_K*=<xpujWlomfWZ;dde{ce1#dXmr*~YrjzR=FsL75CE?VDtX$O8fYB03*MKxS(Z=_D+?KI6Eg@utvJX)6FW*rgyGuUmI7-*{*rTJ=w@?1Ome;Eg7*"
        r"1A(@#+_)m0_w9P727)@5`PT=Jw9?ea#wD`AI?iT_@}%OMjI8C*0aulj%9*OzADrjhIb13DIZ5zi#|ku_%t@pnKkPMXL*HlD6e~;}>d&q&MY+f-<0Gvo9>bHzMah<s!)gCyjp9{<>ZivlVZoD<D`pAh"
        r"J6t(ZKCu^ciLt<WLHR+7CEf^%AysM9z;DL@We@q9^g-NmJk}C|c3Jb)CrOn;H}XGfF@LR~tyUTJamH!9k3{jlY`VZ?qWhTIPN`0on3(kx&tc^E>dFe&mb8;$1MC^jN`Y(Qs&jbi$Iym$F6V9EL3l~x"
        r"v}fvC)P;OZFX-%s$CFlp{%UVjk~B=8&12Mb|3TM5>pLrxo*MMRcBs33g<SirEo@*QOerYy^&V{`VxgmdE^CdR!y026EhC8~?~B!8i^P4$Wo0Iz{(qbw?0C9Q=5W}L7onfgW3`Rj4jRI%t1mK+I%Y{W"
        r">8T~Kk?1$rsqs!GE>Ndd$8pW>Kr8rKvaRSK)G=$)u3|9sc-N79bpG_V3+*Yw9TmS1%Ul~@cjy`agcKE*)OyKo8cZ*nB^|?*24q%pu<H*jAlJ3sYGEaa%uM}(ma!hD?#PhL)iW(trfUlQqK$X_u=~>W"
        r"=^Jn%a*7|KyTlsE@H}K~lsLJqog|(A0|yh&DR<Q7-lIW_xXn)f86GkYl~c2OLV^bJ)2zI=G}Ix)xXs3+XMjE5RgC|@Zfy{2D!*Okwzx*;=mi{~>>6~Fr-1Vp?@S}Ke<jfZ{ou=~oPteO8R^M?L+8L#"
        r"+E4Opbu*rHko-FALzmDK;*F|!E(dM5o2ZmKNC&+=OZ~qVFvB&Fmtvy>j~q4a>$H%)2RcgXuOz8|+UL3WlCz@kVaVUSuw#+$0Xpf}>-Gg#;Fr`Q=~Ku>(#Yzho|D8sAT8DLSQ7s}{VSU)38hd9mNeJP"
        r"nC<Lihp^6R^@9Ao3oE3Vj;{7Sn&!?VX}vF>Pe(}#zU^Hl6XXnpS`oC9%#f%*<IxB8ig$j{H9L=*-54U8s#`s&u0!?{HqhTl_JsSA^G$IK)_W_fEtK0ZMRNXYnFp;h5_nbiRy*hDVjraWJeQp9`CYm*"
        r"(9F@n9!c8;9!bXEE*Za}=nDG-7ibANqvn$F%Zms|NQ`j~=AWd$OoolV?yARrC|$1<^#75LZ>R}@szJHL92W4mRWjHp-#k|eugF5v+K}GlvUQ(bK$l@jdK1Sv?1m~vFX{9vp<&tqbf3O7Q`LgpNe^TU"
        r"cJ2^=(LMSMH4A@2O1pF7JFt(3)8*2MNBasgAw9Cc^^uGbC172u2lZe@0z;j%_*Ggm{jSRtKd9+Ta}45hB<WX|zuVY+NS$aX^zofwQOYc^rK|rEO(D#)L{y?pjTUMUzeIFz8HbO*B$@Pdrtl?Xy#JH*"
        r"^fc+|eMCVht^G~wqDrvKTu55VzTf@T2IZ1#k0{Q2%8ve$Jk*FoRhp1O3Be&hczv~3Ai|YlEn_t-OSZF}vcqnHHz}t?tV7tt?ZS>kZ+F>IN|S-wHC76Jh1$t^f->=?Y_-3?GsP;xRt2iER%ky^vzk=c"
        r"5Safd0*`aeQ*!X1j?TX2XqcqK6nm;;mU|?*OD-F`W%npVnx<8Ce!yMG60N+t9c4hFwC<vsnxJJkgY8}{zd3<#V>tuEoen!U8{j*v*f2u2%)Vj~O!19ir_f=TXI7_CQd_6uSD@#PnPR0a)I9odQQ7g)"
        r"9&gJg8#sjPkbC;SEJCVxlIMoHM@ffuT2B@#Gy7de4ByS(271XiWMdaC%qz2-{uBqX-_w!WElJtctm@Li2Ey#Xb6N~d0&e)Fs{Vpp-?9XU2~gjoN6^(DkV%)F&XWKC)!pfTH0;gc8p6Yw%iCMMsa%3#"
        r"x<(7i-(Hk{$zk$*G*0U#3G_Z$;om{~NZwd(ULYN1K7IeW9KTb$`^N;C{1h7*$fD#>dwcJ@p7VZeQbrm?l0)WMc2=srUq%+k9Q+A3>uuRgG!HgqR72aTY21?;93UqpSN|<a(g?keO85;@$9qWG4sUIf"
        r"%oSB(i2pggf;s@UE|Q@l3*<@8tej%lk6m+lW;W5tiXxcho#Tw=FX(4qU;F^h8*W+_jRDR3nT=Hzz;b;rb)eP|;vFrMK1C+IBHyBUt2%!0_mVRdRkPQUVu5F<ADoa$KS1P!hFTP@fl9(0bC%pc9Xpd}"
        r"h!FKTkG0pZvivl>)34L#Vhm(YUFjUj4^lgj)A5hpnhv%5z(VsTsU}K7+xX#1O~*Z@EYGf%)AFJTYI70FZ?f~A3Q&?LR!<g%cEKU{X7!Kq5V9DE<wuhtJ#C|;?83$p$3lB1ePG_>XXNeXb<DOK)7id}"
        r"$`OdQDeWT~!gBvxx&rk9uY6x~Q3(1bS3xDzV(7I!n>{gFi9>83zhO6E;{solTavEhBw-GRlfDhirObgeeLTG`8E2LI2ft2B>bV><Wm_+4_u_qN9@$@~*x6_`ZLf5Lz1BVQm+Vq4wT?84<dJFSa#C5S"
        r"kR|1WV+8LZpBe$B{V!N3pD1VL!%EUS<uGfZ9dW+p*JyQp6AEF|{Dqts_zZf+oeRFea4Utjlha<{$*z7?7Q<3wgLJ_<a44fJilD>IYHE4DgA}uRibv$S{)QFdBgswgWMw1>`z)C%LLh5knq;BUP~Vy;"
        r"?<)m2N;@d2?t0*$V=iw?7n;w+7<$!T+cBKyr33tLm3c7R>_O8+6-n#iEJ$e#{fwOSnaB#cyc5L-GS+y*3h^=Ip>K!k;fqOseLl;{o05M5=TJ>ZwWgBZ!i%qJ3N4NR9-4oVR^knIU%nf1lI-PKg9>_t"
        r"vLk4NsKv9o9;GJGBy*iJS$Rj^{+S=NpM=tG+EPa+Wh}WLf5&0bmsTIOl9|Z2t8bNO)(bW|{kYV6H?~0pV5fJfI$5^;N|HtfiQ|y+y}GMAim}6-o%DO6nDeMT(4OnK>c319^%d$WRD~4t>~~bckt7f>"
        r"STp2>Ysr1pf%vVpgB`bR`v{8{udD{FxIdJnSi5N(u^Ym)NJ%(HAl0ZV{ci-+d$m5)P%7{nPUe{rw45uvwNuIHK?~ANMk_~Er8ha0T-vn)c9Ssesp>&xNTt*T;-WeY;;mSg!<ffI)sN`AHI}XPGF*n-"
        r"wy)A*;s8|jzGSJAq_&u&X?rmXPW`Irsw?K%^BwuM&W<(qKXzqDmw*EONgF*>a+(h9-8CJl^7Og2v#hH8%@Fro{*~2H60IoK$;z-turngw3S+yp=jfp%nszcp#{&dRS`jUU1S1PAFFJzqD%4foKP+^+"
        r"$nQ}7L-8EPU!E_))x;q6bV@NAu<AQDEA_}_jglc`kKRkorTm7Cf3~vKmd}xiucr>{x420+>LnePU4br5D@R_5L-e9p20wh~*m&ijY$K)VVwsp#lQybbeNBRP^2;pE7>@p9wr7NEH1EWMeB}u<H?VQi"
        r"mrd_N^`~+J!u6c28kz;8(+|^eMzZRYK3t3kctLtt>#HW(k4b{}01UUoWXoy-iP~1_x2>ge|0SJe`*`?mx#OyDQgFDaqMq|DRZgknJlBJC{)su$kCJI*zga=$GB>)V-F9Sw%yOnT*)4Pw@@I@epJ_QW"
        r"r^CsMP>(T9^rltyqpEHHA$>f$Y|&+TF`55SFvypixzPwHVtpaw<;K7M(?lU^8{b0L65ds|t2$^Qi}F&}2%eX{_3e=Taj;REHAf4en7532SlIz}^p7%m`ojS4SkZz$(WgmoeNDbtKe>mT*NVwDd63i!"
        r"e3HDd*Sb#z%IyCU=u7`Xm0_Z}inJFB{C=glqR3ia&ap7yQkFWZq85CXIye0_>0(b(<53VPY8bc@X>0r|`Q{27PRy#h=nUJzT3MAvRW?@{XK$l(GYXLjVg+3&7Q<No0+vVF4J)kdw6}D;W=Z$e9Lgs<"
        r"gY7b>$W)BwSM8;2m_LZ@F~b=}+hi*@SYzb?ywK0ehWZb*NiD&e<I(mKTAmM)`k-j29Z5s{hhdPd($?~s*<=?lhuXsu^E9a{^25C3e7G_1q~;8ia14|jgVnYE#w4$`K{kWaFiMZWKS41fSOc^Kj;Ea$"
        r"otS~=+A%cJ{K%iuSTx=Ko0jlxR4#yD`tU$`Hz_`Y9+9M&)p}0aNH+VKJW<VxUdcR~YGh|y_)WV5I}-S#+y!Lbqw!)Cbn_i%xn%x*)o0VYq7A%of8n=iJ!PsLMcr0UKA64{6YShFU3SX`y4Si*8p$r7"
        r"Q?giAR0C%HpUXSo;zyw-X~TnBidF2XworM;YWo|zI9J(>v}xpyox<YLHCSPMl_z>`)MoP}IV?zyr#~%Qjo=P?+IlL=(aJ_!wHQB1Qq$kUDN&K`kuwVk<Y6V0{_x(qPNqmFR#H2#5UrVWE#E_XTNs_D"
        r"6aCv9V|Y8-)hF}Ix+v49Cq&zgl)=!-XidM1a&RoY49#g)R`c=wWEdynB<ZJLV43(}($hB_j@##Clg<i@_3E@f$_F3Jfij^I@#KV5R!eib{5**^(>|akte$_W^94UZhx;^GY!#H<XB52A!|`^QW!#}r"
        r"s5v~#XhC<H&D9G05IJa$7oW&mJ((5blgVK3ZrR!+_%$+1WQIBZjr5Y#b6;zYe776FNjr_c)7^m!j)nYhdB2~;G`iQ{#xY7V_Zt6qnM|Y1{?sc;CzHP#%b`R;7o(uOne5QtJ3+i9<BS)q03Sta*<Q)b"
        r"|LF5r4w*|k17~Csr^@u}B{J|znM)-RhNosDnM<#6(GMKYlZqSfDlg`-b8aL#!mk!kYLGK}CFm(Byo&lS`UB|CD76$RW)EkBt@C^XGf)AWuozE4vVw1?Q$!5x@Xu$z(IGI+vb3Y@bjwovOLCiTEK@Vf"
        r"HZd#EjBGG2$!7QxrdfxTFYraHD_M01v`Rg~D9&%IEZxq>v#?hpw|#+H{_9{$Mr|b-_>y*wmX|&dVSXl6L^b%DR6-fZ%KM8rSMqpj1g4NTMq%|R`UOGyJe-pxXqVX(6bpO&BXC(8vq9z=BAdN^N3z##"
        r"=wMfoEucGO_Ge-%(Nx%Nx=B+}6ILV~b&L{a=`cN?bfPCDT<eE1aTr}#QOW<&<|O4Rcr;nl#XLxJzavhiq<x#-wY+dx6t`E=GWveB7@Ar>(ooccCxIn2yCmR>W-O^F3d683Egh8t{-B!TC)=nER?4cM"
        r"ysunoycb)LF`68)1j|4-VVm((?nY+$&UMoJ=chiUPRpwn;i^oc6_R^T>K$Yk`<Lu;Ux8$vi*6K=Fw{;%9bu$(hKv=#u<Fkp_SmnwHt`U4!7PRfuui@X&awPo3jR0JIdxh`>Xq12m8tMRUnXg{J`BmI"
        r"Pfr=$)G&U9wB=rYm*mvHG2k=EFW)fv{3~RH$N@w2I<x^Q0B6h*lIfFiwS>0nP5()GhA5UrZpJ=_efeDvIc2l`T>eyZIo)ZHB>n3EeAnHyFZvsj+^r}vyQ}&6d19E&#V;~m7c47ZNWS}r!v*^inI=LZ"
        r"**}|ZMP(tEHG>Qm>A0`l_DTM6&P9?DPa0gr(<MG|j^>N$1AkGx1%4WPXkHWrn%PR}1#k79)D)$`;~gm6B%dKzX1NVj?O%L1DWsod4&Ilf%blnNm#n#@pQO-vS`aOT7#ud+$en+WC;rL`hiMDlQ16Ij"
        r"QrGi0(XCywjhur%W;OgArWp=a1&xO$$wS#U*d)DJw*)^&-Ds6vi(c|Pf;+q@ogiAlGCNMPYj^AF|FxhJ?ld%<V9QS*at#Uvp2Gw40nLz96>aBGCP5LSKfNt)^q;h6l;CCdU$hw?&D&77SZE7!$3Fvl"
        r"$d2DyrtL7jIn9U4%P*czstYOc^wG*!a!LcWwwOuY2T}l8m{mgKq@qqMTOi6fNnNO|+=!NVt6iINvjT}m>um>p5ts(s?K`BWOrn+67&#S(wTv{A&3c;GfpQVu*g=o;$B?RTfU4#c={C)vhm|JXwTw}N"
        r"UXpWO<mo}OD{JjwTFzb$4`fsQLXxzls0AFeVq_a&uu#iQRg^<^_MS5Fl5p1_PT6I1xtt=2wlsdC!t9&BqVox#NgKI?NgunMOos7r+6>35Al=wWYss%Vof=JtTK&{|{4|NOSBj^kwDF9Um+oEIvjRXo"
        r"Co4s6>EcgN8JSOGq+%0r(^NMdt6gxc;~nS`>xbw^ZGS<>1nEYF{4r43il$t8=~g-Wy0F?%=}X~+l^K6XY4Z~+EeU@XSHv{3SsyNWKY|qWH-??|Y!WT${xPqJ4D2@}q+TB5BFRnI9Ib%!IUh&&=wnbU"
        r"jrZ?y{L5?6hyTlcYqLB-4M;N%DLo<9XhpN3T#(@Qkm2SBR)Y^A?X9+A4N2D*unN2$DIRDHpY5rVN&et}t+`T{?X5;qr%&+n^cWhXMLHJoY;?bQOH`wU0-x3K{3rRY^?<Ere)>zM$~r3@6@v}NS8`u|"
        r"X@Botvd&n-%JD{Ixb5NH$PT@M%%c3#-?qp*@mkGgUwMT++C!2X#p6F_ZmF<XJnzY2y2U8z9ID(Q=Y5$;HX0L%aTHLNkOjWAB!o9*1BC`tjRHz3GR6Eun~4Xo#C?@m+9q`XYC<{~neYIzDNs?Zf^w59"
        r"ft*B`muN+C0Wz#g=rL?DM$tTCHFW>lFr<Rmt|of#DWx1io{_;OucNNBLdcxJKxj#7=|$B~=mSJ&Y;kz)QFN&hBhJ!by`Uq(u1IH^<Dr;YMA-&qt-^Go+_){tozy};uWKUT%3}3e=q@uneO+B8WgiV>"
        r"BGE>)WY8nf-n=LoJGY*R6+-jiuzM9frN2|Z+nMNh>mx5qCukGYxArH}C9qbiSjg!&gqC(o>9gI<IMPx!=$a|Ja1>dge`kHsXZU2iK$qc<*^vGvd$ZG*mz*@BSc13+|C!a4rx30C<Yvdf1^*?OWtE~;"
        r"#6aj}=aBqU#Y`ZDL?alIl2>`gw)k4OUh>?GYjf~tXlYbsgV9Wg3(OZa=@xyc>XP2P(uhX`<qkd|L*>qvO=%&W@FdM<eiJWge*bevS3aIjuzEuUtCBJfav1~YJ5d+%x$CRI&ymXZZ~la2)#I6AFC?0o"
        r"3s%~dQ7JfNPLV07<J-UE$U|ecdKl#=Pqa<A9XYOLR>z`LIN?X6qdix)!sXIk)}a$H$*f6hh{2HGQ;U4n_p%(aQ4BCAC~0t3YsJ#VDTohTfl^j2T3HN}-W7&sfNmJ1plA-+JfHap7OK5O4_ISyi5Fp)"
        r"t+f!Z*TZp;pog+<l3#ndcc>x!8%Z*wL?+r%udQN!Tz+#2NlXV(W5{CdB>kno(9{Vm4;s%u(q~4BP}pwXgYTvzwA0`-uF}lXtFl>5mC=&X$I^6B8)kU&Q`M-UB1xGI><@CL0qq;p>^Y>I)&Z_q`=lEN"
        r"!4A6&$_pFKVWhc8#j)w{luzK+bFmP~;RDU-Xe_)k-;+9`5`6c*0k`o^^8ZYTv@En1p6M&-8POBk1?Is5*^sJ<8nD?0nNhvXeWaLdXocJ}kdti|2l#ZU>HErDxv`6BZs`+iwbs(z&gmamE<ToQGuNOJ"
        r"@~LCwmj1zY{Np9#ZZNNiG1TI{c>#LBssJ&Ti5kIhBb43~nc%VeBg@Vw$!(A4D@b>J2@Bz^NKMO)Z`lPT`8_lnkSMwF*<Lkv?o@8cEUZNQ<Uf>C=|?8|qS#E40o|--N+y!cx=h=NBTz9g0F@@lax2vd"
        r"h@vP3TKKopx?&G>;??9fB^$MAVKEY3COT;>Hc?yBH&6vulaJymDnx$xOOP%0S^Brw4-L$_=qW5S|Dlnx<B#xkCj(Ff^1x%`oDxdD@=VehW@!&0ht-Bw5|bc{oeM34-$rIyKy-l%zifr8;V4vCY*=6s"
        r")Fh_vX75oPj11fr>*!j=ww*LaZ>B7V6BeS=MFdRtEa$^mAG0Q!&NlJ>JeWQ5MzPjtBRsbDDtlnQ{!IGu0EpK7c7R0i6s}Mw`eUCWUHvI?!>Yh~-U`)`?z%yGy$bb{b7Gk`Y`=f1qqX?J=dc#OmgIx^"
        r"h}}VF;Hh>JC%`d1n#D*KjLkSjo#5nxG%^Rv4Ze%G{fK<<?S|ak{=dIi-ZP&|Dk^7PmT$@mx4a%PRT6Nd(VR`=efb-DOuGU98owm54}pW`Xk|8R(6`D?83i9bWn@1y>{z1MANd>dLAdReq^tHfoVAWf"
        r"t%N~;y9z1{G3GewR~|ew@g=T9${E*LG`bJn3@-O~kQFW)X;%>Ln#?Efxuji1IR~-&9ePVlgk!#Zw4Ue&+ju_7FeA;|q_}KR<vr_gSJ~p0=(%wQ{L&k<a%eq-`R~GgJ6v*q7x0_w&=hc+KS`vh4l8`G"
        r";fL{&zLvW|EvBr8yZTysQSQc`fFxY&og{*)FjDSDQy6USB1J_`NJ#9c++f4eFRszfa-y%Kzvhwu9uBPo=S2xRSjoeWkzgZC=`L^aEEyw0;D~QN-%7_=iQ)*&AqMc4w6MugCzxcHS9(Klqb_|bxv998"
        r"MYg};JRmneD{@GBIORV|2FPh$;}J3qKTASsA>y%~Ruq5XpXo~N4?88|_!b(gFT{P(Ajn|=j)7IiQ5u07K>5HuT#O$icg?=yJvoc=$d1>|KN^bgvt*L|s+!gz$+12D|6d-*`a7XXyd&*q)}uZ?fET8R"
        r"wCOO_Y)=#AWP4deX$XU*)*s0&{@{5_YAZSTX!4hI?4=|@gz{!&u2uz-tdXRfeA*VfAmaF?Sx3^^bDZ~gOSKW2Og@^^NIqo`&Jhr>(HcNYinWr(58`QjIb=iqa3xQQGMu!~2eHE<8);}xz$b8J%Y+qZ"
        r"GENN)M5keqnT<MRie<JUlqtBk-4l{T3tTlh#Bo~~q?5i3--q@_UN%Z<vV%55WT$=<Ca3zzc#oRFL~A=4CKPz)87v(mjo#yK7-tqny`iezUWo?P=qHJ{BJ9wD_zBXT|KS&jCKO3qKL24dNY3n}^pvb{"
        r"Ti!%#@e@x<AEW#s>$FU2O|g)iFx<*86b;P`uB?{4d{s7*#*jyAfpg1S$Y*6HBjvYDA+wDO_I@&65Ljj{m0M8E8czC%-?)koqs+uIHqoQ}E`;feAO;cXx#g{rN-M}>RF?#m7b@sElu$mMG_}XTGr@Q#"
        r"@<^))x1|U7kaOQDUDU?0W~5ZgbIg;2*i>{Bei<huv(~oWkjC;Z^I1LYb!4V+K~8_X+=H5MjE73S6hS4W)>iv8<*@Yo4ssH`p{>yqx0VxGV)aL@<UQ1u3|CG+h>A<@>mWOO5_SiAL2aeFOpVR9CW+e+"
        r";ljdoQj=H^sz<Ktnea038*61pt^rxJS>iQuqyPOKTrqD-8s2V=mMtm~b6<6uUrc~{mP4rnn+%0M6b@Lfd-*&9C<l)u_pOq$Hh9fy(lH+6)$Vml4RS>$-a_#M_80-B9Et#DZjf7d!)PpBG6%d2)W+qc"
        r"M!Q)bVH7IHn~>E;YdlJ}!)w-LNv^FWx%LoG@i2c=nTn^)KSc2MQt9W>N2&4M)(=z^wi_SFbxEq0mPaYfTaZz<bT^TQ7bjn}oRBK{w5xcHZ`fHSohC^-jS`n}spoBjf<#_*qP>c2(e|odl%4eR@2AC;"
        r"cJjRUA<gVd`--tJAT3#qw_DN)_G={oE48t#glut<S}XEgYU`(68%>4+rjOK+eE0Cz;h?PIE_)^u?TP=08p`A44VHk@o`$FwyX?K;oXp+yg}GN*2NU$$v;gV`-}Hc_?_XM|YTKL00;?se0Bg)8q_g0-"
        r"Uq&f*QgU_=z66r>1@x(C2OYIna+}uU-F9tQVaCY!x?oF2FUKTaj((ELTjyWR^2)SsFFxQSzn3_Y_#~>?sW3?&$oipmus^VY%tUW+BYOaRGar+7q6h?KY-LUPIC9SJsBD5!`em9b`oMnqrW;}#cJaJY"
        r"718E8Qd72@?EV-09_=J|1_wUM7BEuoYCInA)x=SHnNQ*EX<Mt7(h>^FO-PqcoZ0a5#iWbASh7en^3y7ZO#HyCC)?~3d^ckqy~S_9NZuJ58|7%6{FZy#DtIG?<A-(@={j9VZSe~)F{bj5<gsw$G=Cjd"
        r"hUb>2i^a{~v<rGDelkmogUMvLWZN|4hYa5(x<;ub6Tgm3qRCcm8ZElRvGkQ{1)0k&>?_I(aO!0w?X805T3M1I?&2$UUDQi*=L7k+67VVEtFoK5^=)$|@jR@nxeLER3D8M<j|-D<{UzIlVxg)(E7XRc"
        r"Mk=|2bo|)J4<lu69WrmDX`q=I<Zn?8db&4?Li8U!o0^^9Ao=(#R2FT3UgkpOBoxv!r25B!J5XNvif>sda7!G<UaPy(LR5fub`jJNdYXIX#4|zNU+Ky$*@23Sm27*UCs6VS{fA=UY2dABN*7AS-y|pX"
        r"ddfg}XWb+7B?WBtHb8mV1wKbo{e5$_G8x|M%V<`~ATM<$u8=SkD&2Cj)f(l7C+1+e9l!Cov^*l3RSGc2K;hv9*j9ZVjzx>4ldZ%T0c3hELVX}MkdDjpOJtTgRb-G`s1RR5R_PXADjml#AEU}LsTPuP"
        r"@}~Ox7~06s({+ZQZs9ZeEZW7|g^Ekc{BHJEx<R7ejS|^1|I%wI`S>(a!uIp^<h#hm+mmBvS7opy<~ep%gy4?(m)wRIxa`mCjtZzH-K`(TDUgB&qq)%B&uC9ML9Zdu2smjymNZ`wCU`0Pz)i?*msG|="
        r"HKP}OBK@<Ub{i;~j|bW%QAxOIj+f-^$92=g>F>aFb*#8dX4~E5{c&9=hoB0ofI345|8@KeZ!>$7L+B7bW<1CLhyqZ}+KlQ!eQOozB)2rTuMo;bl8giN3V$R!-YxW1G=NqXm%krrRHQdWQAh|>P`2W5"
        r"dj-4~L-7);v%F`HH`tj_Cb(#Jkh=Sh*ClpR2D34U^MiD(wgn#rFB*!P!->E>@tgEgYD$(bWVocZ-PSxZP0r_rUlV<42{D_i)MJJ#bzz_QDBH{iJw!|-xljpSiL9_{Aq~5%%JN$u;Ad`)ucQgu4t7Pn"
        r"mAe{Y^^rHy!SE;}AQDwag&@LcBzM|tju$(~DO8g;B(L>bc(#07FWHzvV6N4Y43~cV&EE^H;bAn!WHRe#@h>E&^%$jyQ27%a6_IZLnLHI4Sl1$ys=PMoZ*$&(q>8dUJ2_=`Qu>K!_>5f?eZ$<$CinR~"
        r"ZuOlxM~SWUv~dJ$&;?CJYal%EoFt)-7+DX|U}z>AYd1OnEg4(bC`n$^?cT~tXd^O2M_4c2>Ze$XKiI`lMObexkhd#vc-lg`IgqG+=ecQiJ|3+GpPmz6fx99K4TZjX0{&n&C%w^eEbRWWlTWdx%bWE}"
        r"Qg1CVRPme>i%2`8HtWKxlOR3~foy`BSydSW6~r&ui6b<ooWR-bU2s`U!#VBB@?KR~V~5JkT44?%wPcRX`*T2jB`%VY`e?jEX50|zoqM#^;sx=b3VaCpW4xA0ok<xdHIVGxPrvhP5N<VA8o>nNmh;qf"
        r"5Yveeg?SAUXGI{d%-2e!i}bBH_hDjc=UHpfio{rh<xMU(5|ts4AR^^WZZ&H1VI;~*fRU&ouTS1s)1*_Mw3Z+R+FFt1A8{YQ@O^=XW(RtgZ-Cj>21znG<Ob(cN<(MyTXy-OdN!pz|BDQ^+rnE>oEIQ|"
        r"vx+iMdiN!}5c(q1G@I1bIovB@g8D*iCW%G}-VL)+3Dg401SXQ-=z!$QbJBT&lx{-9-Mm|AJiiRhZLG9`7;!`7fpgj#@QY|1W9LCZ@X>5R>WNQyhC7B-(ATmyB7$79!{zhb#u{ZLaDh=Nh}6&G2+5oS"
        r"&<uRk?k7xq#TqKVeFbVGzTgJF_t3&@NgwdFP>{crsS;y-M%7`IxF{&p(?XS5xTD=4o{0ANs#RV2AFp4vDe~jzW_hWbhxmHRZkA1Q-ZNdn|G-k|1vzEEixFE%8miB0l3?=&3I>-lN>a{Dze3B24p7U&"
        r"N`BZap2(K{QV$ZXi4#@kA>@u#Moy|M>LkwKSZ@#^##_2hT!a-?d6Wwx%w<Y#2tq+}OIsPuc^xv-x&));Te6b3)+D)UpRFk<39m$h#93S-Famy>7fB{bd#e3awz8Yn7eryUxFg=+jz&G1jZ5t^@Iyp!"
        r"k8Ds?<(^%}Z|t1tA<klXpo7?hH@_+sG*7%|_3V*k6Z(xZppkzS?XLXquK-73hWw3=@GWhtnwf{v_5YWb1w~$&H(j)1<eRvS39pK}Lm^Z{wxO#@yVywID(6L>kG12^Q9Ml5ezE6btIWtQdKCyVUy;oy"
        r"14r<G<b<A?C(%T>huVuu&_1I)?VyLNy8Vp&;1$p&=xo-aoCnLF2-m;h+fujZ#UZ?kHx=cflbsLM2cM`e^RRIGYI+sTgNghpp7p;z?QOvh^0LHZE>cE8SCIu(1EHS+j3(k8Ruk#4rO@9}6>WW!0<YDE"
        r"vVlZf$EDAYlKXfBEHOj+^fTi%K5a&kJ!l*L*IFQ-TFSbBO2ADtN+jUYz9_QINTMsa0eS3Vs4gU#-IVrFQvfOeJB?MivONvniQc%VJxFHhGP}IIO-0`LBfL57D}Bx5p$8uX%fx+omIc~z$={RkF*_fW"
        r"ldPVMzxmo~71bUhhFJCx*^GwKT&N&wA{qV}eq~0GC1@i)Y!8qbJJ^~p`S1*CD{nsBM+r3-(~CS7D)SGrDfhE#lcD0Or2I<yYFyQx3eQC!tnetw#`|oCq-la`iubsfHbyd*fos_<a3^sUzYet2JFx>o"
        r"A^%#HV82nEhNEyfH@8*VN``glAAH@KF23Sb)>_$HPNRRsEnGdY0*;%%2^B2?+X=F-ZMHH{c9<?6$!%(5^uuH9dJr$F<HB}d=~dV5yplRysGT^5w|?pD{7bx~=aky09H|`mNIsySShYt0RXU5}a3%c>"
        r"YtC1bvvw%0A$q_H?VEI;?Kl%JDoHe}JOcyjtskiFxWHS}nfQio(-YzubhjRvok@FiUN+lOFvg05xu}KY<1+5EB+Qt=D)Bz#KA$Xgc$egsL{LM&h^c)HPKgD0j?`HuSY(%j6sa;VuHbn}#>n)|!8hVD"
        r";s;*py+$AM7f{_=FT0Q?vOqRtCIm!x{M4$3d^kVqBJSaGfmhmVR#gljdF^H}$>>jCizX->2H8<oJPbsm@gVCrK4mRH7#5(x(rG5?Ma&WO6h8vxZ70eLQC3IUPm(1aY%#{-es(+A9~<M^^7fzMbF#00"
        r"!<y(IF5s_eo9HL$q^Fgo;vJ6DmO;80D5va%!l;g9|FA$!eJN`ws*q+1Hv+^X=W3V@tPJQTdwL1mz;~=kFb}nqUQ6_5W(#^lx@AQr#tM@fx{N#OGo(lMgomOH4&lw^1g_aWY>8TuBGzcFrFZ_ub?jPF"
        r"KPT`jEt_$lE)}QYsg)I)m=_2}4w+Nmt!36Rh(@h&KkE@rvbxAK4-lvD3M1Y;LxMzE(5y819iOCXZi|=rqP4;<246%tt}ZomL1uYYbQfc(nVtA$+ITpvC(^U<%VH2|J%v~lEj#I0D*>;w^Fuzo(N~lf"
        r"m3xy@>M{mSp#F0EmKaXhWHCugcVzGOng8K9+lw7i73c6K|0TllSF^jELN9R%o91==+Ww5aN|T@S9RWUyzETpzAFu+`$SQOduSc<{2ad}a!J5cE|Hi&eN{XtGS3e|M(hOXhmz7&x0zdSvlsr)u3h*g-"
        r"w7lPJz6r7y9fO%x57I&Axq-(T9pJNQghOpC_pysOjgPzA(8qH6XC(t%!Ikvh@LIIOuMkB9-!dw|14+Lf?Ql8kZP=YKMNQ=|$Zh4Wm<MCET%;pfjgO$&s0JSIPNBm&CMotP*&H}-s859}qQ7)s6+9v{"
        r"o*2kMBH)+ZMN;e;Ji?cgzTzX{xRs0a64&uOqoUlh^0<=yL*8>|u?v54=b|t97&sumYai~Z|0Qp|uKX@8{EB5{frYrUolAbzDx7|GLg-1ycBPdP#QygFWQ}l~JY!E>8eRuBGb*!iS>PHe2#@R#(irW>"
        r"zfzhwiqnIV=SnG0@n-uJOu>B<lUNOkBs(YJ`ktZcH2$76Gw;*3;x;VS%aEezGR|Y&fYxXno}1X&*-?C<SG5SW0-8XsYVpKCzws(#2+6B#!Z|&sSy$OARI3gxB&I`g<3IQ&R^xNla0rolOiSL%{*$-("
        r"P1!7(!2Libk{6xCH&Hv(8IST#7v*T8QJS?uPe2WvCeP4w>^AcgUB3CMzK=V}L_3B=ix8Np#llCi5Xah$APcI3fBF7{Tu|7ahU?-l{{O^mvQ>XcyUX4;Q|n6JqOF*k9`K`XxTe1qHTZI<X?2q7{D~jy"
        r"6Cgu$!T(uBAt%a@QECrbh}7Z_@f=**xXcTYU#5o)5)I+5ehE}GUAl2EsDSF?oBs0RJeg$Nk^TPwjL{2{$!Hb6Y+iyb@}w8^E&Mx-v(}KhvKclpCc+ER3p2Y2n4%DVtF4jF-9ft!bMZY?1y#bQ{B>w+"
        r"*-3W822>wUw=zKv+&M4}-b>Hug!5s)q@Zu`!O%!3Dh$Y;f(GJG=1kaxO5re*h!(Ka0y0&qI;YV9zKa@C=N`-u#>;<u=wIR<T0kn>6O?2;iLX+2;K96^7zTIk#h8mys3~5TF`b2yE|yD9Yd9`t*M*8$"
        r"b9YAD$v6HE9fL_$6J;Ns&wDHVvB%6S7Qj%nS*CkwI|OyY&qNiJ2fy(j72)KNsDL_vV(&o{@M7~YTt_u=FVp6IV4{_eOcvL0FFRgDVq|k1gjB3~vq-9*Eb08Hq{Ru?&2>}@H{~0pH`KE0;;*78V)%eb"
        r"pov(Ba^Wr3|GZ*qayB%K>_S*si4WR2#8lXf7;1v!JjG}LI`LyT8ZR?;atl1Dne^aC_HVh7K`0c3;|A9Mn18XzjB?|NMt6wAP3?M^NuqrAzrUrU7}Ok>w5y4nPyz)+L0sGH0txmITn-O0y5dKuyLgR{"
        r"*dOFhW<f$w{N5ZV{>3vTA!CgBdfdV;hSQbh$+O7;WdnYV=AnkTmga{U=q?(Bhu8z~WMqo6xSUy0CXW+kMMZHNT^GS<53I0DL!`Kc8sT&+Nv4F3U)aTQcG-YJWj1`n>qRd7)$S$EqUyK`A0z!^xnPLm"
        r"qvi!XUs!_SqNX3KGON#`!jeE|qPfz=N7!LFAcBxbIbhurA;^itd42iJym*zJA72)^<o5)Wxuz<4cf80@{^JjXrl@FyKnSCsN<HH=PE|UhUP^PNK+m17Q<d^Ywt4#McGjk>{;a3zce6dP;+F1Hr`GHG"
        r"JT5rsWA@Z$n<BHi)_5lOSs%%x1M8|8(<3KF_u5tMJJesT>=pC#?}%&Keqj4M$G%5ik7(duUEzM5=&`ii*!WYC9aaSWPRMyBE_q{umluZmImehJ?#P+Q;#*f`9DDv><d^e2p~Lheku7G14!nH!S==OR"
        r"#`R5gZ$>WOe<as`C2;*OzTPKTze|z*3jEpeVZh7Czi(8E=D8n6ZtDJb`I`OjMmAYd@%oAamm*K+%v-uzW~F|St&=}peRe-`<Mv!5M-8|WS7rl5|7kEVZjsxYwfosgaf7P7?J#EFgSf#p5^nD=uhdVj"
        r"+d_Xj{9a_1t(T7FesM1@y4tbRR|nsXJm78ht!jstaXI&W{dzR>t+*0tV<)t&jp|PxQ?g!@flni!jGFjg@s<zcKJ3$zx<0=b8Qm`NckGhOkxx5rZW?=JSDc9MGqZz*>W6M@nyJv~JCRq%ZP|Oa&ZD^N"
        r"Uz*o^zT;zDtCE*W5xgnx)#0t1=f$0hESGcJGVe+e`B%Zh2@h&Ki%j32IcM$dui~QD9I1Zr^wqdVbBxqejgCh?ytBz$YW}szbo#;Q{>+Xna6G0`@S7KruUqWMC>Hn>7t*^`f&5>$#l>z&Ec&nKT%;$X"
        r"bI9=rdm{JUHCrva{UUPq{@^9Amz<A#vAk#Vsc$w%_B>azYPUw4B7YucE04q-h`dv?>9+Z7Ze)$auNM40@?sncuQapr-1x{>1y`YiA1_7Dj>?_?dcPNuFQy&a%FmyRthu|%mQPDpL`D@|UL)aMOk{({"
        r"Ie#S%xfi)^cF|c?TRe|^ecJ!zXrCLAQ`_el^de<)WM?sB)!<w^<928pPsA+V5*Ky(#q(b^&c;Pu{5ok~|D|!RA}bf4eYY>N<>y=pRWe<Si|UdTo_F-VI8x@vwCh!O#+~@Q>+8G==i}Tp)Wb9W85!B8"
        r"O@&>JVRzi1#8-80klS&mcKn|7e&pG>K={CdMdwV3>)v|txjAh&L<Wx@y|L+qd2#8-CoSnx^K#s3bY}78A1C92Bf5mt{_A{Xdd+(^tNeHt+2Co>^pu#faqDx;sW@%M;mDT%ui^6Wr-A{auqYBjWK;-A"
        r"<O|tJFUiUXiD)5vuk5|Aab1^d@0ppA2zix|WHv}fDN>P2NrbO|;r!0;oaedV>OK^2juZl$p@xtbR5k!RWsHK{$)m)%Bgu&Aho?{4_oC&&_Bu_8K2)4}_j#jm1db0i*OX97km;Hd-Jh{YjFmrQ#C5d<"
        r"Y^HASl+o?L2J%~;Jo8>?8%Pxt*xLn13Qbmq&o-j*fWsoqP!KYBvTTX9l5o%4Pi~&ONMPu{(?ueu20SJDp0jqBVkY#G4yv}HrX*v896K3Y{FmQ8Z%%}x$JvA`-*|#0{kG%<p+dN!%NQzSL_)Ls22;DD"
        r"6OiJ$yVu;d5VEGjJ#ILLqw7bj5B=Gt5becK&ywQ@=H7&r2wM_hPS*qRnJ_dgHg%um^Tr$oX7@YFBaqp>`^A77H{5wJEt2Y-29%Amz*-+K$n7N`H1{;Zz|in^*T8IO5o8Rsy5xZk7ygSC^K8N0(%W-&"
        r"imlig{O#A9f`^dEyU`_7n1xzrx_?X06`;5;9Cy}C1d^NULPlf_4rLKE^%oxkr@xE9id!S#q3PyM$0p2+QX`4@7a&iMZxZ{F1Za+KrSq-R0)afIifZ*r$X>7Qe0q}zXN_MOn7t<9c-B@fIX(_!R<7@#"
        r"=1xUE?fm)P5*KV2u$u|%C<DbO?l3VyM$6}31Cwek_~LYMLcDb;&d!S24W`FKActqgotj&)mcOeYqSYHZBMr6ms-2*P-PM^Ty%f1+R_Wj5H$xu(v>==PFdQ;1kGLLv6-y-UZMY6+0+p?m_3Ww_?C#Wt"
        r"#MWHYOWJt>zZrwA;U=jsI~bToi0xty+30D=cT(eHBgzwnn5MRhp*l5A)W(VkK2s*XrPn;5&{^E(ZE_m$$#xZoeJ(*l(`EPgE03Wzx9PCZo=TXw5K4Y<pc&&Tn-;UwBGHhtf7rJq7O>X-qi0PtPErS^"
        r"<cQya_bUN}C#P<qBT>{+AoL#A@8?@Pl9z(4-Aa3@cE&*WuFz8JQvp~<7)u|Z&VYM_-h7?t7#Jp1ar>P9*CVpcj?sq^kZB%Us^b#_Wj2R>$!Ey0aW#PYyhj>jut$f?jFrKQ-e|)Fx)hk`aQ;hEpo?6y"
        r"#&pA#gJ3pm(y^`<2bBJ!(PdGYICVT;R^9#vD$qqovEK=St}LaHrN>byG#9EYD?|i~*H!zJb(1m6^hDj4k7@W?vXjikOo5Aw0}HIm$++VD-b=&82pAqI6voYwFny1Z++3L(_|>Ro)cz<1-#2XW$&ty>"
        r"H6<Ed%9Dvqmmgi5@=QbW1?{L**BjusBelEG&J|7^TzQg04h09c&$&HvSKx5L(Z0{^6{r}|=eTq)8XI=lZ7DE0!+ix0i`Jqr<Wc!GzO|eHZr&Q>i{ljduIf=bYgdGEA!>E6--n_`ip6OE0tIipI;l`0"
        r"Vv72IRCIpuIOD(o;U@q2oA9}hB}>XS9?N)<*GM4`Vq+LXiS>iPu_~DFCY=BesQcQt`*YE_#h*1~%M3VnPYQ*NI>207ie0f-KE%_9PH8F;A*)|*BSJkCZN5tj%df@b-4e=Lm!%r^vd({33`)UO8h*QB"
        r">v(jmv6OzQmx27Xjf>~5Cj**q2_4fYfccARg`Te>z-h<X=`O7_d_pOXwLL^Y&I(~4&L5ee;1JgkqmTe+AD^)KS>XiZ<u=-m+Zo_LSG!?R>4mM}NB`rT2O{;PqR^WRyz7>I#eO0RFC`UncGKEHi)JC0"
        r"N!?j2lQ{A0R{0%FRgG!pN+`p76{HbbcS}saKRchj<%=2{)#tuPc*75UnN^oI4=hpY)i3V4j(;Xz89wJLh3(5N4dVv~K-b@hPDw8nDvV>ci9*?^-S9QI!6X>l#4Jv&R+4by_LA0s<P9Ky|H>_{mj$<z"
        r"{SS$<<zs(UV(n~e7Ft`cwK>NWg5_^sy~}4qu-W*D@7@&wOuwm?%w0%EBf9givmC79zk59Gli|fsW4!eIX<iygUA#Rm%AbR6*P4T>*fMa|LQDIo6$R2XYm(*6{DA8C$mikoFevGH=aQOYfj?NZRXz-p"
        r"QRCPGqi8+_qgd)|{oLF^<n{Et6-NM4Dou}Mw36U+{rXQhnhcE>f4tAi%0gi=tw@$PHaPHUp-c8$5VH0gdqn#?VT=UlSn@(5__TyHPS{^V(bE~L^IVCj7ouinl1>7Jgt9_a$wAmlWZM06CJL5)(uyi>"
        r"=HO)2rqswABkWi_{OOB#I@~vQv23Me;66!3K3lzTxY;4h8<m`l?W?rgO$%B0&aUzHE~|9#?J7PR<d=)`NlBUIl0J}UJ(29tm4YKhxX#()4E$N?HV+3<U_l_!GdD04ekao!E?$d(mvhSeWVblnE1;Cw"
        r"p<aX?(bD;1Gx3n{b3gC%&{#bEZP=Vq$sIYFwEqkKR*naJUfcQT=RyA;P5xh|VIVibB@nuhhA&5Qd$;YSAf7peOYo&FZg3kAqf3oJxVD<xa=#yZ+|eRJZ665|!t6N;@=h?TPDMK66Am&F@4kP!5DQMd"
        r"Y6RIf0ycG4EUP!Aqk6xzp{m$3s95T?ICh=_f@I>)DwZNN$TGWEemorK%4>|ace&#IGJQvv1wSle^^Nye$b^9{Nl(+5T=Wa?<t$6g#OfCnnc!Fm96xJ!NtB19ovE7AHsK0ZUofHmek>O+h$!vkXLp8Z"
        r"lh3>O#R%Y+)fQ0mEeRZ(=Yx122IHPjWsXVYSfn=R*_l!qgD-zNI_<R%gPL<!D6drXfNmi5L)x?zo~Nx}o$iQ3?mQ)<AS!*Rz35{p6&M9tN-57eRTGf=n>>A$rv=PEJ4n^P;fBt+IeQ{#Lf}%L8Y$XQ"
        r"AC&V|cM?x0Kp@RQ$A|<w4CZ+#))46f2>}A%TTeTKGJ(rAFe4C&*1R{x3DJ1xoQ_<b&Qthua%N92RTk9yKDAAfEJGc`G=0%uF{u2$UO4|=7|Of7WQb>Q#<%e&Ck5>a;9Vi}JHwDPG+)_ewM<9GOQI6-"
        r">W&m}`Lng}GAS6@6*hTlN}X{-@9pr*g%bQ^en>s`OCV^ew7gi~5d%B@MHP4dN`j>&+0Q0Ss_>-jI%`F-Eq3!h^m(Lg1gfu8$<(A!xY>83^2bgKF#M!a@55yXJv8BM-&}8@x_q;uGJ_E&CpO8gZG=L|"
        r"bYc8_W)fbBt^S*)%?ver_||Ed0}&O!Q>zHLqZF5%riw@q<_>)}8yC2W<UTp}_ytS!D|#JGKW_>3mphq7<Sg*dAtyzu6Tx^O<B9GUa0mT$1-s0c=TMToCg)0j2g;SGZ-wL)p|tjp@406MXdWoemAs=6"
        r"hL<Oct~`rDDw$O}&yOXz?7Qy;bJ%;Vc~TX3=~z2<5WARK(i@=oQiIj_s5PYM+@M)=x{t?)#8^%S6awwQMcR<9QA~E^5O$1tjz#+^gL#Bp6hE!<ppz~e2g|8b@A{<UxmM|C49T~Fd0THmVEqMnS__Kw"
        r"&80w#8&Tf#V?Q+8R>uj*7UGebj|mLxh>MrC`}Q?eK$v@mH4>Zf0ntx9S0@;xjo(($%(UW{Q&r3yX`Rr2`+e*c!+V&%`jSA<jDW0jRe>}AcES6J)(K_760nx8OSVv|#vqwWZ<?_Nm{Mekv3he4T;o&r"
        r"l2=B+F}8<Q>}wu4+*TK1PAI|%W)9Cqh`=Yj;p3D3$@qq!xWq0VgNxBGqYtU)p%0Dvt{&r87|l4iKG0N&Q6irXy9`yL)k;OK*QGKz{9U7Zs5}lnEs9BIO5cX-IaYybG<M*vaXW@bY!G!gm*#(+FMwY~"
        r"#nx*@nOLBsYN5_=fCcxO2kDAq&~*?0f1f@*!-ImPRI89K%ok;Guh6Z)S_yTZHr^B{=q(n0yXy|<x6$4Ey6ys*^L}};tYmC1c*N`RsuudFVm<bmwW3+l1sb1UCs2{$FYT;DIm*Aho0#-A6_ak0nUA)F"
        r";)VsSmwjqDd^DZiq!^^YHEBV+z6+%|`2O!y>Bv8BJpJbQE3FX-sBe-bFU5fU-S%%$u>{OeA9@t}ECF=+7}@A$QsIlms!^<HJV+_dtFV*f@S~PzMn~RLbcy&>oV{I)qC0JO<rr1r4=&2*noc6fR&(lw"
        r"k6FQsXqWZJj1(Bssk=@S=Z9vm<;c=%k5OdrHH!q{ToBv+tjF-bGCbB~(?A&@!Q%Un2bDaYnCN-ygj7c-#@GCIeyP=tG~(~K@Ba)#=7X1)&KTzaTnf@VVUhr2lwF%K?+o#vRE6f@f5v(u#W`1-@X!A="
        r"LYj_*7h}3qz29|ggyphJK0LBTxN~u{#WXY<WUBAX6L05$4X<x^ep@E6+wGklWGAEM9^%6(^HNY7pB!J1Xn-}V2N6Y%!%+WvcsXarAN#7+V{QJUpvS&hzr7D*!ODJ9&0Qu2OBJ6J#zYc9ax=<GYQGyC"
        r"I_6q^Z>k=}`8gj;oQi-v!%;@d@??z6%JT}jPl6Wi2#+1V60zFX_SMF@95B?AT<HlbhMY$_ZO*mbI6;u5?r*3A8-;qd_+|n!E}z?R_Hrofw%<knd7sU{+!`DLf+^U`z@yo9@-9AU`n{L&h821m)IINv"
        r"6$8Uw`}fmtZ-c!(qhua!4o2oged@ZEjzVYdZ;l8z1EGjfkLqe8z9?CK(dc9Za>|)f)o){Pign@<%bG46sO2ivJQReUXX`%J7(_t0iwbR%CK*>BUd6*S5y<hmwv^UO7Ngm2EC|*O0{24F?r&F#I9jJt"
        r"MO#aTt7b!qx1ub7^0``K@{|L5PaHP=+m?bm1%-WO?<YXcexYgSqs4eKA=6)GM+_bp5T5I~<&JkV3<aunNN{xDfYCs!C0ra-{7Wm6fkp4?!bGlFf=7r1@6L@PykZ&`VQLr*0atU4mNST$^5YBjH4j&?"
        r"G~dWmA92OZzu$|!6G&*ADOVfMTaFx>gf{uvKs>{zao3zy4<n3+m04K$@oWF8rul&oc-2ol_ThO9$gn^4JIJ38Ih)zUHtJez%#a-FCS}18=c_hTLo!z751AC6jKFJ7W~U|odg4rgYk9X^CU8Da`crrI"
        r"dxwqVm+N05E&=<&8H2Umg}~qRw1~T55IQt!;?#_jFrar-HoYYsHh5TUr7x#KtU^Mr4o40ccYgU<BYGB8b45$d9Y|oH1HWqi{lSu|VDS+>Uks6z^&1!TLq)|G3yNabq2aC9qE4+UR<Q2@navywQ<my!"
        r"NxTJGl|_8x38~o3L}>0E@&M^#&0GbIa6I(~Nm^z%;174(f@YOI3{MiBoF<~6EpQ`m(5wheCK!#jLxaH5M8><vCJi{R$1Yslx&f9nQbrM1%z)zEm=SuG1X>wKo?akkfa1R2^vo0K$ej3kvS+9Y?p8FK"
        r"eUOaAvY@KXPa*jbJd_Pv1rcET>d#DlSOy^di}NP`JfPCxdUN0D3ea8C)Z2GI2?RNtY7g-bz&GO^>+~|2xOl4M@^AK3m^E0UCF`a_%+;LfxH?%pmO)_U)ON!$!xZDXS1FJ|&DlkzU4eIn<+fjECt%Q@"
        r"7lZ@l(YO&mZ7v>3hN9*iT{eG9$f}u?`UW|;zi=<@=9(umFz5A5^%bD>pw6X@#sDZW`Raf3ECr<}?0CUH1*i+r;Kmzk99|!L_hT~?d1S3VR#M9FhX3lDi6lQ<D$}g!Q?<m&u%%x?rCv}_v}`}x^RE}t"
        r"m-7fZx{xfSy)4t44hGrp8fkgRSis7)o7tiO_I`~&@c2LmZeKjIudC4l<n|n!3ov)bl9;ACy4oxVrR3X7{dC7Z-|7<{-a*Lr(fH{#^%T$>{CLMeY7q9Xx`}<L55YeRzlYCcro!D9EPqsJiZGVEOGD;L"
        r"B6<w4#4){bhtT11-i5wcum-PE!Jr}(+equ-$d5vPQ^hgSWFt65VES@YoCrakMouc)1~6tJ%cg%K3xnI`uT8CmgRZJo+K<3Ay#DIWm%mq2@aAGgl%`e`wp2<9u9XKvr^x5q-Hrk1%x26uwId7zx5+cl"
        r"6N_-oKU?8+S`^xq2?(rTDuBy+=4>8`fp8Sf6Gd;P1B0icbCGK*oTv7$Wr*-b`*Y^m%R^;I`j9(F3QWOx3E!~O7U?J#Sj=8corybMFU=adB%#2|>W=vy3Ydish%<jEf{mHd$mV`KocCqrIMk7hzve{i"
        r"|NF<!e|qHBBTCazCroff%r6i63M>z;yokkvqsOVfU5LZ1S}D4Pjwtx>cxY$eXewljb1N<U<D|puH;%KEMj=;}a`-!S8+^C5og@4>4CrU}t;#q{0#SLxN=d2+^%iY-PKutyQL07DyL0jQ{ky7dh_eG;"
        r"By2FPjznNvMEuUm<WTrizuVsas27&o`aI<-O~jQxMiKW*g~)oHJ}>-C9ENq0%)J^j;5A=<?lt)kEP8a*gQ3|C#|y9I$26(KXjtgtp+#@FWMZiPRKyFPg;TEf@r0wYK;!QVL^;&?@VAovcMvv`gxM2A"
        r">`<8Y!z|e$685`&S6vUkiD}1GqAokTU_Q^7WjvcP-j+JF=kCp?pu2yDOY})T67!FxmdTd_GnM-|SyUd!HfvN1MSL*GR4MuFBL{e7{k86KdKN_HUDn9VNyE7V&2aPeEmU;AxGvQ0gi0xXiJI*}pmK2!"
        r"LB;kGe2e-TnPGbyC*DY>Bo=L*5!!1NaMCRlUzRvOla*A*Fw3}t68bQda6ck;=;V1=5#d`_9(6;Bd-wkyEcd{#=Q}KZYUkkA*$8Vn`U^N`z7+Eyk^&NHPZh1quOL4G8tyWOVxU0b9s6RyXc(9J8{h-O"
        r"-S1M02ZHdTic4ahyDiXu{WQ<P?FKD{e$5n4f2`v8xSNybDi+wRrk^TGgl@rskX!oUa9w|HiR&;CtM45vl$uP&|4uwPGi^$%oUZGWo{{|*jOjl6E%Ofn^}uz`JI5-)z-Qe=_%Q)(k9}zj;tRrX-PE%^"
        r"Z)udD<|=XY+_#7H;>`4vsafnRq?0)FvK!MC*kxFkT2aMo<m-o@h;t|Ri52kEC>z9al-_^Ti0xYk88?K7kanWuLhmDaoaedml<YPNJ*lm{1ESr)BtRa6qtwbBq`U%Q*G_DI{_5whgD>!LTH&V;_xeFy"
        r"-dyiMWj7W_k0>AD>i`<1P6le`9m+nN3`d48_oM3WBvTS~H)!CT%+LH#NT|NE^iZDyu_qjAq;&dm7FS;@i0@FQR6+eYqi1+6NPK^_cP}_sIw>eoJ%ZmU=jGq%zJ!r?CdqF~9^sC+uGz8*RLUhQ2~8Q6"
        r"!x*zDnELz7GhiR`XPOcjg0aU{X$~hEu(zQ-Ud1K{U+QGB$gWc<$15MxVvXv=U+>of9kiZ-&T3Zd`1CX$4chne{wa45<ie5Z$N5lKd!NZLd>eMhF&vUS+>auTGd5yIV^GTztRJ262)}84-IP4uf_u%P"
        r"bdLOa2ny83YD{l8f&SE`db^#YsP|<1TD{y`C@E*7))cTrzIw$iA-;BWAbr4=ykz(v8^dqO"
    ),
}

if __name__ == "__main__":
    main()
