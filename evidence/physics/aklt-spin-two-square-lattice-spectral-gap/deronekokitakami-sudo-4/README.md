# Spin-2 AKLT model on the square lattice: certified interval [1e-78, 0.01593] for the spectral gap

`run.py` proves gamma_L <= 1593/100000 = 0.01593 for every even L >= 10^5, and recomputes the lower end 1e-78 of pull request #329941.
The upper end is new. Previous open claims: 0.016785 in #341800, 0.017372 in #338046 and 0.01863 in #335400 (all three ours), 0.024782 in #329941,
0.027311 in #308146, 0.027865 in #300677. The trial space is the one of #341800 (new coefficients). New here: the structure factor is bounded from below
by finitely many short-range correlations, by reflection positivity (2d; it replaces the enumeration of long trails and its tail), and the block-state step
weights (3a) are used for the exterior of the 3 x 3 block. The lower end is not ours: it holds for even L >= e^23, and its code is taken unchanged from
#329941 (Samuil Petkov, Apache-2.0), which builds on #300677 (treybeathard-jpg, Apache-2.0) and on Aronow and Lopatto; see those pull requests for its
proof. The interval is a bound on gamma, not a proof of anything beyond it.

## 1. Trial vectors

Omega is the valence-bond-solid ground state, P_e the projection P^(4) on edge e, H = sum P_e, N = L^2, and

    Phi^a = sum_x (-1)^x S^a_x Omega (a = x, y, z),     Psi^a = (1 - tH) Phi^a - sum_p D_p^a,     t = 33/40,

where p runs over the 2 x 2 plaquettes whose lower left corner (i, j) has i + j even (half of all plaquettes), and D_p^a = Y_p^a Omega with a local operator
Y_p^a on the four sites of p. Y_p^a is a fixed rational combination of products of P_e (e in p), S_x.S_y and one S^a_x (`WORDS`), summed over the 8
symmetries of the plaquette with the sign of the sublattice. Every product has a P_e on the left, so the range of Y_p is orthogonal to the ground states of
the plaquette (the program checks <psi_p(l), Y_p psi_p(l')> = 0 for all boundary indices l, l' of the plaquette state psi_p).

Psi^a is orthogonal to Omega (Omega is a singlet, S^a and Y_p^a are vector operators, H Omega = 0), and Omega is the only ground state on the torus
(Affleck, Kennedy, Lieb, Tasaki; Kennedy, Lieb, Tasaki). Hence gamma_L <= lam if Psi != 0 and sum_a <Psi^a, (H - lam) Psi^a> <= 0. With
n = |Phi|^2/N and h_k = <Phi, H^k Phi>/N, summed over a, the condition divided by N is

    (h1 - 2t h2 + t^2 h3) - lam (n - 2t h1 + t^2 h2) + J <= 0,                                                  (1)

where J collects all terms with D = sum_p D_p; it is computed in 2b.

**Locality of the first part.** Put chi_e = P_e Phi = P_e [(-1)^x S_x + (-1)^y S_y] Omega for e = {x, y}: terms of Phi away from e commute with P_e and
P_e Omega = 0. Write A_e for the bracket. If e and e' are disjoint, P_e A_e and P_e' A_e' commute, as do their adjoints, so
<chi_e, chi_e'> = <Omega, A_e^* P_e P_e' A_e' Omega> = <Omega, P_e' A_e' A_e^* P_e Omega> = 0. In the same way
<chi_e, P_g chi_f> = 0 when g is disjoint from e or from f. Hence, with e0 a fixed edge and e, f running over the 6 edges touching it,

    h1 = 2 E0,   h2 = 2 (E0 + OV),   h3 = 2 (E0 + 2 OV + TT),
    E0 = |chi_e0|^2,   OV = sum_f <chi_e0, chi_f>,   TT = sum_{e,f} <chi_e, P_e0 chi_f>.                        (2)

Only n is long-ranged. In the coherent-state representation Omega gives the classical law mu ~ prod_{edges}(1 + n_x . n_y) on unit
vectors (one sublattice reflected), and n = 6 + 9 chi, chi = sum_{x != 0} C_{0x}, C_{xy} = E[n_x . n_y] (#300677, section 6). So (1) reads

    2[(1 + 2 lam t) E0 - (2t + lam t^2)(E0 + OV) + t^2 (E0 + 2 OV + TT)] - 9 lam chi + J <= 6 lam.              (3)

Psi != 0: otherwise Phi = tH Phi + D, so 6 <= n = t h1 + <Phi, D>/N; the program proves that the right side is at most 5.

## 2. Pairing expansion

The moments of a uniform unit vector are E[n^{a_1}...n^{a_2k}] = c_k sum over pairings of deltas, c_0, c_1, c_2 = 1, 1/3, 1/15. Expand all
edge factors: a partition function is a sum over even edge subsets with a pairing at every site, of prod_x c_{deg/2} times 3 per closed
loop. All terms are nonnegative. A site already passed by one trail has the law lambda_1 = (3/5) dn + (2/5) delta_0 (moments 1, 1/5).

**Exterior coefficients.** Let R be a finite block and let its outer legs i = 1..12 end at distinct outer sites s(i). Integrate the outside:
prod(1 + a_i . n_s(i)) averages to sum_pi b_pi prod_{(ij) in pi} a_i . a_j, over partial matchings pi of the legs, where b_empty = 1.
For a quantity F of R (multi-affine in the outer unit vectors; it need not be rotation invariant, because the integrated exterior weight has the stated form)

    E[F] = sum_pi b_pi F_pi / sum_pi b_pi Z_pi,   Z_pi >= 0,                                                    (4)

where Z is the integrated weight of R as a function of the outer vectors, F the same with the observable inserted, and the index pi means:
for each pair (ij) of pi take the coefficient linear in both vectors and contract it with delta_ab; for each free leg take the constant term.

*Upper bound.* b_pi times the outer partition function sums configurations whose trails join the legs as in pi. Fix the edge-disjoint
trails. The rest is a configuration on the remaining edges, with site factors c_{j+k}/c_j <= c_k, so its sum is at most the outer partition
function. The trails weigh at most the product of their own weights (1/3 at the first passage of a site, 1/5 at the second, the end pairing
with the leg included; c_2 = 1/15 <= 1/9 when two trails share a site). Hence b_pi <= prod U_ij, with U_ij the sum of these weights over all
trails from leg i to leg j outside R. Also b_{(ij)} = E'[n_i . n_j]/3 <= 1/3.

*Lower bounds.* A step of a trail leaving site s along edge e has the exact weight (1/3) B/A at the first passage: A and B are the
expectations, with s deleted, of the remaining factors at s under dn, and of the factors other than e under lambda_1. If three edges remain,
A = 1 + (X+Y)/3 and B = 1 + X/5, X the correlation of the two other neighbours and Y the sum of the two correlations involving the exit.
B/A decreases in X and in Y (A < 5/3, B >= 1). Correlations of two neighbours of a deleted site are at most c (opposite) or d (perpendicular)
in every subgraph and with any marked sites, by the first-hit trail sums. So a straight step weighs at least
(1 + c/5)/(3 + c + 2d), a turn at least (1 + d/5)/(3 + c + 2d); a second passage weighs 1/5 (the root s(i) has at most three edges here, because its leg
is missing).
(The program checks c <= d, so d bounds both kinds of neighbour pairs.) At a site next to the block an edge may be missing: then the missing
neighbour counts as a zero vector, X or part of Y is 0, and the same monotonicity gives the same bounds.
This gives b_{(ij)} >= (1/3) sum over explicit trails outside R from s(i) stopped at the first arrival at s(j), where E|n|^2 = 1. If s(i), s(j) are
adjacent, b_{(ij)} >= 1/9: with their edge removed the density of z = n_i . n_j is sum_j a_j z^j, a_j >= 0, so with m = E z >= 0 and
E z^2 >= 1/3 we get E'[z] = (m + E z^2)/(1 + m) >= 1/3. For two pairs, b_{(ij)(kl)} >= (1/9) (1 + d/5)/(1 + d/3) sum w(T1) w(T2) over
vertex-disjoint explicit self-avoiding paths T1 from s(i) to s(j) and T2 from s(k) to s(l); the extra factor is the change from dn to lambda_1 at the end of
T1, where two edges remain. Otherwise the lower bound is 0. For the 2 x 4 block the universal weights above are used, with at most 10 edges for a pair and 8
for each path of two pairs; for the 3 x 3 block the block-state weights of 3a, with at most 16 and 12 edges.

*Trail sums.* U, c, d are bounded by sums over walks that remember their last 8 steps (never reuse a remembered edge, weight 1/5 at a
remembered site, else 1/3) in the plane. The program finds nonnegative integers P with P >= source + sum w P' on a box; a point outside the box
takes the value of its projection to the box, and where an inward step from the wall is ambiguous the larger value is used, so P is a
supersolution on the whole plane and dominates every finite partial sum. On the torus, trails shorter than L - 100 lift to the plane. For
the others: in four consecutive steps after a given edge, 2 of the 81 non-reversing words close a unit square on that edge and are
impossible, so the total weight at length n is at most (79/81)^floor((n-1)/4), and the sum over n >= L - 100 is below 2^-26 for L >= 10^5.
This is added to each sum.

*Laws in an arbitrary exterior.* The upper bound b_pi <= prod U_ij and b_{(ij)} <= 1/3 hold for every subgraph of the exterior and for
exterior sites of law dn, lambda_1 or the root law (below): a site of law lambda_1 has at most three remaining edges, so only its moments
m_0 = 1 and m_1 = 1/5 enter, m_1/m_0 = 1/5 <= c_1, and a trail through it weighs 1/5 <= 1/3; so the same two facts used above (rest at most
the outer partition function, trail weights at most 1/3 and 1/5) hold; a walk sum over the plane minus R dominates the walks in any subgraph. The root of a trail (0 for C_{0x}, s(i) for b_{(ij)}) carries its own unit vector as an extra
factor; after its first step its remaining factors are paired with weights c_{k+1}/c_1, i.e. moments 1, 1/5 on its (at most three)
remaining edges, the same as lambda_1 there (no fourth moment can occur on three edges). Also b_pi >= 0 always, and b_empty = 1.

*Block-state step weights (3a).* Take first a trail in the full lattice. Let it leave a fresh site s, entered from p, and let Q be the 3 x 3 block centred at s, ring = Q minus s.
Suppose every ring site occurs at most once in the past of the trail (all earlier sites, the root included). Then the past edges meeting Q
are exactly the edges from each visited ring site to its predecessor and successor in the trail (p -> s among them): an edge of the past
meeting Q has an endpoint in the ring (s is fresh, its only past edge is p -> s), and a site visited once has only those two (the root only
its successor). So the state of Q consists of the removed ones among the 24 edges with an endpoint in Q (12 edges of Q and 12 legs) and of the visited ring sites, which
carry lambda_1 (the root law equals lambda_1 there). The exterior of Q is the rest of the torus with the remaining past edges removed and the past
sites with law lambda_1 or the root law: an arbitrary subgraph with such laws. The exact weight of the step to an exit t is
(1/3) Z_after / Z_before, both of the same environment (Z_before: s with dn, entry edge removed; Z_after: s with lambda_1, s -> t also
removed). Integrating the same exterior in both gives, by (4) with the same coefficients b_pi,

    weight = (1/3) sum_pi b_pi ZB_pi / sum_pi b_pi ZA_pi,      b_empty = 1,  0 <= b_pi <= prod U_ij  (<= 1/3 for one pair),

where ZA, ZB are the block vectors of the two states of Q (a removed leg keeps only its constant term, so every pi through it has
coefficient 0). For each chosen state and each exit (straight, left, right) the program takes an integer W and checks exactly, over all
140152 matchings without symmetry reduction, that sum_pi b_pi (2^20 ZB_pi - 3 W ZA_pi) >= 0 and sum_pi b_pi ZA_pi > 0 at the worst vertex
of the box (upper end where the coefficient is negative, 0 where it is positive). Hence weight >= W / 2^20 whenever the trail is in that
state; by lattice symmetry the same holds in every rotated frame and, with left and right exchanged, for the mirror image of the state.
Steps in other states use the universal weights above.

*Use for the exterior of the 3 x 3 block R.* The trails run in the lattice without the edges of R and without its legs. So the past edges in the argument above
are completed by the edges with an endpoint in R: the state of Q is the set of all missing edges among the 24 edges with an endpoint in Q (past edges and
edges with an endpoint in R), together with the visited ring sites. A site of R in the ring is then an isolated site without mark. The trail starts at s(i), whose missing leg
plays the role of the entry edge; the law of s(i) after the first step is again lambda_1 on its remaining edges. The exterior of Q is an arbitrary subgraph with
marks, as before, so the weight W / 2^20 holds in the same way. The program (`improve_box`) uses 60 states, chosen at run time as the most frequent ones (up to symmetry)
among the trails of at most 10 edges; any list gives a valid bound. For one pair the trails from one leg of each symmetry class are enumerated and b_{(ij)}
takes the best of its symmetric images. For two pairs the edges and sites of T1 are removed or marked before T2 starts. T2 keeps its block-state weights if T1 has no site in the rings used by T2,
because then the states are the same as without T1 and T1 only changes the exterior; otherwise T2 gets the universal weights, which hold in every subgraph with marks.
Both orders of the two pairs are tried. The weights are integers over 2^50, rounded down at every step.

## 2b. The dressings

Write Omega = sum_l psi_p(l) (x) rest(l) over the boundary indices l of the plaquette p. If the vector v has the form sum_l psi_p(l) (x) rest'(l) (nothing has
acted on p), then <D_p, v> = 0, because the range of Y_p is orthogonal to all psi_p(l). And P_g D_p = Y_p P_g Omega = 0 if g is disjoint from p. Hence

- <Phi, D_p> = <A_p Omega, D_p>, A_p = sum_{x in p} (-1)^x S_x;  <chi_e, D_p> = 0 unless e meets p;
- <chi_e, P_g D_p> = 0 unless g meets both p and e;  <D_p, D_p'> = 0 if p, p' are disjoint;  <D_p, P_g D_p'> = 0 unless g meets both p and p'.

Everything is local. **Why a checkerboard:** two plaquettes of the family differ by an even vector. If they are different and give a nonzero term, the vector is
(+-1, +-1) (one common site) or (+-2, 0), (0, +-2) (joined by two edges). The offsets (+-2, +-1), (+-1, +-2), whose union does not fit in a small block, do not
occur. Per plaquette, and there is half a plaquette per site, J = (1/2) sum over the three components of

    -2 [ sum_e <chi_e, D_p> - lam <A_p Omega, D_p> ] + 2t [ sum_{g,e} <chi_e, P_g D_p> - lam sum_e <chi_e, D_p> ]
    + sum_{p',g} <D_p, P_g D_p'> - lam sum_p' <D_p, D_p'>.

With s = (1,1), a = (1,0), b = (0,1), c = (2,1) and p = {0,1}^2 the classes under the 8 symmetries of p (for pairs also the exchange of p and p'), with
their multiplicities, are:

| term | representatives (multiplicity) |
|---|---|
| <chi_e, D_p> | e = sb (4), sc (8) |
| <chi_e, P_g D_p>, g in p | (g, e) = (sb, sb) (4), (sb, sa) (8), (sb, sc) (8), (sa, sc) (8) |
| <chi_e, P_g D_p>, g = sc | e = sc, sa, sb, s(1,2), c(2,2), c(2,0), c(3,1) (8 each) |
| <D_p, D_p'> | p' = p (1), p' = p + (1,1) (4) |
| <D_p, P_g D_p'> | p' = p: g = sb (4), sc (8); p' = p + (1,1): g = sb (16); p' = p + (0,2): g = (0,1)(0,2) (8) |

All unions fit in the 3 x 3 block except the ones of e = c(3,1) and p' = p + (0,2), which fit in the 2 x 4 block. The three components have equal expectations, so the
program uses a = z, three times. The value of a term is a contraction of the plaquette vectors psi_p, Y_p psi_p (625 x 256 integers) with those of the other
sites; the parts are joined through one site (a 5 x 5 pair of open spin indices, P_g being a matrix over these pairs) and through bonds (`bond_join`). A
quantum tensor on k sites with j inner bonds is 4^k 2^-j times the classical one with weight 15 per site, because the double-layer network has one tensor per
site and one per bond; the two constants are computed from one and two sites and verified on the plaquette. Only
the real part is kept: terms with an odd number of sigma^y cancel with their complex conjugates.

## 2c. Translation equalities

The box of section 2 treats the b_pi as independent, but they come from one translation invariant measure. For M a set of sites (even size) and S a set of edges let

    F_{M,S} = prod_{i in M} n_i^x prod_{(ij) in S} 1 / (1 + n_i . n_j).

The factors of S cancel against the weight, so E[F_{M,S}] is of the form (4) in every block containing M and S. If (M', S') is the image of (M, S) under a lattice
symmetry (the program checks this), then E[F_{M,S}] = E[F_{M',S'}] on every torus, also when the two sides are written with different places in the 3 x 3 block, or one
in the 3 x 3 and the other in the 2 x 4 block. So for all rational mu_k the number

    sum_k mu_k (E[F_k] - E[F'_k]) = 0

may be added to the left side of (3) before the b_pi are replaced by their worst values. This is a Lagrange multiplier for a true equality: every choice of mu is valid, a
good choice gives a smaller bound. The 50 equalities and their multipliers (`EQS`) were found by a floating-point search; nothing about them is assumed.

## 2d. The structure factor from short-range correlations

Write C(x, y) = E[n_0 . n_(x,y)] for the classical law of section 1 on the L x L torus (sublattice reflected, weight prod(1 + n . n'), L even), m(0) = 1 and m(x) = 2 for
x >= 1. C is invariant under the lattice symmetries, C >= 0 (section 2), C(0, 0) = 1. For stored rationals alpha_x (0 <= x <= 8) and a(x, y) (0 <= x, y <= 3), of any sign, the program proves

    1 + chi = sum over the torus of C >= sum_{x,y} m(x) m(y) a(x, y) C(x, y) - eta,     eta = 2^-100,                                (5)

for every even L >= 10^5. Only distances with |x|, |y| <= 3 enter on the right, and (3,3) and (2,3) are not used.

**Spectral representation.** Let sigma_y be the row y, W(sigma) = prod_i (1 + n_i . n_{i+1}) >= 0 the weight inside a row and
K(sigma, sigma') = prod_i (1 + n_i . n'_i) the weight between two rows. 1 + n . n' is a positive semidefinite kernel of rank 4, hence K is positive semidefinite of finite rank, and so is
T = W^{1/2} K W^{1/2}. The partition function is Tr T^L. For a real function u of one row (it commutes with W), with the eigenvalues t_j >= 0 and an eigenbasis of T,

    E[u(sigma_0) u(sigma_y)] = Tr(T^{L-y} u T^y u) / Tr T^L = sum_{j,k} t_j^{L-y} t_k^y |u_jk|^2 / Tr T^L.

Join (j, k) and (k, j) and put t = min(t_j, t_k)/max(t_j, t_k) in [0, 1] (pairs with t_j = t_k = 0 do not contribute). This gives a finite positive measure nu_u on [0, 1] with

    E[u(sigma_0) u(sigma_y)] = int (t^y + t^{L-y}) dnu_u(t),     0 <= y <= L      (0^0 = 1).                                             (6)

Take u = sum_x cos(q x) n^a_x and u = sum_x sin(q x) n^a_x, q in (2 pi / L) Z, add over a = x, y, z and divide by L: the row modes h_q(y) = sum_x cos(q x) C(x, y) have the form (6) with a positive
measure nu_q. For q = 0 this is the column sum c(y) = sum_x C(x, y).

**Decay.** C(x, y) is at most the sum over trails from 0 stopped at the first arrival at (x, y), each departed site weighing at most 1/3, or 1/5 at a second passage (section 2). Consider all walks that
remember their recent steps, never reuse a remembered edge and weigh 1/5 at a remembered site, else 1/3; every trail is such a walk with at least its weight. Multiply each
step by lam0^{-dy}, lam0 = 733/1000. The program finds integers f > 0 on the states of the memory and checks exactly that the tilted one-step sum of f is at most (1 - eps) f,
eps = 1/1000 (`tilted_mass`). Hence the tilted weight of all walks of n steps is at most (1 - eps)^n f(0)/min f, and the weight of all walks of any length ending at height h >= 0 is at most
K lam0^h, K = f(0)/(eps min f); by reflection the same holds for -h. A trail on the torus lifts to such a walk in the plane; the ends at height L/2 mod L have |h| = L/2, 3L/2, ..., so

    0 <= |h_q(L/2)| <= c(L/2) <= 2 K (lam0^{L/2} + lam0^{3L/2} + ...) <= 4 K lam0^{L/2}.

By (6), h_q(L/2) = 2 int t^{L/2} dnu_q >= 2 tau^{L/2} nu_q((tau, 1]). With tau = 37/50 every nu_q satisfies

    nu_q((tau, 1]) <= rho := 2 K (lam0/tau)^{L/2}.                                                                                         (7)

**Step (i).** 1 + chi = sum_{y=0}^{L-1} c(y) = int (1 + t)(1 - t^L)/(1 - t) dnu_0. The program proves, with delta = 10^-5,

    (1 + t) - (1 - t) sum_x m(x) alpha_x t^x - delta (1 - t) > 0     for 0 <= t <= tau.

Divided by 1 - t: (1 + t)/(1 - t) >= sum m(x) alpha_x t^x + delta on [0, tau]. The remaining terms t^L (1 + t)/(1 - t) and sum m(x) |alpha_x| t^{L-x} are together below delta there (checked at
t = tau). On (tau, 1] the left integrand is >= 0 and the right one is at most 2 A, A = sum m(x)|alpha_x|. Therefore

    1 + chi >= sum_x m(x) alpha_x c(x) - 2 A rho.

**Step (ii).** By the symmetry x <-> y, c(x) = sum_y C(x, y). Now use rows in the other direction: C(x, y) = (1/L) sum_q cos(q x) h_q(y). With alpha^(q) = sum_x m(x) alpha_x cos(q x),

    sum_x m(x) alpha_x c(x) = (1/L) sum_q alpha^(q) int (1 + s)(1 - s^L)/(1 - s) dnu_q(s),
    sum_{x,y} m(x) m(y) a(x, y) C(x, y) = (1/L) sum_q int sum_{x,y} m(x) m(y) a(x, y) cos(q x) (s^y + s^{L-y}) dnu_q(s).

With c = cos q and the Chebyshev polynomials T_x(c) = cos(q x) the program proves

    alpha^(c) (1 + s) - (1 - s) sum_{x,y} m(x) m(y) a(x, y) T_x(c) s^y - delta (1 - s) > 0     for -1 <= c <= 1, 0 <= s <= tau.

So on [0, tau] the first integrand is at least the second one; the terms with s^L and s^{L-y} are again below delta. On (tau, 1] the first integrand is at least -2 L A, because
(1 + s)(1 - s^L)/(1 - s) <= 2 L, and the second one at most 2 B, B = sum m(x) m(y) |a(x, y)|. Hence the first sum is at least the second one minus (2 L A + 2 B) rho. Together

    eta <= (2 L A + 2 A + 2 B) 2 K (lam0/tau)^{L/2}.

The program checks that this is below 2^-100 at L = 10^5 and that it decreases in L from there on. This proves (5).

**Positivity of the two polynomials.** `bernstein_nonneg` writes the polynomial in the Bernstein basis of the rectangle, multiplied by a common denominator (integers), and halves the rectangle until all
coefficients on every piece are > 0; the polynomial is a convex combination of them. It stops with an error if a corner value is not positive or the subdivision becomes too deep.

The coefficients alpha, a (`ALPHA`, `COEF`) were found by a floating-point linear program. They are Lagrange multipliers for true inequalities: every choice that passes the checks gives a valid bound.

## 3. The functional

Insert (5) in (3). gamma_L <= lam follows from

    2[(1 + 2 lam t) E0 - (2t + lam t^2)(E0 + OV) + t^2 (E0 + 2 OV + TT)] + J - 9 lam sum_{x,y} m(x) m(y) a(x, y) C(x, y) <= 6 lam - 9 lam (1 + eta).     (8)

Every expectation in (8) is of the form (4), in the 3 x 3 or in the 2 x 4 block. The numerators of one block add up. By translation and lattice symmetry each expectation may be computed with its
sites at any place of the block; every place gives a valid bound (e0 = (1,1)-(1,2) in the block {0,1,2}^2):

- **E0, OV, TT**: at most 4 sites. The cluster state is built exactly, P^(4) as an integer matrix over 70, and turned into a tensor in the
  outer unit vectors. The program checks entry by entry that <psi, psi> becomes the classical weight tensor. The straight path
  (coefficient 2t^2) uses the 2 x 4 block.
- **J**: section 2b; **equalities**: section 2c.
- **C(x, y)**: computed as three times the x x component (contracted coefficients do not change under permutations of the axes); (0,0) is Z itself, (0,1), (1,1), (0,2), (1,2), (2,2) are pairs in
  the 3 x 3 block, (0,3) and (1,3) in the 2 x 4 block. Coefficients a(x, y) and a(y, x) act on the same correlation.

Let Y_pi be the sum of the numerators in the 2 x 4 block (straight path, two classes of J, C(0,3), C(1,3), equalities) and X_pi the sum of those in the 3 x 3 block. The program
chooses a rational v4 and checks sum_pi b_pi (Y_pi - v4 Z_pi) <= 0 for all b in the box of the 2 x 4 block. Then (8) follows if
sum_pi b_pi (X_pi - v Z_pi) <= 0 for all b in the box of the 3 x 3 block, v = 6 lam - 9 lam (1 + eta) - v4.
The worst b takes the upper end where X_pi - v Z_pi > 0 and the lower end elsewhere, so one exact evaluation decides. The 140152 matchings
of 12 legs are grouped by the symmetries of the block. Apart from 2c the box ignores relations between the b_pi, which only weakens the bound.

## 4. Arithmetic

The coefficient vectors of J have rational entries with a known common denominator d (a multiple of all denominators of the coefficients, times the bond factors). They are
computed modulo primes p < 2^21 on float64 arrays: all entries are integers of size at most p/2 + 1 and all partial sums stay below 2^53 (checked for each matrix
product), so float64 is exact. One more pass with all inputs replaced by their absolute values bounds the size of the entries (sums and products of nonnegative floats, relative
error far below the 0.1 % added), and enough primes are used that their product exceeds 2 d times this bound; the Chinese remainder theorem then gives the exact
rational vector. The equality vectors are int64 with range checks. The rest is as before:

Tensors are int64 with a range check before every contraction (large ones are split into signed limbs); a matrix product goes through
float64 BLAS only when all its partial sums are integers below 2^53, where float64 is exact; walk supersolutions are
verified in int64; weights, coefficients and the final decision use Python integers and fractions. Otherwise floating point only proposes the
supersolutions, the vector f of 2d and the constant v4 for the 2 x 4 block, and all of them are then verified exactly. The polynomials of 2d are treated in integers; the smallness of t^L and of
eta at L = 10^5 is checked through logarithms with a large reserve. No sampling, no hard-coded intermediate values.
lam = 1593/100000, t = 33/40, the operators in `WORDS`, the multipliers in `EQS` and the numbers in `ALPHA`, `COEF`, `WALK` are chosen in advance; every choice is valid, and the bound for this one is verified. The block-state weights are found by bisection in floats and then checked exactly as in (3a).

## 5. Consistency checks made outside `run.py` (not part of the proof)

**New ingredients of this version.**

- *Energy of the trial vector.* If (3) is right, the energy <Psi, H Psi>/<Psi, Psi> cannot exceed 0.01593. Classical Monte Carlo of the outer vectors on a 16 x 16 torus with state vectors of the clusters inside (other code, no table
  of 2b, all pairs found by enumeration) for E0, OV, TT and J, and a worm algorithm on the 32 x 32 torus for chi = 9.817 +- 0.008, give **0.015546 +- 0.000026** for exactly the stored trial vector.
  The certified value is above it, as it must be; the difference 0.00038 is the loss of the lower bound on chi and of the box.
- *Inequality (5), torus computation.* On the 4 x 60 and 5 x 60 tori all C(x, y) were computed with complete transfer matrices (no sampling). The row operator is positive, the Hankel matrices of the first row modes are positive up to
  rounding, and with the stored coefficients step (i) reads 7.929 >= 7.697 and 9.030 >= 8.892, step (ii) 9.391 >= 9.294 and 10.430 >= 10.387.
- *Inequality (5), Monte Carlo.* On the 32 x 32 torus: 1 + chi = 10.817 +- 0.008 against 10.704 +- 0.014 on the right side (difference 0.113 +- 0.012, correlated errors taken into account).
- *Polynomials of 2d.* Proved positive a second time by another exact method: a Sturm chain for the one in t, centred Taylor forms on 2616 rectangles for the one in (c, s), both rebuilt from their definition.
- *Decay of the walks.* Own code with all words of 8 remembered steps: the tilted sums contract by the factor 0.9986 (the program proves <= 0.999).
- *Translation equalities.* The congruence of the two places was confirmed for all 50 by other code, and for 213 orbits of matchings of the 3 x 3 block and 222 of the 2 x 4 block the combined
  vector sum_k mu_k (F_k - F'_k) agrees exactly with the rational loop computation of the next item.
- *J with the new operators.* The block tensors and the table-free state vectors on the same 960 Monte Carlo configurations give -0.0332 +- 0.0005 and -0.0331 +- 0.0006 (difference 0.0001 +- 0.0008).
- *Integer vectors Z and n_i . n_j.* For 763 orbits of matchings of the 3 x 3 block and 772 of the 2 x 4 block (150 of every number of pairs, or all) the entries of Z, of the five pairs of the 3 x 3 block and of C(0,3), C(1,3) agree exactly,
  as integers, with a separate rational computation (subsets of inner edges, pairings at the sites, loops).
- *Exterior of the 3 x 3 block.* For 12 states: a plain enumeration reproduces the integer trail sums (length 9) and the bounds for two pairs (length 7); exact step weights on a 9 x 9 patch without the 3 x 3 block are above the certified ones in all 81 steps
  tested; exact one-pair coefficients of the patch are above the certified trail sums, and so are three exact two-pair coefficients. With all 60 states the lower ends were compared with Monte Carlo values for the 12 pair classes only.

**What was not checked by other code:** the certificate (8) as a whole with the new parameters (a second program exists only for the older version at 0.01863, see below);
the upper ends U of the box in this version (their code is unchanged).

**From #341800** (parts with unchanged code): the block tensors of J, contracted with random outer unit vectors, agree with full state vectors of the two blocks (relative 1e-7, single precision); the multiplicities of the table
in 2b agree with a brute enumeration. Done since then for the operators of #341800: J without the table on the open 3 x 4 grid (full state vector, 8.3 million components) agrees with the table
to 3e-15, and Monte Carlo without the table gives -0.03572 +- 0.00024 against -0.03570 from the block tensors on the same configurations.
**Earlier versions:** the block vectors ZA, ZB agree with an independent quadrature computation; exact diagonalisation on K_{4,4} (n = 6 + 9 chi and the local sums (2) agree with <H^k>); Monte Carlo values of E0, OV, TT, the near
correlations, and all pair and quartic b_pi, all consistent with the enclosures; exact trail identity on 3 x 3 graphs. A second program, written from sections 1 to 3 of #335400 alone (other quantum basis, exact sphere
quadrature, other walk solver, floating point), also satisfies (3) at lam = 0.01863.

Correction: #341800 quoted "about 9.72" for the true chi; the better value is 9.82. That number was not used in any proof. The literature (Vanderstraeten, Marien, Verstraete, Haegeman, PRB 92, 201111(R), 2015) gives 0.0199 for the
single mode and 0.0147 for a richer variational state.

Run: `python3 -I run.py` (Python 3.12, NumPy; one core, 270 to 380 s and 1.3 GB in the sandbox image). The program asks for a single BLAS
thread before NumPy is loaded; this changes the speed only.
