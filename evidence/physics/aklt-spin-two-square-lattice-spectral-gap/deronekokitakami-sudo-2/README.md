# Spin-2 AKLT model on the square lattice: certified interval [1e-78, 0.017372] for the spectral gap

`run.py` proves gamma_L <= 4343/250000 = 0.017372 for every even L >= 10^5, and recomputes the lower end 1e-78 of pull request #329941.
The upper end is new (previous open claims: 0.01863 in #335400 (ours: same method with universal step weights only and no tail), 0.024782 in #329941, 0.027311 in #308146, 0.027865 in #300677). The lower end is not ours:
it holds for even L >= e^23, and its code is taken unchanged from #329941 (Samuil Petkov, Apache-2.0), which builds on #300677 (treybeathard-jpg, Apache-2.0) and on
Aronow and Lopatto; see those pull requests for its proof. The interval is a bound on gamma, not a proof of anything beyond it.

## 1. Trial vectors

Omega is the valence-bond-solid ground state, P_e the projection P^(4) on edge e, H = sum P_e, N = L^2, and

    Phi^a = sum_x (-1)^x S^a_x Omega (a = x, y, z),     Psi^a = (1 - tH) Phi^a,     t = 18/25.

Psi^a is orthogonal to Omega (Omega is a singlet, S^a a vector operator, H Omega = 0), and Omega is the only ground state on the torus
(Affleck, Kennedy, Lieb, Tasaki; Kennedy, Lieb, Tasaki). With n = |Phi|^2/N and h_k = <Phi, H^k Phi>/N, summed over a,

    gamma_L <= (h1 - 2t h2 + t^2 h3) / (n - 2t h1 + t^2 h2).                                                   (1)

**Locality.** Put chi_e = P_e Phi = P_e [(-1)^x S_x + (-1)^y S_y] Omega for e = {x, y}: terms of Phi away from e commute with P_e and
P_e Omega = 0. Write A_e for the bracket. If e and e' are disjoint, P_e A_e and P_e' A_e' commute, as do their adjoints, so
<chi_e, chi_e'> = <Omega, A_e^* P_e P_e' A_e' Omega> = <Omega, P_e' A_e' A_e^* P_e Omega> = 0. In the same way
<chi_e, P_g chi_f> = 0 when g is disjoint from e or from f. Hence, with e0 a fixed edge and e, f running over the 6 edges touching it,

    h1 = 2 E0,   h2 = 2 (E0 + OV),   h3 = 2 (E0 + 2 OV + TT),
    E0 = |chi_e0|^2,   OV = sum_f <chi_e0, chi_f>,   TT = sum_{e,f} <chi_e, P_e0 chi_f>.                        (2)

Only n is long-ranged. In the coherent-state representation Omega gives the classical law mu ~ prod_{edges}(1 + n_x . n_y) on unit
vectors (one sublattice reflected), and n = 6 + 9 chi, chi = sum_{x != 0} C_{0x}, C_{xy} = E[n_x . n_y] (#300677, section 6). So
gamma_L <= lam follows from Psi != 0 and

    2[(1 + 2 lam t) E0 - (2t + lam t^2)(E0 + OV) + t^2 (E0 + 2 OV + TT)] - 9 lam chi <= 6 lam.                  (3)

Psi != 0: otherwise h1 = n/t >= 6/t, but the program proves h1 <= 3 < 6/t.

## 2. Pairing expansion

The moments of a uniform unit vector are E[n^{a_1}...n^{a_2k}] = c_k sum over pairings of deltas, c_0, c_1, c_2 = 1, 1/3, 1/15. Expand all
edge factors: a partition function is a sum over even edge subsets with a pairing at every site, of prod_x c_{deg/2} times 3 per closed
loop. All terms are nonnegative. A site already passed by one trail has the law lambda_1 = (3/5) dn + (2/5) delta_0 (moments 1, 1/5).

**Exterior coefficients.** Let R be a finite block and let its outer legs i = 1..12 end at distinct outer sites s(i). Integrate the outside:
prod(1 + a_i . n_s(i)) averages to sum_pi b_pi prod_{(ij) in pi} a_i . a_j, over partial matchings pi of the legs, where b_empty = 1.
For a quantity F of R (a polynomial in the outer unit vectors, multi-affine, rotation invariant)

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
(1 + c/5)/(3 + c + 2d), a turn at least (1 + d/5)/(3 + c + 2d); a second passage weighs 1/5, or at least 1/(5 + d) at a root with four edges.
(The program checks c <= d, so d bounds both kinds of neighbour pairs.) At a site next to the block an edge may be missing: then the missing
neighbour counts as a zero vector, X or part of Y is 0, and the same monotonicity gives the same bounds.
This gives b_{(ij)} >= (1/3) sum over explicit trails (at most 14 edges outside R for the 3 x 3 block, 10 for the 2 x 4 block) stopped at the first arrival, where E|n|^2 = 1. If s(i), s(j) are
adjacent, b_{(ij)} >= 1/9: with their edge removed the density of z = n_i . n_j is sum_j a_j z^j, a_j >= 0, so with m = E z >= 0 and
E z^2 >= 1/3 we get E'[z] = (m + E z^2)/(1 + m) >= 1/3. For two pairs, b_{(ij)(kl)} >= (1/9) (1 + d/5)/(1 + d/3) sum w(T1) w(T2) over
vertex-disjoint explicit paths (at most 12 edges outside R each for the 3 x 3 block, 8 for the 2 x 4 block); the extra factor is the change from dn to lambda_1 at the end of T1, where two edges
remain. Otherwise the lower bound is 0.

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
the outer partition function, trail weights at most 1/3 and 1/5) hold; a walk sum over the plane minus R dominates the walks in any subgraph. The root 0 of a trail for C_{0x} carries the extra
factor n_0; after its first step its remaining factors are paired with weights c_{k+1}/c_1, i.e. moments 1, 1/5 on its (at most three)
remaining edges, the same as lambda_1 there (no fourth moment can occur on three edges). Also b_pi >= 0 always, and b_empty = 1.

*Block-state step weights (3a).* Let a trail leave a fresh site s, entered from p, and let Q be the 3 x 3 block centred at s, ring = Q minus s.
Suppose every ring site occurs at most once in the past of the trail (all earlier sites, the root included). Then the past edges meeting Q
are exactly the edges from each visited ring site to its predecessor and successor in the trail (p -> s among them): an edge of the past
meeting Q has an endpoint in the ring (s is fresh, its only past edge is p -> s), and a site visited once has only those two (the root only
its successor). The mask (block_mask: for each of the 8 ring sites, in the frame of the entry direction, which of its 4 edges are past
edges) therefore determines the state of Q: which edges of Q and which legs are removed, and which sites carry lambda_1 (the visited ring
sites; the root law equals lambda_1 there). The exterior of Q is the rest of the torus with the remaining past edges removed and the past
sites with law lambda_1 or the root law: an arbitrary subgraph with such laws. The exact weight of the step to an exit t is
(1/3) Z_after / Z_before, both of the same environment (Z_before: s with dn, entry edge removed; Z_after: s with lambda_1, s -> t also
removed). Integrating the same exterior in both gives, by (4) with the same coefficients b_pi,

    weight = (1/3) sum_pi b_pi ZB_pi / sum_pi b_pi ZA_pi,      b_empty = 1,  0 <= b_pi <= prod U_ij  (<= 1/3 for one pair),

where ZA, ZB are the block vectors of the two states of Q (a removed leg keeps only its constant term, so every pi through it has
coefficient 0). For each chosen state and each exit (straight, left, right) the program takes an integer W and checks exactly, over all
140152 matchings without symmetry reduction, that sum_pi b_pi (2^20 ZB_pi - 3 W ZA_pi) >= 0 and sum_pi b_pi ZA_pi > 0 at the worst vertex
of the box (upper end where the coefficient is negative, 0 where it is positive). Hence weight >= W / 2^20 whenever the trail is in that
state; by lattice symmetry the same holds in every rotated frame and, with left and right exchanged, for the mirror image of the state.
Steps in other states use the universal weights above. The states used are a fixed list of 24 masks (`STATES`, the most frequent states
of fresh-site steps in an exploratory enumeration of length 15, about 95 % of their weight); any list gives a valid bound. Their weights
run from 0.3010 (straight entry, nothing else visited, straight exit) to 0.3326, against the universal 0.2953 (straight) and 0.3018 (turn).

*Tail beyond the enumerated length (3b).* Let gamma1 be a trail of exactly `limit` edges ending at a fresh site e with |e|_inf >= 3, and let D be
a lattice direction, not opposite to the last step, with <e, D> = max over the sites x of gamma1 of <x, D>, and <e, D> >= 2. Append a partially
directed walk gamma2: first step D, then steps D or perpendicular to D, never reversing a perpendicular step. All sites of gamma2 have
<x, D> > max over gamma1, so they are new and pairwise distinct (each column <x, D> = const is entered once and run through monotonically),
the result is a trail, every step of gamma2 leaves a fresh site and every endpoint is fresh with |x|_inf >= 3. Different (gamma1, D, gamma2)
give different trails, all longer than `limit`, so they are not counted elsewhere. With the universal weights a (straight) and b (turn),
the summed weight of all nonempty gamma2 after a first step of weight w1 (a if D is the last direction, else b) is w1 (1 + S),
S = (a + 2V + 2Vb)/(1 - a - 2Vb), V = b/(1 - a), from the recursion over the state "after a step along D". On the torus, gamma2 shorter than
L - 100 lifts to the plane; the weight at length n is at most (a + 2b)^n (column sums of the transfer matrix [[a, b], [2b, a]]),
a + 2b < 0.9, so the longer ones weigh less than 2^-1000; the program rounds w1 (1 + S) down to an integer over 2^20 and subtracts one unit.

*Mirror pairs.* `far_trails` enumerates of each pair of trails related by y -> -y only the one whose first vertical step is up, and counts it
twice with its own lower bound. This is valid because the two trails have the same exact weight.

## 3. The functional

Each E in (3) is of the form (4). All of them except the straight 4-site path in TT use the same 3 x 3 block, so their numerators add up. By translation and lattice symmetry each expectation may be computed with its sites at any place of the
block; every place gives a valid bound, and the program puts them as centrally as possible (block {0,1,2}^2, e0 = (1,1)-(1,2); a prefix that spans
3 columns or rows fills them, one that spans a single column or row is put in the middle):

- **E0, OV, TT**: at most 4 sites. The cluster state is built exactly, P^(4) as an integer matrix over 70, and turned into a tensor in the
  outer unit vectors. The program checks entry by entry that <psi, psi> becomes the classical weight tensor. The straight path
  (coefficient 2t^2) is bounded alone in a 2 x 4 block.
- **chi, |x|_inf <= 2**: 24 sites in 5 classes, each a pair inside the 3 x 3 block (computed as
  three times the x x component; contracted coefficients do not change under permutations of the axes).
- **chi, |x|_inf >= 3**: C_{0x} is the sum over trails from 0 stopped at x, of length <= 20 (fewer trails give a lower bound). The first steps
  of a trail, up to 5 edges and as long as they fit in a 3 x 3 window, have the exact joint weight 3^{-k} Z(edges removed, departed sites
  lambda_1)/Z, which is again of the form (4). The remaining steps use the block-state weights (3a) where the state is in the list, else the universal lower
  weights above; trails of exactly 20 edges also get the partially directed continuations (3b). `far_trails` sums them with integer
  weights over 2^20 and rounding down.

With X_pi the sum of the numerators, (3) follows if sum_pi b_pi (X_pi - v Z_pi) <= 0 for all b in the box, v = 6 lam - (straight path term).
The worst b takes the upper end where X_pi - v Z_pi > 0 and the lower end elsewhere, so one exact evaluation decides. The 140152 matchings
of 12 legs are grouped by the symmetries of the block. The box ignores relations between the b_pi, which only weakens the bound.

## 4. Arithmetic

Tensors are int64 with a range check before every contraction (large ones are split into signed limbs); a matrix product goes through
float64 BLAS only when all its partial sums are integers below 2^53, where float64 is exact; walk supersolutions are
verified in int64; weights, coefficients and the final decision use Python integers and fractions. Otherwise floating point only proposes the
supersolutions and the constant for the straight path, and both are then verified exactly. No sampling, no hard-coded intermediate values.
lam = 4343/250000 and t = 18/25 are chosen in advance and verified. The block-state weights are found by bisection in floats and then checked exactly as in (3a).

## 5. Consistency checks made outside `run.py` (not part of the proof)

New in this version (folder r3/check of the work, not part of the proof): a plain recursive enumeration of all trails (both mirror
images, block states found from explicit edge sets in the rotated frame, synthetic distinct weights per state) reproduces the per-prefix
integer sums of `far_trails` with block states and tail exactly; brute-force sums of partially directed walks approach the closed form of
(3b) from below; the block vectors ZA, ZB of the chosen states, contracted with exterior coefficients of explicit test exteriors, agree with
an independent quadrature tensor-network computation of the same partition functions. Earlier checks:
Exact diagonalisation on K_{4,4} (n = 6 + 9 chi and the local sums (2) agree with <H^k>); Monte Carlo values of E0, OV, TT, the near
correlations, and all pair and quartic b_pi, all consistent with the enclosures; exact trail identity on 3 x 3 graphs; an independent
recursive trail enumeration. A second program, written from sections 1 to 3 alone (other quantum basis, exact sphere quadrature, other walk
solver, floating point), also satisfies (3) at lam = 0.01863: left side minus the straight path term 0.0906 (here 0.0939, from a slightly weaker
lower bound on chi), straight path term 0.0158, against 6 lam = 0.1118. Monte Carlo suggests about 0.0160 for the exact value of (1) at t = 7/10 (with the true chi), and the literature (Vanderstraeten,
Marien, Verstraete, Haegeman, PRB 92, 201111(R), 2015) gives 0.0199 for the single mode and 0.0147 for a richer variational state.

Run: `python3 -I run.py` (Python 3.12, NumPy; one core, about 250 s and 0.9 GB in the sandbox image). The program asks for a single BLAS
thread before NumPy is loaded; this changes the speed only.
