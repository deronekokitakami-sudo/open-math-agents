# Spin-2 AKLT model on the square lattice: certified interval [104e-29 = 1.04e-27, 0.01592] for the spectral gap

`run.py` proves gamma_L >= 104e-29 = 1.04e-27 for every even L >= e^44 and gamma_L <= 199/12500 = 0.01592 for every even L >= 10^5. The claim concerns gamma = liminf gamma_L.
The lower end is conditional on the statements of #300677 / #329941 listed under "What is still taken from #300677 / #329941" below, which run.py recomputes numerically but whose
arguments we did not re-prove.

**Lower end (new here).** The lower end uses the multiscale variance recursion of #329941 (Samuil Petkov, Apache-2.0), which builds on #300677
(treybeathard-jpg, Apache-2.0) and on Aronow and Lopatto ([preprint](https://hexagonmath.org/pdf/2611.00580v1)), who already prove that the gap is positive for large tori; our contribution is the quantitative bound. run.py recomputes all of it.

**New against #380582 (572e-30 = 5.72e-28, ours).** The factor is 1.82. Only the constant R_base of the smallest rectangles (section B') changes; all other sections, constants and the upper end are those of #380582. No statement taken from #300677 / #329941 is changed.
- *A middle site contracts the total variation (B'2).* If two laws ~ nu(n) (1 + n.w) come from two vectors w whose cross ratios are at most S^2, their distance is at most (S - 1)/(S + 1) times the largest distance for unit vectors w. Before, this largest distance was replaced by 1. Used for the path of three sites (B'3) and twice for the diagonal of the 2 x 2 block (B'4).
- *Bond test with a short last factor (B'1).* The matrix test is extended to a last factor 1 + n.v with any |v| <= 3/5: constant 0.675 (with three unit vectors: 0.695).
- R_base = 20.7131 instead of 37.7544.

**Earlier versions.** #380582: density by simultaneous deletions in pass 4 (DD, Q8), the sum of the densities (DD5), the four-spin term inside the ring test, strips (23, 19, 42), upper end 0.01592 with t = 337/400 from #379636. #379472: strips in place of chains of bridges (ST), one-sided densities in pass 3 (OS1), column sums in pass 5 (OS2), tables with the depth sums 50. #378538: joint bound of the two ends in pass 4 (D6). #376865: smaller trivial bounds of |r| (TB1 (d)) and eps (2b). #376131: depth tables for the response (TB), small heights by Birkhoff's theorem (U5); its first text and program missed that the three inequalities of TB5 need one common end u; corrected, run.py checks it for every cell and kind.
run.py is written in a compact form (one blank per indentation level, short comments) because of the size limit of 200,000 bytes per file; the proofs are in this README.

Kept from our earlier versions: the patches "wide, long" and "wide, start" of **Q** (#355622), **DW8**, **DW6** (#355322), **DW1-DW5** and the kernels of **RP2** (#355116), **RC** and the depth profile of **RP** (#354984), **Q, E2, N, TEL, LG, TO, MB** (#353386), **G, D, B', CG, Z** (#352682), section **V** (#371675), **W** (#351141), **T, K** (#350829), **P, S, R, J** (#350344, #349372; star gap with the value of #344753 (FMP-engineer-1)).
No longer used: the constant M and the marked-return sum of #300677, the forward kernels of #354984, pass 1, #329941's 14-site patches, #300677's recursion for the large rectangles.

Previous lower ends: ours: 5.72e-28 in #380582 (the version before this one), 5.74e-29 in #379472, 3.44e-32 in #378538, 6.05e-33 in #376865, 2.12e-34 in #376131, 5.66e-38 in #371675, 4.18e-38 in #355622 (not confirmed because of the time limit), 1.44e-38 in #355322, 5.99e-42 in #355116, 4.23e-46 in #354984, 1.20e-53 in #353386, 3.61e-68 in #352682, 2.68e-73 in #351141, 1.24e-73 in #350829, 3.79e-76 in #350344, 3.55e-78 in #349372; others: 1.20e-78 in #344753,
1e-78 in #329941, 1e-97 in #308146, 5e-129 in #300677.

**Upper end.** The certificate of our pull request #344104 with one parameter changed: t = 337/400. The proof (reproduced below from the README of #344104, sections 1 to 5) holds for every t; the program verifies the bound for the chosen one. The value 337/400 (T_DRESS) is due to **#379636 (laurilehtinen)**, which uses the same family of dressed plaquettes (built on #378741 and our #376865) and certifies 199/12500 with it; we took the number from there and
certified it with our own code (we did not run their program). The operators, multipliers and all other parameters are those of #344104. With t = 33/40 our certificate gives 0.01593; with t = 21/25 or 17/20 the test for 0.01592 fails. Other open upper ends: 0.015929 in #344753, 0.0159227 in #378741.

The interval is a bound on gamma, not a proof of anything beyond it.

## What is still taken from #300677 / #329941

The following is their argument and code, recomputed by run.py but not reviewed or re-proved by us:
- the criterion gamma_L >= s/(2 R_L);
- the class of consistent domains with (partly omitted) pins, the stopped trail expansion with its weights, the (H1) ring checks (the list of the 7962 local states and the exact test; the thresholds per class are new), the rule that a sum over trails is at most a sum over walks that forget their distant past, free correlations are >= 0, the average for omitted legs, and the
  display for rho_tau - rho_0 and the bound rho_0 >= 1/2 used in DW3. Sections RC, DW and RP are proved here from these statements;
- the four-neighbour ring at the seam (osc_4n, osc_4pt), and the patches and constants for heights H < 12.

These enter W0 and B, hence C1, C2, C_gap and the bridge widths. In C3 (59 rows) only the ring at the seam is borrowed directly. The maximum over the heights also contains the borrowed constants for H < 12. Proved here: the barrier lemma, the departure weights and the adversary argument, the boundary
error for stopping rules, the row costs, the response bound (given the statements above), the telescoping step, the large rectangles, the torus opening, the bound for the mean of a spin with three factors and the sweep with a fixed row.

## Overview of the lower end

gamma_L >= s/(2 R_L), s >= 23619/500000 the gap of the five-spin star, R_L the least constant in Var(f) <= R_L sum_x E Var(f | all spins but x) for the classical law
mu ~ prod_{xy} (1 + n_x . n_y) prod_x dn_x on the torus, dn the normalized area on the unit sphere. run.py bounds

    R_L <= TORUS * e^R_LOSS * TILE * [2 * 42 * 6 e^C2] * [2 * 462 e^C3] * [2 * SUM4 * 2] * R5,

| quantity | value | section |
|---|---|---|
| TORUS (opening the torus, L >= e^44) | 1.000003327 | TO |
| R_LOSS (large rectangles down to N = e^34) | 1/1000000 | LG |
| TILE = 3.8193^2 (two applications of Lemma ST1, side 467) | 14.5871 | ST |
| C2 (pass 2, bridges of width 49) | 7.9538 | TB, U5, RC, DW, RP, Q, E2, N, OS3, [#329941] |
| C3 (pass 3, bridges of width 5, 59 rows) | 13.4026 | OS1, Q, E2, N |
| SUM4 = 1 + 55 * 1498.8 + 2 * 2409.8 (pass 4, bridges of width 1, rows of at most 6 sites; before 58 * 12709.6) | 87255 | DD, D |
| R5 = 244.5278 R_base (pass 5, sum over the six columns) | 5064.919 | G, W, CG, OS2 |
| R_base = 171460800000/8277907339 (#380582: 37.754414) | 20.713061 | B' |

C1 = 7.3489 (large rectangles, torus) enters only through sizes.

## M. Correlation lemmas

**L1. Site laws are Husimi functions (#349372).** Let |v_1|, ..., |v_k| <= 1. The density q(n) = prod_i (1 + n.v_i) / Z w.r.t. dn equals (k+1) <n_k|rho|n_k> for a density
matrix rho on the spin-k/2 space Sym^k(C^2), with |n_k> = |n>^{(x)k} the coherent state along n. *Proof.* (1 + n.v)/2 = <n|(I + v.sigma)/2|n>, so
prod_i (1 + n.v_i) = 2^k <n_k| P (rho_{v_1} (x) ... (x) rho_{v_k}) P |n_k>, where P projects onto Sym^k and fixes |n_k>. Then sigma = P(...)P >= 0, and
(k+1) int |n_k><n_k| dn = I gives Tr sigma = (k+1) Z / 2^k > 0. Put rho = sigma / Tr sigma.

**Lemma 5 (total variation to correlation).** Let X1, X2 be two random variables such that any two conditional laws of X2 given X1 are within total variation theta, and the same for X1 given X2.
Then their maximal correlation is <= theta. *Proof.* Let T g = E(g(X2) | X1). K = T T* is a self-adjoint Markov operator on functions of X1 whose transition laws are within theta^2. So for bounded centred f,
<f, K^m f> <= ||f||_1 theta^(2m) osc f, and the spectral measure of f carries no mass above theta^2. Bounded functions are dense, hence lambda^2 <= theta^2.

**Lemma 6 (two updates, #300677 section 5).** If X1, X2 have maximal correlation <= lambda < 1, then E Var(f | X1) + E Var(f | X2) >= (1 - lambda) Var f. *Proof.* This is W1 below with alpha = beta = 1.

**Tags and notation for sections G, D, B', CG, Z, MB, Q, E2, RC, DW, RP, N, TEL, LG, TO.** [P] proved here (given the cited statements), [C] computed exactly by run.py, [R] taken from #300677 / #329941, [E] a floating-point estimate that is
not used in the certificate. mu is the law ~ prod over bonds (1 + n_x.n_y) prod over pins (1 + n_x.p) prod dn_x of a pinned rectangle; pins are unit vectors, legs may be omitted. <.> is the integral over dn:
<n_i n_j> = d_ij/3, <n_i n_j n_k n_l> = (d_ij d_kl + d_ik d_jl + d_il d_jk)/15, odd moments 0. A *bridge* is a set of full lines (columns or rows) between two facing lines a, a'; K(a, a') is its partition
function including the bonds to a and a'.

## G. Width-1 bridges are Gram kernels: C5

Hypotheses: a bridge of ONE line with sites y_1, ..., y_H (a path; consecutive sites bonded), each y_x bonded to a_x on one side and a'_x on the other, pins (or
omitted legs) only at the two ends of the path (H = 1: at most two pins at the only site). a_x, a'_x are unit vectors.

**G1 [P].** K(a, a') = int F_a(y) F_{a'}(y) dnu(y), F_a(y) = prod_x (1 + y_x.a_x) >= 0, dnu = prod_x (1 + y_x.y_{x+1}) (pins) prod dy_x >= 0. So K is the Gram kernel of
the vectors F_a in L2(nu), and K > 0 (the integrand vanishes only on a null set). For all a, c, b, d
  K(a,b) K(c,d) / (K(a,d) K(c,b)) <= S := sup_{a,c} K(a,a) K(c,c) / K(a,c)^2.
Proof. K(a,b)^2 <= K(a,a) K(b,b), K(c,d)^2 <= K(c,c) K(d,d) (Cauchy-Schwarz). So the square of the left side is at most
[K(a,a) K(d,d)/K(a,d)^2] [K(c,c) K(b,b)/K(c,b)^2] <= S^2. (S is itself a cross ratio, b = a, d = c, so nothing is lost.)

**G2 (one end site) [P].** For a site with legs a, c and one pin p put Phi(a,c) = (g0, g) = int (1, n)(1+n.a)(1+n.c)(1+n.p) dn in R x R^3. With x = a.c, u = a.p, v = c.p
(all unit): g0 = 1 + (x+u+v)/3, g = (1/3 + v/15) a + (1/3 + u/15) c + (1/3 + x/15) p. |g| < g0 (mean of a positive density). Put
  L(x,u,v) = g0^2 - |g|^2 > 0;  for c = a: g0 = (4+2u)/3, g = ((10+2u) a + 6 p)/15, E(u) = g0^2 + |g|^2 = |Phi(a,a)|^2.
If H = 2, 1 + y_1.y_2 = <(1,y_1),(1,y_2)>, so K(a,c) = <Phi_1(a_1,c_1), Phi_2(a_2,c_2)> (Euclidean product of R^4), hence
  K(a,a) <= |Phi_1(a,a)| |Phi_2(a,a)|,   K(a,c) >= g0 g0' - |g||g'| >= sqrt(g0^2 - |g|^2) sqrt(g0'^2 - |g'|^2)
(the last step: (g0 g0' - |g||g'|)^2 - (g0^2 - |g|^2)(g0'^2 - |g'|^2) = (g0 |g'| - g0' |g|)^2 >= 0).
So S <= Q_END^2 with Q_END any upper bound of sqrt(E(u) E(v))/L(x,u,v) over the three cosines of unit vectors, i.e. over [-1,1]^3 with 1 + 2xuv - x^2 - u^2 - v^2 >= 0.
Without a pin: E = (4/3)^2 + (2/3)^2 = 20/9 and L = (1+x/3)^2 - (2+2x)/9 = 7/9 + 4x/9 + x^2/9 is increasing on [-1,1], L >= 4/9: the site factor is 5.
[C] gram_end: Q_END = 6556/1000. On a box, 2 sqrt(E E') <= k E + E'/k for a rational k > 0; 2 Q L - k E(u) - E(v)/k has degree <= 2 in each variable; all its 27 Bernstein
coefficients on the box are >= 0, or the box has det Gram < 0. The bisection covers [-1,1]^3. Check: Q_END >= 5 (omitted pins).

**G3 (H = 1, joint bound) [P].** One site with legs a, c and pins p, q: K(a,c) = <Phi(a,c;p), (1,q)>. If both pins are omitted, K = 1 + x/3 in [2/3, 4/3], S <= 4.
Otherwise let p be a pin and |q| <= 1 (q = 0 if omitted). Claim S <= SIG1^2: it suffices that for each (x,u,v) some k > 0 has
2 SIG1 K(a,c) - k K(a,a) - K(c,c)/k >= 0 for all |q| <= 1 (then 2 sqrt(K(a,a)K(c,c)) <= 2 SIG1 K(a,c)). The left side is W0 + W.q with
(W0, W) = 2 SIG1 Phi(a,c) - k Phi(a,a) - Phi(c,c)/k, and W0 >= 0, W0^2 - |W|^2 >= 0 imply W0 + W.q >= W0 - |W| >= 0. Both are polynomials of degree <= 2 per variable.
[C] gram_single_sharp: SIG1 = 2402/1000 with a rational k per box. Check: SIG1 >= 2.

**G4 (use) [P given R].** C5 := 2 max(log Q_END, log SIG1) (rounded up) bounds the log cross ratio of the width-1 bridge at H = 1, 2, uniformly in pins and omitted legs. This is
the only property of C5 used in section T (Lemma T2) and W.

## D. Pass 4: the density of the intermediate states

**Place.** Lemma TEL2 with the density of TEL1. In the words of #300677, section 5, "Rectangles below the cutoff": "For each intermediate i keep the first i columns from Y and the columns after i+b from X, filling the intervening b
columns conditionally. Since the exterior has the product of its marginal laws, the density of each intermediate state relative to the true law is at most e^{C'} when C' bounds the
log cross ratio of the width-b bridge." The rest of that argument uses only a bound for this density: E over an intermediate state of a nonnegative function is at most e^{C'} times
its mu-expectation (cost 2 * steps * ceil((b+h)/h) * e^{C'}). So e^{C'} may be replaced by any upper bound of the density. Pass 4 cuts the vertical side with b = h = 1; its bridge is one row of
H <= 6 sites (width cap 6 of pass 3).

**D1 (the density) [P].** Let X1 = rows 1..i, Y = row i+1, X2 = rows i+2..w, both exteriors nonempty (the end states have density one), a = row i, a' = row i+2.
mu = Phi1(X1) Psi(a,Y,a') Phi2(X2)/Z. The intermediate state has the exterior law mu_1(dX1) mu_2(dX2) (product of the marginals) and the true conditional law of Y, so its density is
  D(a,a') = [int rho'(b') K(a,b') db'] [int rho(b) K(b,a') db] / ( K(a,a') int int rho(b) rho'(b') K(b,b') db db' ),
rho(b) = int of Phi1 over the rows 1..i-1 with row i = b, rho' likewise. In particular D <= sup of the cross ratio <= S (average of K(a,b')K(b,a') <= S K(a,a') K(b,b')).

**D2 (one parity has short means) [P].** rho(b) = prod_x (1 + b_x.b_{x+1}) (end pins) int prod_x (1 + b_x.w_x) dm(w), m a positive measure on the spins w of the next row (or pins/omitted legs if i = 1).
Let O be a set of pairwise non-adjacent indices. Given w and (b_x), x not in O, the b_x, x in O, are independent under the normalized rho, each with a density ~ product of at
most three factors 1 + b_x.v, |v| <= 1 (two neighbours or pins in the row, and w_x). Its mean has norm <= 3/5: by L1 the density is (k+1) <n_k| R |n_k> with R a density matrix of spin k/2,
k <= 3; averaging over rotations about an axis e leaves sum_m R_mm (k+1) C(k,m) t^{k-m} (1-t)^m, t = (1+n.e)/2, whose mean of n.e is (k-2m)/(k+2), of modulus <= k/(k+2) <= 3/5.
(#300677 section 4 states the same bound; run.py checks mean_bound(1,1,1) = 3/5.)
K(b,a') is affine in each b_x. So int rho(b) K(b,a') db / int rho is an average of values K(b~, a') with |b~_x| <= 3/5 for x in O and |b~_x| = 1 otherwise. The same
holds for rho', with any set O', and for the double integral with O and O' at the same time (b and b' are independent under rho x rho').
We take O' = odd positions for b' and O = even positions for b. So at EVERY position x exactly one of b~_x, b~'_x has norm <= r := 3/5 and the other has norm 1.

**D3 (chain form) [P].** For H >= 2 K(a,c) = Phi_1^T T_2 ... T_{H-1} Phi_H, T(a,c) = int (1,n)(1,n)^T (1+n.a)(1+n.c) dn (4 x 4, symmetric), Phi_1, Phi_H as in G2 (|a|, |c| <= 1 allowed).
So K <= |Phi_1| prod ||T_x|| |Phi_H|. And T maps the cone |s| <= t of vectors (t,s) into itself (it integrates (1,n) against a nonnegative weight), so with l(t,s) = sqrt(t^2 - |s|^2):
K >= l(Phi_1) prod_x tau_x l(Phi_H) whenever l(T_x w) >= tau_x l(w) on the cone (G2's reverse Cauchy-Schwarz at the end).

**D4 (interior site, upper) [P].** For |a| = 1, |c| <= r, w = (t,s): w^T T w = (1 + a.c/3) t^2 + (2/3) t s.(a+c) + (1/3 + a.c/15)|s|^2 + (2/15)(s.a)(s.c)
<= (1 + r/3) t^2 + (2/3)(1+r)|t||s| + (1/3 + r/5)|s|^2 (each term separately) <= lam(r)(t^2 + |s|^2), lam(r) the larger eigenvalue of [[1+r/3, (1+r)/3], [(1+r)/3, 1/3+r/5]].
T is positive semidefinite, so ||T|| <= lam(r). This covers any angle and also r = 1.

**D5 (interior site, lower) [P/C].** (i) |a| = |a'| = 1: tau = 2/3. Let J = diag(1,-1,-1,-1), x = a.a'. We show T J T - (4/9) J >= 0. In the orthonormal basis (time, direction a+a', direction a-a', orthogonal)
T is the block [[1+x/3, m], [m, M]] with m^2 = 2(1+x)/9, M = (6+2x)/15, and the scalars (4+2x)/15, (5+x)/15 <= 2/5. The scalars give -(.)^2 + 4/9 > 0. The block of T J T - (4/9) J has the entries
A11 = (1+x)(3+x)/9 >= 0, A22 = 2(1+x)/9 + 4/9 - 4(3+x)^2/225 = (114 + 26x - 4x^2)/225 > 0, A12 = m (1 + x/3 - M) = m (3+x)/5, and
det = (1+x)(3+x)(114 + 26x - 4x^2)/2025 - 2(1+x)(3+x)^2/225 = (1+x)(3+x)(60 + 8x - 4x^2)/2025 >= 0. So l(Tw)^2 >= (4/9) l(w)^2.
(ii) one vector of norm <= 3/5, the other of norm 1: K is affine in the shorter vector, so its minimum over the ball is at norm exactly r = 3/5 (fix all other sites). There T J T - KAPPA J >= 0 with KAPPA = 6117/10000:
[C] lorentz_mid writes the form on the span of time, al = b/r, b' in the coordinates (t, xi, eta) (s = xi al + eta b'); its entries are polynomials in x = al.b' and its leading principal minors
are proved > 0 on [-1,1] by exact 1-D Bernstein bisection (the 3 x 3 one after exact division by 1 - x^2). For -1 < x < 1 al, b' are independent, so the form is positive; x = +-1 by continuity.
Orthogonal direction: KAPPA > (1/3 + r/15)^2. So tau = sqrt(KAPPA).

**D6 (end sites, joint bound; NEW, replaces two separate factors) [P/C].** The two numerators and the two denominators at an end site are bounded together, for one common pin p and one common choice of a, a', b~, b~'.

*The quantity.* |p| = 1, |a| = |a'| = 1, and one of b, b' has norm r = 3/5, the other norm 1 (as in D5 (ii): D is bounded by the sup over b~, b~' of K(a,b~')K(b~,a')/(K(a,a')K(b~,b~')), D2; in each single vector b~_x or b~'_x, all others fixed, this is a quotient of
two positive affine functions, hence monotone along every segment, so its maximum over the ball |b~_x| <= r is attained on the sphere |b~_x| = r). For a site with legs a, c and the pin p put N(a,c) = g0^2 + |g|^2 = |Phi(a,c)|^2 and L(a,c) = g0^2 - |g|^2 = l(Phi(a,c))^2 > 0. Claim:
  Omega := N(a,b') N(b,a') / ( L(a,a') L(b,b') ) < E_END2 = 23.
The exchange a <-> a', b <-> b' leaves Omega unchanged (Phi is symmetric in its two legs) and exchanges the two cases, so let |b| = r, |b'| = 1.

*Step 1 (N and L as polynomials).* Let |a| = al <= 1, |c| = ga <= 1, x = a.c, u = a.p, v = c.p, A = 1/3 + v/15, C = 1/3 + u/15, P = 1/3 + x/15. As in G2
  g0 = 1 + (x+u+v)/3,  |g|^2 = al^2 A^2 + ga^2 C^2 + P^2 + 2AC x + 2AP u + 2CP v.
(i) *N is increasing in each of x, u, v on the whole cube [-1,1]^3.* There g0 >= 0, and 4/15 <= A, C, P <= 2/5. d|g|^2/dx = 2AC + (2/15)(P + A u + C v) >= 32/225 - (2/15)(4/5) = 8/225 > 0; d|g|^2/du = 2AP + (2/15)(ga^2 C + A x + P v) >= 8/225 in the same way, and the same for v.
(ii) *L is increasing in each of x, u, v at every point of the cube with x + u + v >= -11/5.* For x: dL/dx = (2/3) g0 - 2AC - (2/15)(P + A u + C v) = 2/5 + (2/15)(x+u+v) + (18/225) x - (6/225) u v >= 2/5 - 22/75 - 24/225 = 0, and > 0 if x + u + v > -11/5.
For u: dL/du = (2/3) g0 - 2AP - (2/15)(ga^2 C + A x + P v), and ga^2 C <= C, so it is at least the expression above with (x; u, v) replaced by (u; x, v). For v use al^2 A <= A.
(iii) Real vectors have x + u + v >= -3/2, because 0 <= |a + c + p|^2 <= 3 + 2(x+u+v). So (ii) applies at every real configuration.

*Step 2 (the azimuths).* Let the directions of a, c have the angles s, t in [0, pi] to p, u = al cos s, v = ga cos t. For fixed s, t, x runs over [al ga cos(s+t), al ga cos(s-t)], and every value belongs to real vectors, so (iii) holds on the whole interval. By (i), (ii)
  N <= N^+(s,t) := N at x = al ga cos(s-t),  L >= L^-(s,t) := L at x = al ga cos(s+t).
Let s_1, s_2, s_3, s_4 be the angles of a, b', b, a' to p. Then
  Omega <= N^+(s_1,s_2) N^+(s_3,s_4) / ( L^-(s_1,s_4) L^-(s_3,s_2) ),
a function of four angles in which only neighbours in the cycle a - b' - b - a' - a occur. (Nothing is lost: a, b' on one side of the axis p and b, a' on the other side, all in one plane, give equality.)

*Step 3 (cells) [C], dens_joint.* [0, pi] is divided into intervals for each of the four angles, given by a decreasing sequence of integers from 2^20 to -2^20 (2^20 times the cosines; ANY such sequence is a partition, floats only propose it). On a cell of (s,t), the cosines in [u_l, u_h], [v_l, v_h]:
cos(s-t) is at most the cosine of the distance of the two intervals (1 if they meet), so N^+ <= N at the corner (upper bound of x, u_h, v_h) by (i). cos(s+t) is at least: its value at the two largest angles if their sum is <= pi, i.e. u_l + v_l >= 0; its value at the two least angles if their sum is >= pi, i.e. u_h + v_h <= 0; else -1.
Let k = (x_l, u_l, v_l) be the resulting lower corner (times the norms). run.py checks x_l + u_l + v_l >= -11/5 for every cell. A real point of the cell lies above k in every coordinate, so on the segment from k to it the sum stays >= -11/5, and by (ii) L^- >= L(k).
For the products: M_1(s_1,s_3) = max over the cells of s_2 of N^+(s_1,s_2)/L^-(s_3,s_2), M_2(s_1,s_3) = max over the cells of s_4 of N^+(s_3,s_4)/L^-(s_1,s_4), upper bounds; Omega <= M_1 M_2. A cell of s_1 (or s_3) for which M_1 M_2 < 23 for all cells of the other one is finished. In the same way with the maxima over s_1 and s_3
for the cells of s_2 and s_4. The remaining cells are halved, and the test is repeated with them only. When for one of the four angles no cell is left, the claim is proved: a configuration with Omega >= 23 would lie, for each angle, in a cell that is never finished.
*Rounding.* All numbers are int64. Sines: s = isqrt(2^40 - c^2) and s + 1. With D = 25 * 2^20 the cosines x, u, v are exact integers over D (r = 3/5), products are floor(ab/D) with |a|, |b| <= 36 D < 2^30, so one floor loses less than 1. In 225 D |g|^2 each of the three squares has an error below 2 and each of the three double products one below 4
(floor of a product of a floored factor with |x| <= D: below 2, times 2), in 225 D g0^2 = 25 (3D + x + u + v)^2/D one below 25; together below 50, which is added to N and subtracted from L. N/2^10 is rounded up (floor + 1), 2^52/L is rounded up, their product (below 2^63: N < 2^36, L >= 2^27 checked) divided by 2^20 is rounded up: units 2^-22;
the product of two such numbers is compared with 23 * 2^44. The least value of E_END2 is 22.953 (local maximization in floating point): 23 is certified, and the same program refuses 22.95.

*Pin omitted.* N(a,c) <= (1 + r/3)^2 + ((1+r)/3)^2 for |a| = 1, |c| <= r (r = 1: 20/9); L(a,a') >= 4/9 (G2); L(b,b') = (1 + r x/3)^2 - (r^2 + 1 + 2 r x)/9, x the cosine, is increasing in x (derivative (2r/3)(1 + r x/3) - 2r/9 > 0), so >= (1 - r/3)^2 - (1-r)^2/9 = 0.6222 at r = 3/5.
So Omega <= 13.86 without a pin; run.py checks that this is <= E_END2.

**D7 (result) [P/C].** For 2 <= H <= 6: D <= E_END2 QMID^{H-2}, QMID = lam(1) lam(3/5)/((2/3) sqrt(KAPPA)) >= 1. Proof: by D3, for one common choice of b~, b~',
  K(a,b~')K(b~,a')/(K(a,a')K(b~,b~')) <= prod over the two end sites of [ |Phi(a,b~')| |Phi(b~,a')| / ( l(Phi(a,a')) l(Phi(b~,b~')) ) ] * prod over the interior sites of [ ||T(a,b~')|| ||T(b~,a')|| / (tau tau') ].
Each end factor is sqrt(Omega) < sqrt(E_END2) with its own pin (or none), whichever of b~, b~' is the short one there. Interior sites: the two numerators give lam(1) lam(3/5), the denominators 2/3 for K(a,a') and sqrt(KAPPA) for K(b~,b~'). H = 1: D <= S <= SIG1^2.
So D <= D_MAX := E_END2 QMID^4 = 12709.6 for every H <= 6. In this version D_MAX is used only for w = 3; section DD has better bounds for H = 5, 6 and uses D7 for H <= 4.

## DD. Pass 4: the density by deletion of the row Y, and the sum of the densities (from #380582)

Section D bounds the density of every intermediate state of pass 4 by one number, 12709 for H = 6. Here: a bound by simultaneous deletions for H = 5, 6, and a telescoping step that needs only the sum of the densities. D7 is still used for H <= 4 and for w = 3.

**Setting.** Notation of D1: rows 1..w, 3 <= w <= Q, H <= 6 sites per row; state i, 1 <= i <= w - 2; Y = row i + 1 with sites Y_1..Y_H and end pins q (at Y_1), q' (at Y_H), or omitted ones; a = row i, a' = row i + 2 are the facing rows of the density, b, b' the integrated ones. With
P1(a) = int rho'(b') K(a,b') db', P2(a') = int rho(b) K(b,a') db, P0 = int int rho(b) rho'(b') K(b,b') db db', D1 says D(a,a') = P1(a) P2(a')/(K(a,a') P0). In rho' all rows i + 2, ..., w are integrated, in rho all rows 1, ..., i. Row 0 and row w + 1 are pins (or omitted).
*Inside state:* row i - 1 >= 1 and row i + 3 <= w exist, that is 2 <= i <= w - 3. *End states:* i = 1 (row i - 1 is missing) and i = w - 2 (row i + 3 is missing); for w >= 4 these are two states, and in each only one of the two rows is missing. For w = 3 the only state i = 1 has both missing.

**DD1 (product formula) [P].** Let y_1, ..., y_H be an order of the sites of Y, the same one for P1, P2 and P0. For F in {P1, P2, P0} let A_F(y_j) be the expectation, in the law of F without Y_{y_1}, ..., Y_{y_j}, of the integral of the factors of the spin Y_{y_j} (Q1). Deleting the sites one after the other multiplies out:
F = (rest of F) * prod_j A_F(y_j). When the whole row is gone nothing links the rows <= i to the rows >= i + 2 or to the fixed row, so the rests are int rho', int rho, and int rho int rho'. They cancel in D:
  D(a,a') = prod_y A_P1(y) A_P2(y) / ( K(a,a') prod_y A_P0(y) ).
The weights inside the rows b, b' never enter; K is not deleted.
*Lower bound of K:* by D3 and D5 (i) (|a_x| = |a'_x| = 1) K(a,a') >= l_1 (2/3)^{H-2} l_H, l_1 = sqrt(L(a_1,a'_1;q)), l_H = sqrt(L(a_H,a'_H;q')), L of D6. So
  D <= [A_P1(1) A_P2(1)/(l_1 A_P0(1))] [A_P1(H) A_P2(H)/(l_H A_P0(H))] prod_{1<y<H} A_P1(y) A_P2(y)/((2/3) A_P0(y)).
The order is 3, 4, 5, 2, 1, 6 for H = 6 and 3, 4, 2, 1, 5 for H = 5, in P1, P2 and P0.

**DD2 (inner sites) [P/C].** Coordinates of section Q: the column of the patch is the row of the rectangle (columns -2..2 = rows i - 1, i, i + 1, i + 2, i + 3), the row of the patch is the position along Y in the direction of the sweep. In P0 all five rows are integrated. In P1 the columns -2, -1 are replaced by the fixed unit vectors a_x (section Q8); P2 is the mirror image (fixed a'_x, integrated rows i, i - 1).
"One row missing" means that column 2 does not exist and its spins are unit pins on column 1.
- *Site 3, the first one, four neighbours.* P0: the ring of section P: sites Y_2, Y_4, b_3, b'_3 and the corners b_2, b_4, b'_2, b'_4. Averaged: Y_1, Y_5 and the spins (i-1, 3), (i+3, 3); each has at most three other neighbours, all fixed: radius 3/5; no two are adjacent and each has one bond into the ring. (Y_1 has b_1, b'_1, q; for H = 5 Y_5 has b_5, b'_5, q'.) Every corner has two fixed outer neighbours, e.g. b_2: b_1 and (i-1, 2). If one row is missing, one of the outer legs of b_3, b'_3 is a pin: radius 1 instead of 3/5, and the corners next to it have a pin.
 P1: Q8, path patch. A contains the four-spin term in both tests.
- *Patch A, H = 6, site 4:* rows -1..2 = positions 3..6. 3 is deleted, 2 is not. Behind: (+-1, position 2) averaged. Its other neighbours (+-2, position 2), (+-1, position 1), (0, position 2) = Y_2 are fixed: 3/5. (+-2, position 2) is fixed: 1. Ahead: pins, 1. Sides (rows i - 2, i + 4 or pins): 1.
- *Patch B, H = 6, site 5:* rows -2..1 = positions 3..6; 3 and 4 are deleted; behind position 2 as in A.
- *Patch B, site 2 (H = 5, 6):* direction downwards, rows -2..1 = positions 4, 3, 2, 1; 3 and 4 are deleted; behind (+-1, position 5): H = 6: neighbours (+-2, position 5), (+-1, position 6) fixed, Y_5 deleted: m(1,1,0) = 1/2 <= 3/5; H = 5: (+-2, position 5), Y_5 (not deleted) and a pin: 3/5.
- *Patch C, H = 5, site 4:* rows -1..1 = positions 3, 4, 5; 3 is deleted; behind position 2 as in A; ahead pins. (Y_2 is still there, so patch B cannot be used.)
The averaged sites of one patch lie on different sides of Y, so they are not adjacent. F of Q4 is affine in each leg vector, so the tests with |v| = r cover all |v| <= r, in particular omitted pins (v = 0). In P1 the column -1 has no spins and only the averaged site with sign + occurs.

| patch | A_P1, A_P2 <= | A_P0 >= | one row missing: <= | >= |
|---|---|---|---|---|
| site 3 | 1.844 | 0.9575 | 1.856 | 0.9305 |
| A | 1.3685 | 1.0275 | 1.441 | 0.9845 |
| B | 1.3945 | 0.9805 | 1.4645 | 0.9045 |
| C | 1.406 | 0.973 | 1.467 | 0.9005 |

In an end state only one of P1, P2 has the missing row (i = w - 2: P1, i = 1: P2; w >= 4), the other one has the patch of the inside states; P0 has it on one side.

**DD3 (the end sites 1 and H, deleted last) [P/C].** Take Y_1; Y_H is the same with q'. All of Y_2, ..., Y_{H-1} are deleted, and after the deletion Y_1 is gone too; Y_H may still be there (H is deleted after 1). In all three laws Y_1 has at most three neighbours: q, and a_1 or b_1, and a'_1 or b'_1.
*Means.* In P1 or P0 condition on everything except b'_1, b'_2 and (i+3, 1). b'_2 has lost Y_2; its other neighbours are b'_3 and (i+3, 2): mean at most m(1,1,0) = 1/2. (i+3, 1) has three other neighbours (its pin, (i+3, 2), (i+4, 1)): 3/5. These two are not adjacent. b'_1 has besides them only its own pin (Y_1 is gone). So |E b'_1| <= mu := m(1, 3/5, 1/2) = 57/110. If the row i + 3 is missing: a pin instead of (i+3, 1), |E b'_1| <= mu_c := m(1, 1, 1/2) = 14/25. The same for b_1. Put mu_1 = mu, mu_2 = mu (inside states) or mu_c (end states), mu_1 <= mu_2; at most one of the two rows has the bound mu_2.
*Upper.* With u = q.a_1: A_P1(1) = 1 + (u + (q + a_1).E b'_1)/3 <= 1 + (u + mu_2 |q + a_1|)/3, and |q + a_1| <= (k^2 + 2 + 2u)/(2k) for every k > 0 (|q + a_1|^2 = 2 + 2u). So 0 < A_P1(1) <= al + be u, al = 1 + mu_2 (k^2 + 2)/(6k), be = 1/3 + mu_2/(3k); k = 7/5. In the same way A_P2(1) <= al + be v, v = q.a'_1.
*Lower.* In P0, given Y_H and everything outside the rows i and i + 2, or more simply given all spins outside the two sets {b_1, b_2, (i-1,1)} and {b'_1, b'_2, (i+3,1)}: Y_1, Y_2 are gone, so the two sets are not linked and b_1, b'_1 are independent, with means s, s', |s| <= mu_1, |s'| <= mu_2 or the other way round. A_P0(1) is the average of 1 + (q.(s + s') + s.s')/3. With S = s + s': s.s' = (|S|^2 - |s|^2 - |s'|^2)/2 and q.S >= -|S|, so
q.S + s.s' >= |S|^2/2 - |S| - (mu_1^2 + mu_2^2)/2 >= -1/2 - (mu_1^2 + mu_2^2)/2. So A_P0(1) >= lo_e := 1 - (1 + mu_1^2 + mu_2^2)/6 > 0. This holds for both end sites, whether the other one is still there or not.
*Together.* [C] end_factor: (al + be u)^2 (al + be v)^2 <= E^2 lo_e^2 L(x,u,v), x = a_1.a'_1, for the cosines of any three unit vectors: degree 2 in each of x, u, v; Bernstein coefficients with bisection, a box is dropped if the Gram determinant is negative on it (as in G). E = 3.41 (inside), 3.56 (end states). So each bracket of an end site in DD1 is <= E.
*Pin q omitted:* A_P1(1) = 1 + a_1.E b'_1/3 <= 1 + mu_2/3, the same for P2, A_P0(1) = 1 + s.s'/3 >= 1 - mu_1 mu_2/3, L >= 4/9 (D6). run.py checks (1 + mu_2/3)^2 <= E (2/3)(1 - mu_1 mu_2/3). Omitted pins of the other rows only make the means smaller.

**DD4 (result) [P/C].** Let f(n, l) = n/((2/3) l), n the product of the upper ends for P1 and P2, l the lower end for P0. Then D <= E^2 f_3 f_A f_B^2 for H = 6, D <= E^2 f_3 f_C f_B for H = 5, D <= E_END2 QMID^{H-2} <= E_END2 QMID^2 for 2 <= H <= 4 (D7, every state), D <= SIG1^2 for H = 1. The largest of these numbers:
  LAM4 = 1498.8 for the inside states, LAM4c = 2409.8 for the end states (before: 12709.6 for all). For w = 3: D <= D_MAX = E_END2 QMID^4 = 12709.6 (D7). [E] The true sup for H = 6 with one integrated row on each side is at least 860 (found by hill climbing).

**DD5 (Lemma TEL2 with the sum of the densities) [P].** In the situation of TEL2 let Lam_k >= 1 bound the density of nu_{i_k}, 0 < k < M, and Lam_0 = Lam_M = 1. Then Var_mu f <= 2 (1 + sum_{0<k<M} Lam_k) ceil((b+h)/h) R sum_x V_x.
Proof. In the proof of TEL2, E|f(Z_{k-1}) - f(Z_k)|^2 <= 2 E|(f-m_k)(Z_{k-1})|^2 + 2 E|(f-m_k)(Z_k)|^2 <= 2 (Lam_{k-1} + Lam_k) E_mu Var(f | outside S_k) = 4 s_k E_mu Var(f | outside S_k), s_k := (Lam_{k-1} + Lam_k)/2. By Cauchy-Schwarz with the weights s_k,
|sum_k d_k|^2 <= (sum_k s_k)(sum_k |d_k|^2/s_k), so 2 Var f = E|f(X) - f(Y)|^2 <= 4 (sum_k s_k) sum_k E_mu Var(f | outside S_k) <= 4 (sum_k s_k) ceil((b+h)/h) R sum_x V_x, and sum_k s_k = 1 + sum_{0<k<M} Lam_k (Lam_0/2 + Lam_M/2 = 1). QED (With equal Lam_k = Lam this is not worse than TEL2.)
*Pass 4* (b = h = 1, M = w - 1, states i = 1..w - 2, overlap 2): the sum is 1 + (w - 4) LAM4 + 2 LAM4c for 4 <= w <= Q, increasing in w; 1 + D_MAX for w = 3; 1 for w = 2 (one step, no intermediate state); w = 1: nothing to do. run.py checks 1 + D_MAX <= SUM4 := 1 + (Q - 4) LAM4 + 2 LAM4c = 87255. So pass 4 costs 2 SUM4 * 2 instead of 2 * 58 * 2 * 12709.6: a factor 8.4 less. R is the bound for the rectangles of at most two rows, or the vector of section OS2 (the proof is the same for every coefficient of V_x).

## B'. The base: rectangles with both sides <= 2 (B'2 is new in this version)

**B'1 (one bond) [P/C].** Let n, k be two adjacent spins with density ~ nu(n) nu'(k)(1 + n.k), nu, nu' products of at most three factors 1 + n.v_i with unit v_i. For unit y let P_y ~ nu(n)(1+n.y).
Let m, C be mean and covariance of the normalized nu, |m| < 1. P_y has the density 1 + z_y.(n - m) w.r.t. nu, z_y = y/(1 + m.y). So TV(P_y, P_y') = (1/2) E_nu |(z_y - z_y').(n - m)| <= sqrt(ga^T C ga), ga = (z_y - z_y')/2.
|z| = 1/(1+m.y) = 1 - m.z, i.e. z^T (I - m m^T) z + 2 m.z = 1: an ellipsoid with centre -m/(1-|m|^2) and (z - z0)^T (I - m m^T)(z - z0) = 1/(1-|m|^2). Hence ga^T (I - m m^T) ga <= 1/(1-|m|^2)
(half the difference of two points of a centred ellipsoid lies in it). If C <= th^2 (1 - |m|^2)(I - m m^T), then TV <= th for all y, y', in both directions; Lemma 5: maximal correlation <= th; Lemma 6 and
"Var(f | k) is a single-site variance": Var f <= (1/(1-th)) (E Var(f | k) + E Var(f | n)).
[C] edge_theta: with z = int nu, g = int n nu, M = int n n^T nu the matrix inequality is X = th^2 (z^2 - |g|^2)(z^2 I - g g^T) - z^2 (z M - g g^T) >= 0 (multiply by z^4).
M = (1/3 + s2/15) I + (1/15) sum_{i != j} v_i v_j^T, s2 = sum_{i<j} v_i.v_j. X = al I + V B V^T; e1, e2, e3 (elementary symmetric functions of its eigenvalues) are 3 al + tr BG, 3 al^2 + 2 al tr BG + e2(BG),
al^3 + al^2 tr BG + al e2(BG) + det BG (G Gram matrix of the pins; the nonzero eigenvalues of V B V^T are those of BG). A symmetric 3 x 3 matrix is >= 0 iff e1, e2, e3 >= 0. For 0, 1, 2, 3 pins the three polynomials are
proved >= 0 on the admissible cosines by Bernstein bisection. THETA_E = 695/1000. [E] the true sup of th^2 is about 0.4797, and the true maximal correlation about 0.467.
*A last factor of any length <= 3/5 (new) [P/C].* The formulas for z, g, M, X do not use |v_i| = 1, only G does. Let v_l be the last of 1, 2 or 3 vectors, |v_l| <= r := 3/5, the others of length 1. Put s = |v_l|^2 = G_ll in [0, r^2] and v_i.v_l = r x_i; then |x_i| <= 1. Each e_j is a polynomial sum_k p_k(c, x) s^k, k <= d, and
e_j = sum_k b_k(c, x) binom(d,k) (s/r^2)^k (1 - s/r^2)^{d-k}, b_k = sum_{i<=k} (binom(k,i)/binom(d,i)) r^{2i} p_i. So b_k >= 0 for all k is enough. For three vectors the point (c_12, x_1, x_2) satisfies det [[1,c_12,x_1],[c_12,1,x_2],[x_1,x_2,1]] >= 0: r^2 times this determinant is the Gram determinant with G_ll = r^2, and it is not less than the one with G_ll = s, which is >= 0.
So the b_k are tested on the same domain as before. (In run.py s is stored as the power 64 of the first variable; the degrees in it stay below 32, checked; a cosine power is at most 18.) Result: TV(P_y, P_y') <= TH_BALL = 675/1000 for every such nu. [E] the true sup of this bound is about 0.6699; 0.66 fails in run.py's test.

**B'2 (a middle site contracts the total variation) [P].** N = (1, n) for |n| = 1; N.w = the Euclidean product in R^4; the cone Q = {w = (w_0, w'): |w'| <= w_0} is the set of all w with N.w >= 0 for all unit n. Let nu >= 0 be an integrable density on the sphere that is positive almost everywhere, P_w ~ nu(n) N.w for w in Q, w != 0, and let TV(P_y, P_y') <= th for all y = (1, e), y' = (1, e') with unit e, e'.
Let u, v be in the interior of Q and (N.u)(N'.v) <= S^2 (N.v)(N'.u) for all unit n, n', S >= 1. Then TV(P_u, P_v) <= th (S - 1)/(S + 1).
*Proof.* a = int nu N lies in the interior of Q, so the section {w in Q: a.w = 1} is compact and convex. The law P_w depends only on the ray of w; scale u and v into the section, u != v (on one ray TV = 0). The line through them leaves the section at p = u + al (u - v) and q = v - be (u - v), al, be >= 0. p, q are not 0 (a.p = 1) and lie on the boundary of Q, so they are positive multiples of vectors (1, e), (1, e').
For w, w' in the section TV(P_w, P_w') = (1/2) int nu |N.(w - w')|, which is homogeneous in w - w'. Since u - v = lam (p - q), lam = 1/(1 + al + be), TV(P_u, P_v) = lam TV(P_p, P_q) <= lam th.
al, be > 0, because u, v are inside. Let N_p be the N with N_p.p = 0 and N_q likewise. From p = u + al (u - v) = v + (1 + al)(u - v): N_p.v/N_p.u = (1 + al)/al; from q = v - be (u - v) = u - (1 + be)(u - v): N_q.u/N_q.v = (1 + be)/be. So S^2 >= (1 + al)(1 + be)/(al be) = 1 + (1 + t)/(al be) >= 1 + 4 (1 + t)/t^2 = ((2 + t)/t)^2, t = al + be.
So S >= (1 + lam)/(1 - lam), i.e. lam <= (S - 1)/(S + 1). QED (T1 is this statement with th = 1.)
*Use.* K_MID := (SIG1 - 1)/(SIG1 + 1). Let n be a middle site with at most two pins between k and k', and k(k, k') = int (1 + n.k)(1 + n.k') prod(1 + n.pin) dn = N_{k'}.u(k), u(k) = int prod(1 + n.pin)(1 + n.k) (1, n) dn, inside Q. By G3 (H = 1; without pins S = 4 <= SIG1^2) every cross ratio of k(., .) is at most SIG1^2, so the lemma applies to u(k), u(k~) with S = SIG1.

**B'3 (path of three) [P].** Sites n2 - n3 - n4, n3 with <= 2 pins, n2 and n4 with <= 3 pins. Given n2, the density of n4 (n3 integrated) is ~ nu(n4) N_{n4}.u(n2), nu the product of the pins of n4. By B'1 and B'2 two such laws differ by at most THETA_E K_MID in total variation; the same with n2 and n4 exchanged. Lemmas 5 and 6: Var f <= (1/(1 - THETA_E K_MID))(E Var(f | n2) + E Var(f | n4)).
Given n2, (n3, n4) is a bond with <= 3 pins at each site, B'1. So Var f <= C_EDGE/(1 - THETA_E K_MID) (V_2 + 2 V_3 + V_4), V_x = E Var(f | all but x), C_EDGE = 1/(1 - THETA_E).

**B'4 (2 x 2) [P].** Cycle n1 n2 n3 n4, two pins (or omitted legs) per site. Integrate n2, n4: independent given (n1, n3), so given n1 the density of n3 is ~ nu(n3) (N_{n3}.u_2(n1)) (N_{n3}.u_4(n1)), nu the product of the at most two pins of n3, u_2, u_4 as in B'2 for the middle sites n2, n4. Change n1 to n1~ first in u_2, then in u_4.
In the first step the other factor N_{n3}.u_4(n1) is a constant times 1 + n3.v, v the mean of n4 under the density ~ (its pins)(1 + n4.n1), at most three unit factors: |v| <= 3/5 (MB1). So the base density has at most two unit factors and a last one of length <= 3/5, and B'1 (last factor) with B'2 gives TV <= TH_BALL K_MID. The second step is the same with u_2(n1~) in the base density.
So the total variation is at most 2 TH_BALL K_MID < 1, the same from n3 to n1 by symmetry, and Lemmas 5, 6 give Var f <= (1/(1 - 2 TH_BALL K_MID))(E Var(f | n1) + E Var(f | n3)).
Given n1 the rest is the path n2 - n3 - n4 with n1 as third pin of n2, n4; given n3 the path n4 - n1 - n2. Adding, every V_x gets the coefficient 2 C_EDGE/(1 - THETA_E K_MID): n2 and n4 once from each update, n1 and n3 with 2 from one update. So
R_BASE = 2 C_EDGE/((1 - THETA_E K_MID)(1 - 2 TH_BALL K_MID)) for 2 x 2, C_EDGE for 1 x 2, 1 for 1 x 1. Value 20.7131 (#380582: 37.7544). [E] The largest true constant found by climbing is 3.33.

## MB. Two small lemmas used by the deletion argument

**MB1 (mean of a spin with three factors) [P].** Let 0 <= a, b, c <= 1 and m(a,b,c) = ((a+b+c)/3 + abc/5)/(1 + (ab+bc+ca)/3), the mean of n.e for the density ~ (1+a n.e)(1+b n.e)(1+c n.e), |e| = 1. If n has a density ~ prod_i (1 + n.v_i), |v_1| <= a, |v_2| <= b, |v_3| <= c, then |E n| <= m(a,b,c), and m is increasing.
Proof. *Monotone:* tilting a law of x = n.e by 1 + t x changes the mean by t Var(x)/(1 + t E x) >= 0, and the tilt by 1 + t'x, t' > t, is a further tilt of the t-law by the increasing function (1+t'x)/(1+tx). So we may take |v_1| = a, etc. (a vector of smaller length has a smaller bound).
*Lengths 0 or 1:* with j unit factors, L1 and rotation averaging about any axis give |E n| <= j/(j+2) (section D2), and m(1,1,1) = 3/5, m(1,1,0) = 1/2, m(1,0,0) = 1/3, m(0,0,0) = 0. *Induction on the number of lengths strictly between 0 and 1.* Let c = t be such a length, v_3 = t v, |v| = 1.
1 + t n.v = (1-t) 1 + t (1 + n.v), so E n = (1-w) mu_0 + w mu_1, with mu_0, mu_1 the means for the third factor 1 and 1 + n.v, w = t(1+g)/(1+t g), g = mu_0.v. By induction |mu_0| <= m(a,b,0) =: m0, |mu_1| <= m(a,b,1) =: m1, and m0 <= m1. w increases in g <= m0. So |E n| <= (1-w0) m0 + w0 m1 with w0 = t(1+m0)/(1+t m0),
and this is the same decomposition for aligned vectors, i.e. m(a,b,t). QED (This is #300677's argument, written out.)

**MB2 (sweep with fixed spins) [P].** Let Sg be a set of sites of the bridge that are not deleted in a part of the sweep, K_s the partition function with the spins sg = s fixed. For a deletion, K_before/K_after = int K_before,s ds / int K_after,s ds is an average of the ratios A_s = K_before,s/K_after,s (weights K_after,s).
So if lo <= A_s <= hi for all s and all facing configurations, the same holds for the full ratio, and its log oscillation is at most log(hi/lo). (Used with Sg = row 1, or row H.)

## Q. Spin patches: 5 columns, one row behind the deleted site

**Q1 (the ratio) [P].** When a site (0,y) is deleted whose neighbour behind it, (0,y-1), is already gone, A = 1 + E(n_L.n_D + n_D.n_R + n_L.n_R)/3 in the law AFTER the deletion, L = (-1,y), R = (1,y), D = (0,y+1)
(integrate the fresh spin: <n_i n_j> = d_ij/3, odd moments 0). Rows are counted relative to y in the direction of the sweep. The patch is S = {-2..2} x {lo..hi} minus {(0,k): lo <= k <= 0}, lo <= 0 < hi (lo = 0 only for "free edge": there the neighbour behind is absent instead of already gone). Condition on all spins outside S and
outside a set of auxiliary sites. The auxiliary sites used below form disjoint trees, no two of them in different trees are adjacent, and each tree has exactly one edge into S. Integrating a tree gives a positive
constant times 1 + n_x.w with |w| <= the bound m(...) computed from the leaves to the root. So E(...) is an average of its values for the law on S with leg vectors v_i, |v_i| <= r_i, one per outer edge,
and lo_f <= A <= hi_f follows if it holds for ALL such leg vectors.

**Q2 (radii) [P].** (Every other outer edge has radius 1.)
- *Behind*, (+-1, lo-1), when (0,-1), (0,-2), ..., are deleted down to (0,lo-3) (that is |lo-3| rows): (+-1,lo-1) has the neighbours (+-2,lo-1) (fixed), (0,lo-1) (deleted) and (+-1,lo-2);
  (+-1,lo-2) has (+-2,lo-2) (averaged, three legs: p), (0,lo-2) (deleted) and (+-1,lo-3); (+-1,lo-3) has (+-2,lo-3), (+-1,lo-4) (fixed) and (0,lo-3) (deleted): 1/2.
  So the radius is S_LOW = m(1, m(p,1/2,0), 0) = 2/5. The tree is {(+-1,lo-1), (+-1,lo-2), (+-2,lo-2), (+-1,lo-3)}. For lo = -1 this needs four deleted rows behind, for lo = -2 five (rows -1..-5).
- With fewer deleted rows ("start"): only (+-1,lo-1) is averaged, three legs: p.
- *Ahead*: (+-1,hi+1) averaged, three legs or fewer: p; (0,hi+1), (+-2,hi+1) are fixed. If hi + 1 is the row that is held fixed, or outside the rectangle (pins), all radii ahead are 1.
- *Sides*, bridges with r >= 3 only ("wide"): (+-3,0) averaged, p; for the patch "wide, long" also (+-3,2) averaged, p. Each of them has three other neighbours, which are fixed. For width 5 the outer edges of (+-2,k) lead to the facing columns: 1.
Averaged sites of different trees are not adjacent: they are at (+-1,lo-1..lo-3), (+-2,lo-2), (+-3,0), (+-3,2), (+-1,hi+1), and |x| >= 1 with different signs of x are never adjacent.

**Q3 (which row uses which patch) [P].** Sweep over the rows 4..H-3 with row 1 held fixed (#300677; MB2), the first deletion (seam) has four neighbours and is not treated here. j = number of rows deleted directly behind.
- j = 1, 2, 3: "start" (rows -1..2, S = p). Needs the rows y-2..y+3 inside 2..H: yes for 5 <= y <= H-3 (row y+3 = H may have pins; downward: row y-3 >= 2 or fixed).
- j >= 4: the start patches again ("wide, start" for r >= 3, "start" for width 5). Their only averaged sites behind are (+-1, lo-1) with at most three legs, so more deleted rows behind do no harm. (#371675 used two more patches "wide" and "width 5" with the radius S_LOW here.)
- "long" (rows -1..3, S_LOW, sides 1): needs in addition row y+4 <= H, so rows y <= H-4 (downward: the averaged row y-4 >= 2, so y >= 6). It is used for width 5 (sides 1).
  The rows with j >= 4 of wide bridges use the stronger "wide, long" (rows -1..3, S_LOW, sides p in the rows 0 and 2) under the same condition on y: the row y+2 (downward y-2) lies inside the rectangle and is not the fixed row 1. The rows with j = 1, 2, 3 of wide bridges use "wide, start" (rows -1..2, S = p, sides p in row 0).
  So for j >= 4 the start patches are needed only for row H-3 of the bridges of width 5 and for the rows H-3 (upward) and 5 (downward) of wide bridges.
- Heights H >= 35 of wide bridges may also start in the middle, at row ym: rows ym, ym+1..ym+3, then ym-1 down to 4, then ym+4..H-3. A row of the last two groups has at least 4 deleted rows directly behind it, so j >= 4 (if H is so small that fewer than three rows ym+1.. exist: at least one more than their number).
- Row 4 in a downward sweep: the row ahead of the patch is row 1, fixed: all radii ahead 1 ("row 3" patch).
- Rows 3, 2, H-2, H-1, in this order, in the full bridge without a fixed row, H >= 12: row 3 has the rows 4..H-3 (at least 6) deleted behind; patch rows 4,3,2,1, ahead: pins, or row H if the transverse direction is periodic (then hold it fixed): radii 1.
  Row 2: patch "row 2", lo = -2, hi = 1: rows 4,3,2,1; five deleted rows 3..7 behind it: S_LOW. H-2, H-1 in the same way, mirrored. H >= 12 keeps the trees behind rows 3, 2 (rows <= 8) away from the held row H, and those behind H-2, H-1 (rows >= H-7 >= 5) from row 1.

**Q4 (test) [P].** Fix x and let F(v) = int prod_{bonds of S}(1 + n.n') prod_{legs}(1 + n.v_i) [6(1-x) + 2(n_L.n_D + n_D.n_R + n_L.n_R)] prod dn. A(v) - x = F(v)/(6 Z(v)), Z > 0. F is affine in every v_i, so it is enough to have F > 0 (x = lo_f; for x = hi_f: -F > 0) at
v_i = r_i u_i, |u_i| = 1. For a unit vector u, 1 + r n.u = <u| I + r n.sigma |u>, so F(v) = <u_1 ... u_k| O |u_1 ... u_k> with an operator O on k qubits (a product vector of spinors). Two legs of radius one at the same site enter as
<n n| rho_u x rho_u' |n n>, so only the projection of |u u'> to the symmetric subspace matters: spin 1 instead of 1/2 x 1/2 (a product vector is never antisymmetric, so its projection is not 0). O > 0 implies F > 0. The set of all unit u is invariant under u -> -u, so the signs of the legs of the left part (columns -2, -1) may be
reversed ("flip"); this changes O (a partial time reversal) but not the statement. We flip for the lower bound.

**Q5 (reduction by total spin) [P].** O commutes with rotations (also after the flip). So the space is a sum over J of (multiplicity space) x (spin J), O = sum M_J x 1, O > 0 iff all M_J > 0. For highest-weight vectors Psi_a, Psi_b of spin J: M_J(a,b) = <Psi_a|O|Psi_b>. Take
Psi = sum_m c_m |ja,m>|jb,J-m> with |j,m> = (S-)^(j-m)/(j-m)! |j,j>; c is fixed by S+ Psi = 0, S+|j,m> = (j+m+1)|j,m+1>, c_m (ja+m+1) + c_{m+1}(jb+J-m) = 0. For u = |ja,ja>|jb,J-ja> the spin-J highest-weight component of u is lam Psi, lam = <Psi|u>/<Psi|Psi> > 0 (squared norms
binomial(2j, j-m)), and O does not connect different J, so <Psi_a|O|u_b> = lam_b M_J(a,b). So one column vector per state is enough. The dimensions are checked: sum_J (2J+1) dim M_J = dimension of the space.
All spin bases are integer (kernel of S+ by exact elimination, multiplied by an integer triangular matrix with nonzero diagonal, a change of basis that only improves the conditioning). The space is split as (columns -2,-1) x (column 0) x (columns 1, 2).

**Q6 (positive definiteness) [P/C].** N = lam M_J is computed exactly in integers. D M_J D with a positive diagonal D (float proposals: integers u_i times powers of two) is rounded to an integer matrix G; err_i bounds the rounding error sum_j |G_ij - (D M_J D)_ij| exactly. A float Cholesky factor of G - delta I is rounded to
integers L, R = G - delta I - L L^T is computed exactly, and delta > sum_j |R_ij| + err_i for every i is checked. Then D M_J D = L L^T + delta I + R + (error) > 0 by Gershgorin.
Validity never depends on a float: a bad proposal can only make the check fail.

**Q7 (values) [C].** Each interval is certified by the test of Q4 to Q6; osc is an upper bound of log(hi/lo).

| patch | rows | sites | radius behind | used for | interval of A | osc |
|---|---|---|---|---|---|---|
| long | -1..3 | 23 | 2/5 | width 5, j >= 4 otherwise, both facing columns fixed | [1.0467, -] | |
| one side, long | -1..3 | 23 | 2/5 | width 5, j >= 4, one side averaged (section OS1) | [-, 1.1587] | |
| free edge | 0..2 | 14 | none | the row at the free edge of a strip (section ST4) | [1.0688, 1.1240] | .0504 |
| wide, long | -1..3 | 23 | 2/5 | r >= 3, j >= 4 otherwise | [1.0539, 1.1545] | .0912 |
| wide, start | -1..2 | 18 | 3/5 | r >= 3, j = 1, 2, 3 and rows H-3, 5 | [1.0385, 1.1706] | .1198 |
| start | -1..2 | 18 | 3/5 | width 5, j = 1, 2, 3 and row H-3 | [1.0320, 1.1779] | .1323 |
| row 3 | -1..2 | 18 | 2/5 | rows 3, H-2; row 4 downward | [1.0328, 1.1760] | .1299 |
| row 2 | -2..1 | 17 | 2/5 | rows 2, H-1 (and H if periodic) | [0.9823, 1.2036] | .2032 |

For "long" and "one side, long" only the end that is used is certified. In "one side, long" the legs of (-2, k) have the radius 1 (left: facing column fixed), those of (2, 0) and (2, 2) the radius p, of (2, -1), (2, 1), (2, 3) the radius 1; in "free edge" the outer legs of (+-2, 0) have the radius 1/2, those of (+-2, 1), (+-2, 2) the radius 1, there are no rows behind.
Before: P1 about .145, P2 .1501, Row5 .2115, Row6 .1979, and the 8-site Row3 and 5-site Row2 patches (kept only for H < 12).

**Q8 (patches for pass 4) [P/C].** Three variants of the test Q4 to Q6 are used in section DD.
(a) *One side fixed.* n_L = a_0 =: u is a fixed unit vector and (0, k), 1 <= k <= hi, has the fixed unit vector a_k in place of its bond to (-1, k); the columns -2, -1 do not exist. (The fixed spins a_y with y <= 0 have lost their only bond.) F(v) = int prod (1 + n.n') prod (1 + n.v_i) [6(1-x) + 2(u.n_D + n_D.n_R + u.n_R)] is affine in the legs, in the a_k and in u;
u enters through the operator 1 or sigma_c on its own qubit (<u| sigma |u> = u). (0, hi) has two unit legs, a_hi and the one ahead: spin 1. The space is split as (column 0) x (qubit of u) x (columns 1, 2); the three marks enter symmetrically, so the test of Q5, Q6 is the same with these three parts; the bonds between the columns 0 and 1 pass the middle part as the identity.
O commutes with rotations, since u rotates too. Only the upper end is needed; no flip.
(b) *One row missing.* Column 2 does not exist; (1, y) has a unit leg in its place. In the row lo of column 1 there are then two different legs (1 and 3/5): 1/2 x 1/2, not spin 1.
(c) *Four neighbours.* A = 1 + (six pairs n_i.n_j)/3 + (three products (n_i.n_j)(n_k.n_l))/15. The four-spin term is now part of the operator (before: bounded by +- p^4/5 beside the test); 60 (A - x) has integer coefficients. For the ring of section P this gives the interval [0.9575, 1.496] (before [0.9302, 1.5093]); one outer leg with radius 1 instead of 3/5 (one row missing): A >= 0.9305.
 With a_3 = u fixed: sites on the path Y_2 - b'_2 - b'_3 - b'_4 - Y_4, marks on Y_2, b'_3, Y_4 and u. Legs: Y_2: a_2 and Y_1 (averaged: 3/5; its neighbours a_1, b'_1, q are fixed); b'_2: b'_1 (fixed: 1) and (i+3, 2) (averaged: 3/5, three fixed neighbours; pin: 1 if the row is missing); b'_3: (i+3, 3) (fixed or pin: 1); b'_4, Y_4 in the same way. The averaged spins Y_1, Y_5, (i+3, 2), (i+3, 4) are pairwise not adjacent and have one bond into the path each. 10 legs; the test is done on S_z = 0 (every total spin occurs there, because the number of legs is even): dimension 252, or 132 with spin 1 at b'_2, b'_4.

## E2. The last two rows by a direct cross ratio

**E2.1 [P].** Let H >= 12, transverse direction open, rows 2..H-1 of the middle column deleted. The sites (0,1), (0,H) that remain are not adjacent. With the normalized laws rho_a, rho'_a' of the left and the right half (middle column absent)
K_rem(a,a') = Z(a) Z'(a') int int rho_a(dl) rho'_a'(dr) g_1(l_1,r_1) g_H(l_H,r_H), g(l,r) = 1 + (l.r + q.l + q.r)/3, l_1 the spin at (-1,1), r_1 at (1,1), q the pin of (0,1), |q| <= 1.
Condition on everything except the trees {(-1,1); (-2,1); (-1,2), (-1,3), (-2,3), (-1,4)} (and the mirror images at the right and at row H; H >= 12 keeps them apart). l_1 has the pin (1), (-2,1) (p) and (-1,2), whose neighbours are (-2,2) fixed,
(0,2) deleted, (-1,3): S_LOW = 2/5 as in Q2. So |mean of l_1| <= mu = m(1,p,2/5) = 134/265. g_1 g_H is affine in each spin and the trees are conditionally independent, so K_rem/(Z Z') is a mixture, with product mixing measure depending on a and on a' separately, of
G(x,y) = g_1(x_1,y_1) g_H(x_H,y_H), |x|, |y| <= mu.

**E2.2 [P].** A mixture int int s_a(dx) s'_a'(dy) G(x,y) with G > 0 has CR <= sup CR(G): K(a,b)K(c,d) = int s_a(x1)s'_b(y1)s_c(x2)s'_d(y2) G(x1,y1)G(x2,y2) <= CR(G) int (same measure) G(x1,y2)G(x2,y1) = CR(G) K(a,d)K(c,b). And log CR(G) <= log CR(g_1) + log CR(g_H).

**E2.3 [P].** g(l,r) = int (1+n.q)(1+n.l)(1+n.r) dn is a Gram kernel, so by G1 CR(g) <= sup g(x,x)g(y,y)/g(x,y)^2. Let c = (x+y)/2, e = (x-y)/2, t = |c|, T = 1 + (t^2 + 2 q.c)/3, E = |e|^2/3. Then g(x,y) = T - E and g(x,x), g(y,y) = T + E +- (2 c.e + 2 q.e)/3, so
sqrt(g(x,x)g(y,y)) <= T + E. T >= 1 + (t^2 - 2t)/3 and E <= (mu^2 - t^2)/3 (since |c|^2 + |e|^2 = (|x|^2+|y|^2)/2 <= mu^2). (T+E)/(T-E) decreases in T and increases in E, so it is at most
[1 + (mu^2 - 2t)/3] / [1 - (mu^2 + 2t - 2t^2)/3]. This is <= s for all t iff s(1 - mu^2/3) - (1 + mu^2/3) >= (2/3)((s-1)t - s t^2), whose right side is at most (s-1)^2/(6s). [C] s = 1.192 satisfies it. log CR(g) <= 2 log s =: lcr_open <= .3514.
So the two rows together add 2 lcr_open to log CR(K) instead of 2 * 2 osc_r1 = 2.57.

**E2.4 (periodic transverse direction) [P].** (0,1) and (0,H) are adjacent. After rows 3, 2, H-2, H-1 delete row H with the patch "row 2": the site ahead is (0,1), the patch rows are H-2, H-1, H, 1, ahead of it row 2 with (0,2) missing: osc_n2. Then row 1 is the last site: g with q = 0, and l_1 has the neighbours
(-2,1) (1), (-1,2) and (-1,H) (both S_LOW): |mean| <= mu0 = m(1,2/5,2/5), g in [1 - mu0^2/3, 1 + mu0^2/3], log CR <= lcr_free = 2 log((1+mu0^2/3)/(1-mu0^2/3)).
W is half the bound of log CR(K). So the end rows cost in W at most endsn = 2(osc_n3 + osc_n2) + max(lcr_open, osc_n2 + lcr_free/2) = 1.0226 (before: 2(osc_r3+osc_r2+osc_r1) = 2.2492). For H < 12 the old values are used.

## RC. Barriers and row costs

**Used from #300677, section 3 [R].** The class of consistent domains of a rectangle G with (partly omitted) pins; the stopped trail expansion of C = E[n_u.n_v] for two distinct surviving neighbours u, v of a removed centre c (weights: ratio rho/3 at a first departure, 1/5 at a
revisit, forbidden otherwise; value 1 or 3/5 on reaching v, the same in both laws); rho = B/A with A = 1 + (C_fg + C_fo + C_go)/3, B = 1 + C_fg/5 (o the exit, f, g the other neighbours); the (H1) ring bounds rho <= 1000/961 (straight), 200/187 (turn) at every
departure site of depth >= 3 whose radius-two neighbourhood contains no defect; free correlations are >= 0, so rho_0 <= 1; omitted legs by averaging over opposite pins. d_F(x) is the depth of x with respect to the face F (first layer: 1). Records: the last vertices of a trail relative to the present
one, kept while age + distance <= m; an upper bound of a sum over trails is obtained from the walks that forget the rest [R].

**RC1 (barrier as an optimal stopping problem) [P].** Fix a face direction and t > 1, weights w(i,e) >= 0 of the step e from the record i, D(e) the displacement of e towards the face. Let a >= 0 be a function on the records with a(i) >= 1 if all earlier vertices of i lie strictly farther from the
face than the present vertex, and a(i) >= sum_e w(i,e) t^{D(e)} a(i') for every i. Then the total weight of all walks that start with record s at distance n >= 0 from the half plane {d_F <= b}, all earlier vertices of s lying outside this half plane, and end at their first visit of it is at most a(s) t^{-n}.
Proof. Let S_N(i,n) be the weight of those that arrive within N steps from the record i at distance n >= 1, S_N(i,0) = 1. At an arrival all earlier vertices (those of s by hypothesis, the others because it is the first visit) are strictly farther, so a >= 1 there and the claim S_N(i,n) <= a(i) t^{-n} holds for n = 0 at arrivals. For n >= 1,
S_{N+1}(i,n) = sum_e w(i,e) S_N(i',n - D(e)) <= sum_e w(i,e) a(i') t^{D(e) - n} <= a(i) t^{-n}. Let N -> infinity. QED
The hypothesis on s cannot be dropped for a first step c -> u away from F with c in the half plane. In every use below d_F(c) > b, so the earlier vertex c of the start record lies outside. A trail from a neighbour u of c has n >= d_F(c) - 1 - b, so with D_tier = t max_s a(s) over the four one-step records its weight is <= D_tier t^{b - d_F(c)}. #329941 used a solution started from a = 1 everywhere and divided by its least value on the arrival records; the least solution of the inequalities above is
never larger. With section DW the records are replaced by the states of DW4 and the sum over e by the largest row; the induction is the same, step by step, with DW4 for the comparison with genuine trails. [C]: with the states of DW4 D_0 = 1.4205 (tier H1, T_0 = 1.275, weights of DW8), D_I = 1.6250 (int, T = 1.465); #353386 had T = 1.19 and 1.36. If every correlation used is >= -eps then A >= 1 - eps and B - A <= (4/5) eps, so rho <= 1 + (4/5) eps/(1 - eps): int eps = EPS = 7/400 [R, #329941 had 1/100]. These bounds of rho are the caps in DW2; the tier int uses the classes of DW2.

**RC2 (boundary error for a stopping rule b = (b_F)) [P given the above].** Let c have depths d_F >= b_F + 4 and b_F >= 7 for all F (6 would do without DW; DW1 is applied at departures of depth >= b_F + 1 and looks two layers further). The first trail runs from u to v or to S = {d_F <= b_F for some F}. Its departure sites have d_F >= b_F + 1 for all F; the rule is *admissible* for a tier if eps_2a(b + 1) <= eps_tier,
eps_2a(d) = (9/25) D_0^2 (sum_F T_0^{3 - d_F})^2, the bound for the total boundary contribution of a centre with depths d >= 6 when both trails use the H1 weights (DW8) and stop at depth 2 and 4 ((2a) of #300677). All pairs at the departure site then have correlation >= -eps_tier: trails that reach v contribute >= 0. So the weights of the tier are valid.
If the first trail stops at y, d_{F0}(y) = b_{F0}, start the second one from v with H1 weights and stop at S' = {d_{F0} <= b_{F0} + 2} or {d_F <= 2 for some F != F0}. Its departure sites have d_{F0} >= b_{F0} + 3, so their radius-two neighbourhoods do not contain y, and depth >= 3. It ends at z with either d_{F0}(z) = b_{F0} + 2 or d_{F0}(z) >= b_{F0} + 3;
in both cases y and z are at distance >= 2. Given everything else the spins at y and z are independent with means of norm <= 3/5 (three factors left), so the last factor is <= 9/25. With RC1 for both trails (the second bound is uniform in the first trail) the boundary part of C is at most

    err_tier(b; d) = (9/25) D_tier D_0 sum_{F0} T_tier^{b_{F0} - d_{F0}} ( T_0^{b_{F0} + 2 - d_{F0}} + sum_{F != F0} T_0^{2 - d_F} )   in absolute value.   QED

#329941's code uses this for a few rules b, without a written proof; here it is used in RP1 and RP5, where the rules are stated.

**RC3 (costs of the rows).** A row y with three neighbours and j >= 1 deleted rows directly behind it costs the oscillation of the patch that section Q (Q3) allows for it, or its response bound (TB7) if that is smaller. #371675 also intersected the patch interval with trail bounds for A; this is not used any more (nor the tier "mid").

**RC4 (all heights) [P].** The sum of the row costs is W(H) = (ends) + (row y_m, four neighbours) + rows y_m + 1..y_m + up, then y_m - 1..4, then y_m + up + 1..H - 3, up = min(K, H - 3 - y_m), K = 3: every row of the second group has at least up + 1 deleted rows behind it, every row of the third at least K + 1. Each row costs at most min(patch cost, response cost). The patch cost does not depend on the depths, the response cost does not increase when a depth grows.
For H >= H_CUT take y_m = Y0 = H_CUT/2: the rows up to Y0 + K cost at most what they cost for H = H_CUT, and the row y = H - 2 - k has upper depth k + 3 and lower depth >= Y0 + K and at least K + 1 deleted rows behind it, so the sum over k >= 1 is bounded by the sum in run.py with a geometric tail. All H < H_CUT are computed one by one.
Heights H <= 6 (DW6). *Two constants [P].* Let a site be deleted whose neighbour behind it is already deleted. (i) If its three neighbours are sites, each of them has at most three other factors, and they are not adjacent to each other. Given all other spins they are independent with means of norm <= 3/5 =: p, so A = 1 + (sum of the three products)/3 lies in [1 - p^2/2, 1 + p^2], log ratio < 0.51 (checked).
(ii) If the site ahead is replaced by a unit pin, A lies in [1 - (1 + 2 p^2)/6, 1 + (p^2 + 2p)/3] (lower end: 2(ab + bc + ca) = |a + b + c|^2 - |a|^2 - |b|^2 - |c|^2), log ratio < 0.8 (checked). An omitted leg is an average over pins. A first deletion with four unit neighbours costs 2.4 [R].
*H <= 4:* sweep from row 1: at most 2.4 + 0.51 (H - 2) + 0.8 for H >= 2, 2.4 for H = 1; at most 4.22. *H = 5, 6:* delete row 3 first. The ring patch at the seam (section P) conditions on all spins except the ring and averages the four sites at distance two in the axial directions, here (+-2, 3), (0, 1), (0, 5); each has three other factors (row 1, and row 5 if H = 5, with the pin), so the radius 3/5 of the patch is right and the cost is osc_4n.
Then rows 4, .., H and 2, 1: rows 1 and H cost 0.8, the other H - 3 rows 0.51: osc_4n + 0.51 (H - 3) + 1.6 <= 3.62 (these heights occur only with open transverse direction). QED

## DW. Smaller departure weights

Until now the ratio at a first departure was bounded by rho_0 <= 1 (free law) and rho_tau <= 1 + (4/5) eps/(1 - eps) (all correlations >= -eps). But rho = B/A with A = 1 + (C_fg + C_fo + C_go)/3 and B = 1 + C_fg/5, and the correlations of two perpendicular neighbours are clearly positive when their common corner site is still intact.

**Visited sites.** For a trail in a consistent domain call a site *used* if it is removed, or has status 1, or is the removed centre c. A trail makes every site used from which it has departed. All other sites are *fresh* (status 0): no used bond, except the arrival mark at the present end of the trail.

**DW1 (a fresh corner gives a positive correlation) [P given the inputs of RC].** Let x be a departure site (removed), f and o two perpendicular neighbours of x, z the fourth site of the unit square with x, f, o. Suppose f, o, z are fresh and that the bounds C <= c_o (opposite), c_p (perpendicular) hold for all pairs at f and at z as centres, in every consistent domain.
Suppose that the boundary part at the centre x is at most eps in absolute value when the trails are stopped at depth 2 and 4 ((2a), all depths of x >= 6; free law: eps = 0). If 1 + (c_o + 2 c_p)/3 < 5/3, then
  C_fo >= w^2 - eps,   w = (1 + c_p/5) / (3 (1 + (c_o + 2 c_p)/3)).
Proof. Expand C_fo from f, stopped at o or at the layer. All trails that reach o have nonnegative weight, the boundary part is >= -eps. One of the trails is f -> z -> o: f, z, o are fresh, so the bonds f-z and z-o are present (a fresh site has no used bond) and lie inside the stopping layers. Its weight is (rho_f/3)(rho_z/3) times the value 1 at o (status 0).
Both departures are first departures and turns: the exit is perpendicular to the arrival, so one of the two pairs that contain the exit is the opposite pair and the pair without the exit is perpendicular. rho = B/A decreases in C_fo and C_go, and d rho/d C_fg = (A/5 - B/3)/A^2 < 0 iff A < 5B/3. On the whole range -eps <= C <= c_o or c_p we have A <= 1 + (c_o + 2 c_p)/3 < (5/3)(1 - eps/5) <= 5B/3 (checked). So rho >= its value at the upper bounds; missing neighbours are correlations 0 (c_o, c_p >= 0). QED
*Remark.* 5B/3 - A = (2 - C_fo - C_go)/3 > 0 always, since |C| <= 9/25 for two neighbours of a removed site. So rho decreases in every correlation without any condition; the test in run.py (made with eps, although the lower bound at f and z is only -T_0^4 eps) is not needed.
*Inputs.* Pinned law: departures f, z have depth at least (depth of x) - 2. If eps_2a(depths of x) <= eps then eps_2a(depths of f or z) <= T_0^4 eps, because every term T_0^{3-d} grows by at most T_0^2. So c_o, c_p = (plane sums with the H1 weights of DW8) + T_0^4 eps. Free law: plane sums with the weights 1/3, 1/5, no error (the free law has no pins: all trails that do not reach the target end at a dead end or can be continued; the expansion of #300677 without a stopping layer).

**DW2 (classes) [P].** At a first departure from x with arrival from the back let l, s, r be the left, straight and right neighbour, z_l, z_r the two corners ahead. Call the pair (l, s) *free* if l, s, z_l are fresh, and (s, r) free if s, r, z_r are fresh. With c = w^2 - eps from DW1 every free pair has correlation >= c, every other pair (also (l, r)) >= -eps. Hence, with n free pairs, A >= a_n = 1 + (n c - (3 - n) eps)/3
and rho <= (1 + C'/5)/a_n, C' = c if the pair without the exit is free and C' = -eps otherwise (rho is decreasing in all correlations, so put all of them to their lower bounds).
*Range.* The correlations at x are at most c_o, c_p of DW1 (x is deeper than f, z), so A < 5B/3 on the whole range as in DW1 (or by the remark there). A free pair has c <= C <= c_p, so its lower bound lies in the range. QED
So rho <= R_k, k the class: straight exit with n = 0, 1, 2 free pairs; turn with n = 0; n = 1 where the free pair is the one without the exit; n = 1 where it contains the exit; n = 2. For the free law the same with eps = 0.

**DW3 (marks) [P given the display of #300677].** rho_tau - rho_0 = (1/A_tau)( r_fg/5 - (rho_0/3)(r_fg + r_fo + r_go) ), so |rho_tau - rho_0| <= (1/A_tau)( |1/5 - rho_0/3| |r_fg| + (rho_0/3)(|r_fo| + |r_go|) ). In a class with A_tau >= a and 1/2 <= rho_0 <= R^0 we get the coefficients al = max(R^0/3 - 1/5, 1/30)/a and be = R^0/(3a).

**DW4 (unknown used sites: an adversary) [P].** A walk that forgets its distant past does not know which of the sites l, s, r, z_l, z_r are used. State of the walk: the record (as before) and a set g of sites among the present site and its four neighbours, all of which are used (other known used sites are forgotten). For a state the *choices* are
 - the present site is in the record a second time: one row, every unused direction with weight 1/5 (as before);
 - the present site is in g (used, not in the record): it has status 1 and at most one present bond, so one row per direction, with the single exit e and weight 1/5;
 - otherwise (first departure): one row for each of the sets o = {}, and, if (l,s) is not yet known to be blocked, {l}, {z_l}; if (s,r) is not, {r}, {z_r}; if at least one of them is not, {s}; if both are not, the four sets {l or z_l, r or z_r}. The row has the weights R_k/3 of DW2 where a pair counts as free iff no site of it is in record, g or o. The next state gets g + o (only sites at distance <= 1 of the new site are kept).
Let a >= 0 satisfy a(state) >= max over rows of sum_e w(row, e) (factor of the step) a(next state), and the required values at the ends. Then a bounds the sum over all genuine trails: *for every trail prefix and every state (record, g) such that g is contained in the set of used sites, the weighted sum of its continuations is at most a(record, g) (times the factor of the position).*
Proof. Induction on the number of remaining steps (genuine trails have distinct bonds, so they are finite). Let U be the true set of used sites (c included), g in U. *Status 1 present site:* it has at most one present bond, so at most one continuation, weight 1/5. If the site is in the record or in g, one of the rows contains this step with weight 1/5. If neither holds, the walk treats it as a first departure: the row o = {} has weights R_k/3 >= 1/5 (checked) for every direction not excluded by the record, so it dominates; the next state (record, g) is still correct. *Status 0 present site:* if the pair (l,s) is not free, one of l, s, z_l is in U; if it is not in the record or g already, choose it. If s is in U and at least one pair is undecided, take o = {s}: then both pairs are blocked. Otherwise take l or z_l (whichever is in U) for (l,s) if that pair is undecided and not free, and r or z_r for (s,r) likewise. The union o is one of the listed sets and is contained in U.
In the chosen row a pair counts as free if and only if it is truly free, so the weights are at least the true ones by DW2, and the next state's set is contained in the used sites after the step (x itself is in the record). The induction hypothesis applies to every exit. QED

**DW5 (what is computed with these weights) [P/C].** (a) RC1 for the tier int and for the corner barrier: the same induction with max over rows. (b) The plane sums C_o, C_p. (c) The marked returns: P (completions, free weights) and U (one mark, pinned weights up to the mark), see RP2.

**DW8 (H1 rings by classes) [P given the ring enumeration of #329941, C].** Let x be a first departure of depth >= 3 whose neighbourhood of radius two contains no defect (tier H1). #329941 lists all states of the eight sites around x (present or not, status, which bonds between them and outwards are present; 7962 up to reflection) and tests, for every state and all values of the outer legs, q A - p B > 0, i.e. rho < q/p, with one pair (p, q) for straight exits (961/1000) and one for turns (187/200) [R: that the list is complete].
Here the same exact test is made with a pair (p, q) that depends on the class of DW2: p/q = 961/1000, 981/1000, 1983/2000 for a straight exit with 0, 1, 2 free pairs; 935/1000 for a turn with none; 942/1000 with only the pair without the exit; 963/1000 with only the pair with the exit; 958/1000 with both. So rho <= R_k := q/p in class k, and DW4 holds with these R_k (all >= 3/5).
Proof. Only the class of a state has to be read off correctly. A site of status 0 has no used bond, so its bonds to all present sites are present; it is of kind 1 in the list (all bonds present or replaced by a leg to a removed site, which is averaged), and a site of status 1 is of another kind. If l, s, z_l are fresh, the bonds l-z_l and z_l-s are present. So the pair (l, s) is free iff the three sites have kind 1 and both links are present, which is the test in run.py. The reflection of the list exchanges left and right and keeps the class. QED
No bound of the correlations is used here, so the tier H1 needs no DW1.

## RP. The response bound with a depth profile (replaces (1) of #300677 and the constant M)

Let r = C^tau - C^0 be the difference of the correlation with pins tau and without pins (same domain, same centre c, same pair u, v). h = 1 for an opposite pair, h = H_PERP = 7/5 for a perpendicular one. #300677 / #329941: |r| <= M h sum_F q^{24 - d_F(c)}, M = 4.51, q = 1.32.

**RP1 (statement) [P given RC1, RC2, DW and the kernels below].** Let beta >= 7 with eps_2a(beta + 1, beta + 1, beta + 1, beta + 1) <= EPS, 0 < EPS <= 1/25, q > 1, x_0 >= 4, and f: Z -> (0, oo) with
 (i) f nonincreasing, f(x - 1) <= q f(x) for all x;
 (ii) f(x) >= 18/25 for x <= 0, f(x) >= 9/25 + EPS for x < x_0;
 (iii) for x >= x_0 and each of the four kernels s of RP2:  f(x) >= bd(x) + sum_{|l| <= R} k^s_l f(x - l),
   bd(x) = (9/25) [ D_I D_0 (T_0^2 + 3 T_0^{2 - beta}) (T_I T_0)^{-x} + D_I^2 (T_I^2 + 3 T_I^{2 - beta}) T_I^{-2x} ],   I = tier "int".
Then |r| <= h sum_F f(d_F(c) - beta) for every rectangle, every consistent domain, every admissible centre and pair.

Proof. For a fixed rectangle and fixed pins the class is finite. Let M be the largest value of |r|/(h sum_F f(x_F)), x_F = d_F(c) - beta, attained at some (domain, c, u, v). Suppose M > 1.
*Some x_F <= 0.* u and v are not adjacent and have at most three factors left, so given the other spins they are independent with means of norm <= 3/5; |C^tau|, |C^0| <= 9/25, |r| <= 18/25 <= f(x_F): M <= 1, a contradiction.
*All x_F >= 1, some x_F < x_0.* All depths are >= beta + 1, so C^tau >= -EPS (RC2, eps_2a), and 0 <= C^0; both are <= 9/25: |r| <= 9/25 + EPS <= f(x_F). Contradiction.
*All x_F >= x_0 >= 4.* Expand both correlations from u with S = {some d_F <= beta}. Departure sites have all depths >= beta + 1, so all correlations there are >= -EPS, and DW2 bounds rho_tau (eps = EPS) and rho_0 (eps = 0) by the class of the departure site; the class depends only on the used sites and is the same for both laws.
Here r_fg etc. are the differences for the centre x (the departure site) in the domain with x removed, a member of the same class. On the trails that reach v the last factor is the same in both laws, so the difference of the two products telescopes: factors rho_tau before the mark, rho_0 after it, and |rho_tau - rho_0| is bounded by DW3 at the mark. With |r_fg| <= M h_fg sum_F f(d_F(x) - beta)
and d_F(x) = d_F(c) - l_F(x), l_F the displacement from c towards F, the trails that reach v contribute at most M sum_F sum_x mu(x) f(x_F - l_F(x)), where mu(x) is the total weight of (prefix up to x with the pinned weights R_k/3, 1/5) times (mark coefficient (al h_fg + be (h_fo + h_go))/3 at x) times (completion with the free weights R^0_k/3, 1/5).
*Boundary parts.* For the pinned law use RC2 with b = (beta,..,beta), first trail tier I, second H1: at most (9/25) D_I D_0 sum_{F0} T_I^{-x_{F0}} ( T_0^{2 - x_{F0}} + T_0^{2 - beta} sum_{F != F0} T_0^{-x_F} ). For each unordered pair F, F': T_I^{-x}T_0^{-x'} + T_I^{-x'}T_0^{-x} <= (T_I T_0)^{-x} + (T_I T_0)^{-x'},
because (T_I^{-x} - T_I^{-x'})(T_0^{-x} - T_0^{-x'}) >= 0. Every face is in three pairs, so the sum is at most (9/25) D_I D_0 (T_0^2 + 3 T_0^{2-beta}) sum_F (T_I T_0)^{-x_F}. For the free law the class bounds hold at every depth (they are at most those of tier I, since eps = 0 and the free lower bound c is larger, checked) and there is no defect to avoid except that y must stay fixed: the second trail stops at S' as before, so tier-I weights are valid for both trails: the second term of bd.
(Free law, departures of the second trail at y's neighbours cannot occur, as in RC2.) Together: boundary parts <= sum_F bd(x_F).
*Two ends.* The same bound holds for the expansion from v. Average the two bounds, face by face. Put c = 0. Opposite pair u = (-1,0), v = (1,0): exchanging the ends reflects x -> -x, so the faces E, W get the kernel (N_E + N_W)/2 and the faces N, S the kernel N_N = N_S. Perpendicular pair u = (0,1), v = (1,0): exchanging the ends is the reflection in the diagonal, so E, N get
(N_E + N_N)/2 and W, S get (N_W + N_S)/2. Here N_F(l) is an upper bound for the sum of mu(x) over l_F(x) = l, divided by h.
By RP2 the sum over all marks is at most sum_l k^s_l f(x_F - l), so |r|/h <= sum_F [ bd(x_F) + M (f(x_F) - bd(x_F)) ] by (iii) (h >= 1). With S = sum_F f(x_F), S_b = sum_F bd(x_F) > 0 and |r| = M h S: M S <= S_b + M (S - S_b), i.e. (M - 1) S_b <= 0. Contradiction. So M <= 1. QED
An omitted leg is an average over two opposite pins of the unnormalized quantities [R], so the bound also holds with omitted legs.

**RP2 (kernels by bins) [P/C].** Put c = (0,0), v = (1,0), and cut the displacements l towards a face F into bins [a, b], the first one with b < 0 containing all l <= -R, the last one all l >= R, 0 a bin of its own. With the states of DW4 (memory m) let
 P(z, i) >= the total weight of the completions from (z, i) to v (free weights), P_q(z, i) >= q^{l_F(z)} times the same: P >= max over rows sum_e w^0 P(z + e, i'), P_q >= max over rows sum_e w^0 q^{-l_F(e)} P_q(z + e, i'), with the values 1 and q^{l_F(v)} at v and 0 at c;
 for a bin with b <= 0:  U(z, i) >= max over rows sum_e [ w U(z + e, i') + 1{a <= l_F(z) <= b} ka(row, e) P(z + e, i') ],
 for a bin with a > 0:   U(z, i) >= max over rows sum_e [ w U(z + e, i') + 1{a <= l_F(z) <= b} ka(row, e) q^{-l_F(e)} P_q(z + e, i') ],
 U = 0 at c and v, w = pinned weight, ka = mark coefficient of DW3 (0 at a revisit) summed over the pairs of the directions other than the arrival and the direction that leads to c. One row is used for all terms of a state, the maximum is taken over the rows.
Positions are clipped to [-R, R]^2 as in #300677's return computation: the clipped position of a step is the clip of the true one, an inward step from the wall may stay on the wall, and the larger of the two successors is taken. So U(start) bounds sum k_l over the bin (b <= 0) or sum k_l q^l over the bin (a > 0), over ALL walks, for the true k_l; the walks outside the box are booked in the first and
the last bin, with their true factor q^l, because P_q carries the factor of the steps and not of the clipped position. Proof: DW4 for a marked trail: compare U(state) with the sum over all continuations that carry exactly one mark in the bin; the first step is either marked (term ka P, DW4 for the completions) or not (term w U).
*Use.* For l in a bin with b <= 0, f(x - l) <= f(x - b) since f is nonincreasing. For l in a bin with a > 0, f(x - l) <= q^{l - a} f(x - a) by (i). Hence sum_l k_l f(x - l) <= sum_bins kappa f(x - l_bin) with l_bin = b, kappa = U(start), resp. l_bin = a, kappa = q^{-a} U(start). These kappa, divided by h and averaged over the two ends, are the k^s in (iii): (N_E + N_W)/2 and N_N for the opposite pair,
(N_E + N_N)/2 and (N_W + N_S)/2 for the perpendicular one. N_S for u = (0,1) is computed as N_N for u = (0,-1) (reflection y -> -y).
*Arithmetic.* A float solution V of the fixed-point equation with residual <= g is turned into V + g' S, g' > g, S >= 1 + max over rows sum_e w S(next) (one more solve), rounded up to integers; the inequality is then verified in int64 for every position, state and row. Only this verification matters.   QED

**RP3 (finite check) [P/C].** f is a table for x <= X1 and f(x) = f(X1) q_f^{X1 - x} for x > X1, q_f <= q; f(x) = 18/25 for x <= 0. (i), (ii) are checked on the table. (iii) is checked for x_0 <= x <= X1 + R + 1. For x > X1 + R + 1 all arguments x - l lie in the geometric part, so (iii) divided by f(x) reads
sum_l k_l q_f^l + bd(x)/f(x) <= 1, and bd(x)/f(x) decreases because T_I T_0 > q_f and T_I^2 > q_f (checked). So the case x = X1 + R + 1 implies all larger x. QED

**RP4 (use) [P].** Three neighbours: A = 1 + (C_LR + C_LD + C_DR)/3 and one opposite and two perpendicular pairs, so two values of A for two facing configurations differ by at most (2/3)(1 + 2h) sum_F f(d_F - beta) (common free comparator), and log A by this divided by the lower patch bound A_min. face(d) = (2/3)(1 + 2h) f(d - beta)/A_min.
Four neighbours (row y_m): two opposite and four perpendicular pairs, face4(d) = (2/3)(2 + 4h) f(d - beta)/lo_4n, plus the four-spin term (osc_4pt) as before. Lateral faces: depth r + 1 on both sides. With B := the least integer >= max over d >= X1 + beta of face(d) q^{d - 2} (a constant sequence), the lateral part of a row is at most 2 B q^{1 - r} if r + 1 >= X1 + beta (checked for R_MIN), and the
sum over at most H rows (face4 <= 3 face, checked) is at most J if 2 B H q^{1 - r} <= J. So all later sections keep their form with the new q, B. QED

**RP5 (smaller beta: the corners get their own term) [P given the same inputs].** Let 7 <= beta < beta', let G be a rectangle with both sides >= SIDE >= 2 beta', and let eps_2a(d, max(SIDE + 1 - d, beta' + 1), beta' + 1, beta' + 1) <= EPS for d = beta + 1, ..., beta' + 1. For a pair of adjacent faces F, F' put m_{FF'}(c) = max(d_F(c), d_{F'}(c)). Let f satisfy (i), (ii), (iii) of RP1 with this beta and its x_0, and let g satisfy
(i) and (ii) with 18/25 for x <= 0 and 9/25 + EPS for x < y_0, y_0 >= 4, and (iii) for x >= y_0 with bd replaced by
   bd'(x) = (9/25) T_c^{-x} D_c [ D_0 (T_0^{2-x} + 3 T_0^{2 - beta - x_0}) + D_I (T_I^{2-x} + 3 T_I^{2 - beta - x_0}) ].
Here D_c = T_c max_s a(s) for the weights of tier I (DW2) and the least a >= 1 on ALL states of DW4 with a(i) >= max over rows sum_e w T_c^{D(e)} a(i'). (g may have a tail ratio q' <= q; then g(x-1) <= q' g(x) <= q g(x) and RP2 holds with the same kernels.) Then for every domain, centre c and pair in G
   |r| <= h [ sum_F f(d_F(c) - beta) + sum_{adjacent F, F'} g(m_{FF'}(c) - beta') ].
Proof. Stop the first trail at S = {d_F <= beta for some F} or {d_F <= beta' and d_{F'} <= beta' for two adjacent faces}. Two opposite faces have d_F + d_{F'} >= 2 beta' + 1, so they are never both <= beta'. Hence a site outside S has all depths >= beta + 1 and at most one of them <= beta'. If d_F = d <= beta', the opposite depth is at least SIDE + 1 - d and at least beta' + 1, the two others are >= beta' + 1; if no depth is <= beta', all are >= beta' + 1 (case d = beta' + 1). eps_2a decreases in each depth, so C^tau >= -EPS for every pair at such a centre.
Let M be the maximum of |r| divided by h times the bracket, and suppose M > 1 at c. If c is in S, |r| <= 18/25 and one of the arguments x_F or m_{FF'} - beta' is <= 0. If c is not in S but some x_F < x_0 or some m_{FF'} - beta' < y_0, |r| <= 9/25 + EPS and that term is >= 9/25 + EPS. Both contradict M > 1.
Otherwise expand as in RP1. All departure sites are outside S, so the weights are valid and all marks x satisfy the bound with M in the domain with x removed. *Marks.* The f-part is as before. For a pair FF' let F* be the one with d_{F*}(c) = m_{FF'}(c). Then m_{FF'}(x) >= d_{F*}(x) = m_{FF'}(c) - l_{F*}(x), and g is nonincreasing, so the marks contribute at most
sum_l k_l g(m - beta' - l) with the kernel of the face F*, as in RP2. *Boundary parts.* First trails that end with some d_F = beta: exactly as in RP1 (all earlier vertices are outside S, so strictly farther from F than y). First trails that end at y in a corner set {d_F, d_{F'} <= beta'}: let F* be the face with the larger depth of c. The start has distance >= m - 1 - beta' from {d_{F*} <= beta'}.
With a >= 1 on all records the induction of RC1 gives the total weight <= D_c T_c^{beta' - m} for ANY family of walks none of which extends another and which end in this half plane (at the end the displacement is at least the distance, and T_c > 1). Then start the second trail from v and stop at {d_{F*} <= d_{F*}(y) + 2} or {d_{F''} <= 2 for some F'' != F*}: as in RC2 its departure sites avoid the neighbourhood of y, and it ends at
distance >= 2 from y. Its weight is <= D_0 (T_0^{beta' + 2 - m} + sum_{F''} T_0^{2 - d_{F''}(c)}) with d_{F''}(c) >= beta + x_0; for the free law the same with D_I, T_I. So the corner FF' contributes at most bd'(m - beta') (the last factor is <= 9/25). The rest is the argument of RP1 with S = the bracket. QED

**RP6 (use of RP5) [P].** (Since this version only for the lateral budgets of the bridges with r >= R_MIN = 44 and for their rows with least transverse depth >= 34; the other rows and pass 2: TB7.) Rows of a bridge of half-width r >= R_MIN, height H with H - 1 >= SIDE (the rectangle of the rows 2..H; its width 2r + 1 >= 2 R_MIN + 1 >= SIDE is checked): face(d) as in RP4 for the f-part. The corner part of a row with transverse depths d, d' is (2/3)(1 + 2h)/A_min * 2 [ g(max(d, r+1) - beta') + g(max(d', r+1) - beta') ]. Summed over the rows, d and d' run through
distinct integers, so the total is at most corner(r) = 4 (2/3)(1 + 2h)/A_min [ (r + 4) g(r + 1 - beta') + sum_{m > r+1} g(m - beta') ]; the row with four neighbours (at most three times as large as one with three) is covered by the extra 3 in r + 4 >= (r + 1) + 2 + 1. It does not grow with H. It is added to the lateral budget: 2 B H q^{1-r} + corner(r) <= J. corner(r) decreases in r.
For H - 1 < SIDE the response bound is not used at all (patch costs only). QED

**DW7 (values) [C].** Bounds of rho (straight exit with 0, 1, 2 free pairs; turn with 0, with 1 not containing the exit, with 1 containing it, with 2): int [1.01425, 0.98744, 0.962, 1.01425, 1.0033, 0.98744, 0.97746], free law [1.0, 0.97054, 0.94276, 1.0, 0.98822, 0.97054, 0.95993] (rounded for display).

**RP7 (values) [C].** beta = 11, beta' = 18, SIDE = 40, q = 29/20, h = 7/5 (perpendicular pairs), box R = 8 (#371675: 11; the box is clipped, so every size gives upper bounds), memory m = 6, T_0 = 1.275, T_I = 1.465, T_c = 1.43, D_0 = 1.4204, D_I = 1.6250, D_c = 4.9636 (memory 10), x_0 = 5, y_0 = 7,
tail ratio of g 71/50, geometric tail of both tables from X1 on. B = 130. The tables, the kernels and corner(r) are printed by run.py (some values) and recomputed at every run; nothing is read from a file.

## TB. Depth tables for the response

Section RP bounds r = C^tau - C^0 by a sum of one-face profiles with one weight class for all departure sites. For bridges of pass 2, and for the shallow rows of all bridges, run.py now uses tables U_k(a, b): the kind k of the pair, the depths of the centre and the true weights at every site enter. Notation of RC, DW, RP.
Kinds: k = EW, NS, EN, ES, WN, WS. For a centre c let a = min(d_N, d_S), b = min(d_E, d_W) be its *least depths*. After reflections the nearer faces are N and E; for a centre whose nearer vertical face is S the bound of the kind with N and S exchanged is meant (MIR_N), likewise MIR_E for W. At a tie both readings hold. Exchange of the axes: SW.
Families: G(s_a, s_b) = all rectangles with d_N + d_S >= s_a and d_E + d_W >= s_b (sides >= s_a - 1, s_b - 1). T0: (35, 35), T1: (35, 50), T2: (50, 50).

**TB1 (bounds at one site) [P given RC1, RC2, DW1-DW8].** Let x be a departure site with depths d_F, m = min d_F, eps(x) = eps_2b(d) as follows.
**(2b) [P given RC1, RC2, DW8].** Let c be a centre with all depths d_F >= 6 and u, v two of its neighbours. For a face F put al(u, F) = T_0 a(s), a(s)/T_0, a(s) if the step s from c to u leads towards F, away from F, parallel to F; a is the function of RC1 for the tier H1 (its largest value on the two parallel records). If the first trail stops at depth 2 and the second one as in RC2, the boundary part of C at c is at most
  eps_k(d) = (9/25) sum_F al(u, F) T_0^{2 - d_F} [ al(v, F) T_0^{4 - d_F} + sum_{F' != F} al(v, F') T_0^{2 - d_{F'}} ]   (k the kind of the pair u, v).
Proof. A start u has the distance n = d_F - 1 - b, d_F + 1 - b, d_F - b from the half plane {depth <= b} if the step leads towards F, away from F, parallel to it. RC1 bounds the weight of the trails that end at their first visit of it by a(s) T_0^{-n} = al(u, F) T_0^{b - d_F}. The first trail stops at a face F with b = 2; the second one then with b = 4 at F or b = 2 at another face F' (start distance >= 1, and c itself lies outside the half plane as RC1 requires, because d >= 6 > b). The last factor is <= 9/25. QED
The sum over (F, F') is symmetric in u and v. eps_2b(d) is the largest of the six eps_k(d); so every correlation at x is >= -eps_2b. It decreases in every depth. eps_2a (which has al replaced by D_0 = T_0 max a and T_0^{-2} by 1 in the mixed terms) is larger; it is kept in RP and RC2. Values: al = 1.42044 (towards), 0.63701 (away), 0.98341 (parallel), rounded up to 10^-6 in run.py.
(a) m >= 3: rho_tau <= R_k(H1) (DW8) and A_tau >= 1 - p^2/2 = 41/50, p = 3/5. (b) m >= 6: rho_tau <= (1 - eps/5)/(1 - eps), A_tau >= 1 - eps. (c) m >= 7: DW2 with eps = eps(x) and the inputs C_o, C_p (H1) + T_0^2 eps(x). The least bound of rho_tau and the largest one of A_tau may be taken per class. run.py rounds eps(x) up to a multiple of 10^-6 in (b), (c) (then every correlation is still >= -eps) and uses them for eps < 3/10. (d) With C_k the plane sum of the kind k with the H1 weights and C^free_k the one with free weights (C_o for EW, NS; C_p for the others): |r| <= 9/25 + C^free_k at every centre, |r| <= C_k + eps(x) if m >= 6.
Proof. (a) x is removed and its arrival bond is used, so three neighbours f, g, o are left, not adjacent to each other, each with at most three factors. Given all other spins they are independent with means a, b, c of norm <= p, and 2(ab + bc + ca) = |a + b + c|^2 - |a|^2 - |b|^2 - |c|^2 >= -3 p^2. (b) By (2b) every correlation at x is >= -eps; DW2 with n = 0 free pairs and C' = -eps.
(c) DW1, DW2; f = x + e and z = x + e + e' with perpendicular unit steps e, e'. So every depth of f and of z is at least d_F - 1 >= 6, and every product T_0^{-d_F - d_{F'}} in (2b) grows by at most T_0^2: eps <= T_0^2 eps(x) there.
(d) u and v are not adjacent and have at most three factors left, so |C^tau| <= 9/25 as in RP1. The trails of the free law have weights >= 0, and all that do not reach v contribute 0, so 0 <= C^0 <= C^free_k (as in DW1, Inputs). If m >= 6 the trails of the pinned law that reach v have a sum between 0 and C_k (H1 weights, departures at depth >= 3), the others at most eps: -eps <= C^tau <= C_k + eps. Hence C^tau - C^0 lies in [-9/25 - C^free_k, 9/25], resp. [-eps - C^free_k, C_k + eps], and C^free_k <= C_k (checked). QED
(e) *Second trail, one defect.* Let L be an edge line of a box (a line parallel to a face, on the way to it) and suppose that a first trail has stopped at a site y on L. The domain is then consistent except possibly at y, which can have up to three present bonds besides the used one. Let x be a departure site of a second trail strictly inside the box, d'_F its distance to the edge line on the side F, m' = min d'_F. Then
(a) holds if m' >= 3, (b) if m' >= 6 and (c) if m' >= 7, all with eps' = eps_2b(d') in place of eps(x).
Proof of (e). (a) DW8 looks at sites at distance <= 2 from x only; y is on L, at distance >= 3. (The bound A_tau >= 41/50 is not used for this trail.) (b) We need C >= -eps' for the pairs at x, which is (2b) in a domain with the defect y. *L plays the role of a face at depth 0:* a trail that starts next to x and gets to L or behind it has to cross the line at distance 2 from L. Let F_1 be the side of L.
Stop the first trail (of the expansion of C) at distance 2 from L or at depth 2 of one of the other three faces, at a site y_1. Its departures are at distance >= 3 from L and at depth >= 3, so no neighbourhood of radius two contains y: the H1 weights hold and RC1 applies to each of the four half planes. Stop the second one at distance (depth) 4 from the line or face where y_1 lies, and at 2 from the three others.
Its departures are at distance >= 3 from L and from y_1. Trails that reach the other neighbour have positive weights. At the two end points, which are not adjacent, the spins have means of norm <= 3/5 given all others. So the boundary part is at most eps_2b(d'') with d'' = d' for F_1 and the true depths for the other faces, exactly as in (2b).
The true depths are larger than d'_F, because the edge lines are at depth >= 2; so the bound with all four d'_F holds whichever line L contains y (if y lies on two lines, take one of them). (c) DW1 at x expands from f, with departures only at f and z, whose distances are >= d'_F - 1 >= 6; there (b) gives the upper bounds c_o, c_p with T_0^2 eps'. The sites l, s, r, z_l, z_r of DW2 are at distance >= 6 from L, so y is none of them, and a fresh one among them has all its bonds as in a consistent domain. QED
*Free law with the defect y.* The free law without pins has only positive weights 1 + n.n' on the present bonds, whatever the graph is; its correlations are >= 0 also if y has three present bonds. The second trail stops two steps before L, so it never departs from y; in the plane sums behind the class weights a first departure from y has rho_0 <= 1 (weight 1/3, as for a fresh site). So the free weights hold for h^0_4 without a condition.
As functions of the least depths, with the opposite face at max(a, s_a - a) resp. max(b, s_b - b), all these bounds are nonincreasing (checked on the whole table of sites); a depth >= 42 is replaced by 42.

*Two remarks on "independent with means of norm <= 3/5".* Let two sites y, z' that are not adjacent have a common neighbour w of status 1, whose two unused bonds lead to y and z'. Then the weight contains 1 + n_y.n_{z'}/5 = int (1 + s m.n_y)(1 + s m.n_{z'}) dm with s = sqrt(3/5), so with the auxiliary spin m among "everything else" they are again independent; a factor 1 + s m.n is the average of 1 + e.n over two unit vectors e, so the mean of a spin with it is an average of means with unit factors and has norm <= 3/5.
If the trail stops at a site y of status 1 with the unused bond to g, n_y is replaced by n_g/5, and the last factor is at most 1/5 < 9/25. The same holds in RC2, in (2a), (2b) and in TB1.

**TB2 (one centre, walks stopped at the edge of a box) [P given TB1, DW3, DW4, RC2].** Fix a rectangle G and functions U_k(x) > 0 on its centres. For a centre c let Q_c be a box around c, its four edge lines at distance >= 4 from c and at depth >= 2, so that all sites strictly inside have depth >= 3. Suppose that for every centre c and kind k either U_k(c) is at least the bound TB1 (d), or for one of the two ends, u = start and v = the other one,
  U_k(c) > beta + Sigma,   beta = (9/25) [ h_2(u) h_4(v) + h^0_2(u) h^0_4(v) ] > 0, where
 - h_2(u) >= total weight of the walks from u with the pinned weights of TB1 up to their first visit of an edge line; h_4(v) >= the total weight of the walks from v stopped at an edge line or within two steps of one, with the pinned weights of TB1 (e), i.e. eps' from the distances to the edge lines, not from the depths; h^0: the same two sums with the free weights;
 - Sigma >= total weight of the walks from u to v inside the box with one mark: pinned weights before the mark z; at z the coefficients al, be of DW3 with the class bounds of TB1 at z, times U_{k'}(z) for the two pairs k' (the pair without the exit gets al, those with it be); free weights after it, this last part not stopped.
Then |r| <= U_k(c) for all consistent domains and pins in G.
Proof. The class is finite; let M = max |r|/U_k(c) and suppose M > 1. By TB1 (d) the maximum is at a centre of the second type. Expand C^tau and C^0 from u and stop at the edge lines. All departures lie strictly inside the box, so TB1 applies; the free weights bound rho_0 at every depth. *Trails that reach v:* telescoping and DW3 as in RP1; the differences at the mark z belong to the centre z in the domain with z removed, a member of the class, so they are at most M U_{k'}(z). Not stopping the free part only adds nonnegative terms. Contribution <= M Sigma.
*Trails that end at y on an edge line L* (if y lies on two lines take one): start the second trail from v, stopped at the line two steps inside of L or at another edge line. Its departures are at least three steps from L, so their neighbourhoods of radius two do not contain y; its weights are those of TB1 (e), because y may be a defect (TB1 (b), (c) with the true depths are proved for consistent domains only). Its end z' is at least two steps from L, so at distance >= 2 from y; given everything else the spins at y and z' are independent with means of norm <= 3/5, the last factor is <= 9/25 (as in RC2). A function that is >= 1 within two steps of every edge line and satisfies the recursion bounds these walks for every L.
The same for the free law. So |r| <= beta + M Sigma < beta + M (U_k(c) - beta), i.e. (M - 1) beta < 0. Contradiction. QED

**TB3 (one cell for a step of depths) [P].** A cell is (a..a_1) x (b..b_1) in a family (s_a, s_b); its values are claimed for ALL centres with least depths in the step, in all rectangles of the family. *A shallower centre does not dominate a deeper one:* when a grows, the opposite face can come nearer. So run.py checks a model with the near faces at a, b and the opposite faces at
  f_a = min over a <= a' <= a_1 of max(s_a - a', a'),  f_b likewise.
For a centre of the step the near and the opposite depth are at least a and f_a, so with the same box every site has depths at least those of the model, and TB1 (nonincreasing) gives weights and coefficients at most those of the model. (The program takes the weights at a site from a table with the depths (d, max(d, s - d)), s the least sum of the two opposite depths. A true site has least depth d' >= d and opposite depth >= max(d', s - d'), and the table is checked to be nonincreasing in d, so its entry at d is an upper bound.) *Marks:* let y be the displacement of the mark towards N. If N is still its nearer face, its least depth is >= a - y and it has the value of the kind k; if S is the nearer one, the least depth is >= f_a + y and the value is that of MIR_N(k).
The second case occurs for some centre of the step only if y < 0 (when 2 a_1 >= s_a) or 2 (a_1 - y) > s_a (otherwise). The model takes the maximum over the cases that can occur, for both directions, and the tables used at the marks are nonincreasing in both depths. So the right side of TB2 at every centre of the step is at most the one of the model. QED

**TB4 (order of the proofs) [P].** The bounds used at the marks are: T0: the minimum of TB1 (d) and the T0 cells, also with the axes exchanged; T1: the minimum of the final T0, TB1 (d) for (35, 50) and the T1 cells; T2: the same with T1, T1 with the axes exchanged and the T2 cells. (G(50,50) is contained in G(35,50) and in G(50,35), these in G(35,35).) (Program: the entries before the raising below are used in the minimum. They are bounds too: for a checked cell the last step of TB2 with M <= 1 gives |r| <= beta + Sigma < the value of the cell itself.) Each table is then made nonincreasing by raising entries (running maximum from deep to shallow), which keeps it a true bound.
For a centre where the minimum comes from an earlier family the claim is already proved; where it comes from a cell of the present family TB2 is checked with the raised table at the marks. In the proof of TB2 the maximum M is taken over the centres of the second kind, at the others |r| <= U holds. QED

**TB5 (deep rows far from the lateral faces) [P].** For b >= 38 use U_k = A_k(a) + B_k(a) q^{38 - d_E} + B_{MIR_E(k)}(a) q^{38 - d_W}, q = 13/10, a = min(d_N, d_S) >= 21 in own cells for a = 21, ..., 40 and a >= 41; for a <= 20 A_k(a) = T2_k(a, 38), made symmetric in E <-> W. Conditions: A = A o MIR_E; A, B nonincreasing in a; for all 3 <= b' < 38 and all a: T2_k(a, b') <= A_k(a) + B_k(a) q^{38 - b'}; and for each cell and each kind k there is ONE end u (start; v the other one) such that, with the box and the weights of the model (lateral faces at 38 on both sides) and with Sigma_u, beta_u for the walks from u to v,
  (1) A_k(a) > beta_u + Sigma_u[A(a')],   (2) B_k(a) > Sigma_u[B(a') q^x],   (3) B_{MIR_E(k)}(a) > Sigma_u[(B o MIR_E)(a') q^{-x}]   (x = displacement of the mark towards E).
Here Sigma_u[V] means that a mark at z for the pair k' gets the value V_{k'} at z (a' = least vertical depth of z).
Then |r| <= U_k for all centres with d_N + d_S >= 50 and b >= 38 (then d_E + d_W >= 76).
Proof. Sigma is, for each choice of the adversary, linear in the values at the marks; so the least supersolution is subadditive and homogeneous: Sigma[A + s B q^x] <= Sigma[A] + s Sigma[B q^x] for s >= 0. A mark with lateral least depth b' < 38 has a value <= T2 <= the right side of the condition, a mark with b' >= 38 has the value U by the class. A mark displaced by x towards E has d_E smaller and d_W larger by x, so q^{38 - d_E} gets the factor q^x and q^{38 - d_W} the factor q^{-x}. So for the end u of the hypothesis the right side of TB2 at c is at most
beta_u + Sigma_u[A] + q^{38 - d_E} Sigma_u[B q^x] + q^{38 - d_W} Sigma_u[(B o MIR_E) q^{-x}] < A_k(a) + q^{38 - d_E} B_k(a) + q^{38 - d_W} B_{MIR_E(k)}(a) = U_k(c). All three terms belong to the walks from the same u; with different ends in (1), (2), (3) the sum would not bound |r|. The proof of TB2 applies to T2 and this bound together. QED
*What is computed.* The box and the weights of the model are symmetric under E <-> W, and A = A o MIR_E. Hence Sigma_u[(B o MIR_E) q^{-x}] for the pair (u, v) equals Sigma_{MIR u}[B q^x] for the mirror pair. For v = N, S run.py reads (3) in this way from the solution for (2); for v = E it solves (3) as a system of its own. For the kind EW the end u = E, v = W is the mirror image of u = W, v = E: its conditions (1), (2), (3) are the conditions (1), (3), (2) of the latter, so one end decides for both.
The kinds WN, WS are the mirror images of EN, ES; for them the end u = W is tested, which is the image of u = E. A and B are compared as they are used (after the raising), at the last depth of the step, where they are least.

**TB6 (the finite check) [C].** CELLS lists 185 cells: 143 for T0, T1, T2 (44, 43, 56), and A, B 21 each. (The values are proposals of a float fixed point with the same recursion, multiplied by 1.008.) h_4 depends only on the box and is computed once per box. For every cell and end the script finds integer supersolutions of DW4 (memory 4, 81 states, 336 rows) in the box, unit 2^-26: float32 iteration with Anderson acceleration proposes, the integer inequality for every row, state and position decides; products are rounded up.
The boxes have half side 14 to 26 for T0, T1, T2 and up to 34 for the deep rows of A, B (HALF; the lateral faces of TB5 at distance 38 leave room for them, and run.py checks that all sites of a box have depths >= 3). The free completions are computed once in a clipped box of half side 34. All comparisons (TB1 monotone, TB3, TB5) are made with integers or fractions; the largest ratio (right side)/(claimed value) is 0.9922.
*Range of the integers:* the products (weight) * (B q^x at a mark) are formed in int64. With these tables and boxes the largest one, summed over three pairs, is below 2^58.1 (evaluated separately from run.py's own tables and weights; measured maximum 2^57.7; run.py has no explicit test for it), so there is no overflow.

**TB7 (use in the bridges) [P as RP4].** A row whose site has least depths (a, b): three neighbours cost at most cost3(U) = (2/3) (U_EW + max(U_EN + U_WN, U_ES + U_WS))/A_min, four neighbours cost4(U) = (2/3) (sum of the six)/lo_4n, plus osc_4pt. In a bridge of height H (rows 2..H) the row y has depths y - 1 and H + 1 - y (sum H), and lateral depths r + 1 on both sides. The tables contain both faces of a direction. Always the minimum with the patch cost is taken.
 - 35 <= H <= 49, 2r + 1 >= 49: T1(a, 25); H >= 50: T2(a, 25) in pass 2, T2(a, 30) for the bridges with r >= 44.
 - *Pass 2* (r = r2 >= 24): rows with a <= 37 as above. Rows with a >= 38 (only for H >= 76): TB5 with the axes exchanged, at depth r + 1: cost3 of A(r + 1) for each of the at most P rows, and cost3 of B(r + 1) q^{38 - d} for the two faces, together at most 2 cost3(B(r + 1))/(1 - 1/q). So C2 = 2 max over all H <= P of (transverse sum + this lateral part); no separate budget 2 B H q^{1-r} is needed. J2 in the output is this lateral part.
 - The bound C(r, P) := 2 max over H <= P of (transverse sum + lateral part) just described holds for every r with 24 <= r and r + 1 <= 41 (the last own depth of A, B) and every bound P of the height; it is used in pass 2 (r = 24, P = 467) and for the thin rectangles of section ST6 (r = 24, heights <= 49).
 - *Large rectangles, torus* (r >= 44; they have r >= 100): rows with a <= 20 T2(a, 30); 21 <= a <= 33: A(a) + 2 B(a) q^{38 - 45}; a >= 34 the profile f of RP for both transverse faces; the lateral budget of RP4, RP6 is kept as before. For H >= H_CUT = 140 the rows are compared as in RC4: both depths of every row are at least those of the row it is compared with.

**U5 (small heights: a chain of narrow bridges) [P given Birkhoff's theorem].** Let C_5(H), C_7(H) bound the log cross ratio of all bridges of width 5 and 7 and height H (uniformly in the facing lines, pins and omitted legs), and let w_1, ..., w_m be widths out of {5, 7}. Then a bridge of height H and width w_1 + ... + w_m + (m - 1) + s, s = 0 or s >= 2, has log cross ratio at most
  C_{w_j}(H) * prod over i != j of tanh(C_{w_i}(H)/4),   for every j.
run.py uses, for H <= 49 and widths 2r + 1 >= 49, (i) for H < 12 eight bridges of width 5 (8 * 5 + 7 = 47 columns): C_5 tanh(C_5/4)^7, and (ii) for 12 <= H <= 49 six bridges of width 7 (6 * 7 + 5 = 47 columns): C_7 tanh(C_7/4)^5; s = 2, 4, ... for the odd widths 49, 51, ...; and the minimum with the sum of the row costs.
*Values.* C_5/2 is the sum of the row costs of a bridge of width 5 with both facing columns fixed (heights H < 12; pass 3 with H >= 12 uses OS1 instead). C_7/2 = endsn + osc_4n + 3 osc(wide, start) + osc(wide, start) + (H - 11) osc(wide, long), H >= 12: the sweep of Q3 upwards from row 4 in a bridge with r = 3: rows 1-3, H-2..H (endsn; section E2 and the patches "row 3", "row 2" need width >= 5), row 4 (seam), rows 5, 6, 7, row H - 3, rows 8..H-4.
The two "wide" patches need r >= 3 only: their averaged spins (+-3,0), (+-3,2) are the outermost columns of a bridge of width 7; each has three other neighbours, (+-3, +-1 further) and the facing spin at (+-4,.), all fixed (Q2). No response bound is used, so no condition on H beyond H >= 12 is needed.
Proof. Cut the bridge into the m bridges separated by m - 1 single lines, and one more separator line with a block of s - 1 >= 1 columns if s >= 2. For fixed transverse pins the kernel between the two outer lines is a product K_1 D_1 K_2 ... D_{m-1} K_m (D_m E), D_i positive diagonal (the bonds inside a separator line), E a positive kernel. With Delta(K) = sup log[K(a,b)K(a',b')/(K(a,b')K(a',b))], Birkhoff's theorem gives
d(K x, K y) <= tanh(Delta(K)/4) d(x, y) in Hilbert's projective metric d. Diagonal kernels are isometries of d, and Delta(K L) is the supremum of d over images of point masses, so Delta(K L) <= tanh(Delta(K)/4) Delta(L); Delta is invariant under transposition, so also Delta(K L) <= Delta(K) tanh(Delta(L)/4), and both are <= the Delta of either factor.
Hence for a fixed j: multiply K_j by the factors on its right (transposed form) and on its left one after the other; every K_i, i != j, gives a factor tanh(Delta(K_i)/4), E gives a factor <= 1. Finally Delta(K_i) <= C_{w_i}, and tanh and C are increasing in C. Note tanh(C/4) = 1 - 2/(e^{C/2} + 1); run.py rounds it up. QED

## P. Patches kept from #329941 (heights H < 12, seam)

Exact tests of 6 (1 - x) Z + V > 0 at a lower and an upper value x with #329941's code and our values: Row3 [161/162, 239/197], Row2 [44/47, 113/91], and the 4-neighbour ring at the seam, now with the four-spin term in the test (Q8 (c)): [0.9575, 1.496] (before: [196/205, 402/271] plus +- p^4/5).
Float generalized eigenvalues proposed them (outside run.py), and only the exact tests decide.

## S. Star constant

star() checks 62500 B^2 - 826665 B >= 0 (exact Bareiss in the four symmetry sectors of the Sz = 0 space, rank 337), with B = 280 H_star in #329941's weighted basis.
Every eigenvalue of B is then 0 or >= 826665/62500, so s >= 23619/500000. int64 range: |B^2| <= 1120^2, weights <= 6^5, sector rows of L1 norm <= 4, checked. The scale uses 2/s.

## R and J. Free parameters of the recursion

**Budgets of the bridges with r >= 44** (large rectangles, torus; pass 2 see TB7, the gaps below e^34 see ST)**.** (RP4, RP6; the form is #300677's section 4, (3).) The cost of a row of a bridge of half-width r is at most min(patch cost, transverse response part) + (lateral response part). The lateral parts of all rows add up to at most J when 2 B H q^(1-r) + corner(r) <= J, H the transverse size,
q = 29/20, B = 130, and the log cross ratio of the bridge is then <= 2 (W0 + J), W0 = 3.6394. The budget is a free parameter: J1 = 7/200 for the part 2 B H q^(1-r) of the large rectangles and the torus, whose bridges have r >= 100:
C1 = 2(W0 + J1 + corner(100)) = 7.3489; C2 = 7.9538 is twice the largest sum of TB7 over all heights H <= P. run.py checks every inequality exactly.

**R_MIN.** The bridges with W0 have half-width r >= R_MIN = 44 (#329941: 52), those of pass 2 r2 >= R2_MIN = 24; the tables of TB7 are used at these lateral depths. r2 >= R2_MIN and t//2 >= R_MIN (section ST) are checked; for the large rectangles and the torus r = 1 + ceil(log(2 B l / J1)/log q), and run.py checks
2 B l_0 / J1 >= q^99 with a lower bound l_0 of e^34 (l >= N), so r >= 100.

**Strides and the free integers.** Lemma TEL2 allows any integer stride 1 <= h <= b, at cost 2 (number of steps) ceil((b+h)/h) e^C' with the new side cap b + h. run.py tries values of y0, m, L0 (section ST), r2, h2 in a float estimate of the final bound and takes the best. All bounds are computed exactly for the chosen values, so the estimate matters only for the size of the result.

**Widths for sections LG, TO.** log(2B/J1) < L4B = 223/25, b + 1 <= ALPHA_B log l with ALPHA_B = 699/100 for l >= N = e^34 (checked). The exponents C1, C2, C3 are rounded up to 1/10^4.

**Result.** r2 = 24, b2 = 49, h2 = 10, Q = 59, lateral part J2 = 0.2925; the sides after section ST are P = Y2 = 467.

## T. Pass 5 by two updates across one bridge (from #350829; the recursion itself is in section W)

**Input.** C5 bounds the log cross ratio of the width-1 bridge kernel at heights 1 and 2, uniformly in pins and omitted legs (section G, C5 = 3.7608).
For the bridge column Y between the facing columns a and a', K(a, a') = int Psi(a, y, a') dy, with Psi the product of all factors that involve Y.
Then K(a1, b1) K(a2, b2) / (K(a1, b2) K(a2, b1)) <= e^C5.

**T1 (secant bound).** Let r >= 0 with E r = 1 and essential range in [s, t], t/s <= e^C. Then E (r - 1)_+ <= theta(C) = (e^(C/2) - 1)/(e^(C/2) + 1).
*Proof.* s <= 1 <= t. On [s, t], (x - 1)_+ <= (x - s)(t - 1)/(t - s) (convexity), so E (r - 1)_+ <= (1 - s)(t - 1)/(t - s). With t = rho s this is
(rho + 1 - rho s - 1/s)/(rho - 1), largest at s = rho^(-1/2), where it equals (sqrt(rho) - 1)/(sqrt(rho) + 1), increasing in rho.

**T2 (two updates across one bridge).** Let G be a pinned rectangle of width w >= 3 and height <= 2. For 1 <= j <= w - 2 put X1 = columns 1..j, Y = column j + 1,
X2 = columns j + 2..w. Then Var f <= INV5 (E Var(f | X1) + E Var(f | X2)) with INV5 = 1/(1 - theta(C5)) = (e^(C5/2) + 1)/2.
*Proof.* No bond joins X1 and X2. After integrating Y, the law of (X1, X2) has density Phi1(X1) Phi2(X2) K(a(X1), a'(X2)) / Z, with Phi_i the factors inside X_i.
For two values X1, X1~ the ratio of the conditional densities of X2 is c K(a, a'(X2)) / K(a~, a'(X2)). The ratio of two of its values is a cross ratio,
at most e^C5, so T1 gives TV <= theta(C5). The same holds for X1 given X2. Lemma 5 then bounds the maximal correlation
by theta(C5), and Lemma 6 gives the claim. (INV5 = 3.778064.)

**T3 (the updates are pinned rectangles).** Given X1, columns j+1..w form a pinned rectangle of width w - j (column j acts as unit pins). So
E Var(f | X1) <= r(w - j) sum over x in columns j+1..w of E Var(f | all but x), and E Var(f | X2) <= r(j + 1) times the sum over columns 1..j+1
(#300677: "each conditional update is an admissible pinned rectangle").

The input rectangles of pass 5 have width <= 6 (cap 5 + 1 of pass 3) and height <= 2 (cap 1 + 1 of pass 4). Pass 5 gives a vector of constants, one per column; section OS2 carries it through the passes 4 and 3, and R5 = the sum of its entries is the last factor.

## W. Pass 5: weighted two updates and per-column bound vectors (from #351141)

**W1 (weighted two updates).** Let G1, G2 be sub-sigma-algebras of a probability space with |E g1 g2| <= lambda ||g1|| ||g2|| for all mean-zero
g_i in L2(G_i), 0 <= lambda < 1. For alpha, beta > 0 and every f in L2:
alpha E Var(f | G1) + beta E Var(f | G2) >= m Var f, with m = ((alpha + beta) - sqrt((alpha + beta)^2 - 4 alpha beta (1 - lambda^2)))/2,
the smaller eigenvalue of Q = [[alpha, lambda sqrt(alpha beta)], [lambda sqrt(alpha beta), beta]].
*Proof.* Let E f = 0, a = ||P1 f||, b = ||P2 f|| (P_i the conditional expectations), x = (sqrt(alpha) a, sqrt(beta) b), g = alpha P1 f + beta P2 f.
Then |x|^2 = <f, g> <= ||f|| ||g||, and ||g||^2 = alpha^2 a^2 + beta^2 b^2 + 2 alpha beta <P1 f, P2 f> <= x^T Q x <= M |x|^2 (P_i f has mean zero;
M = alpha + beta - m the larger eigenvalue). So |x|^2 <= M ||f||^2, and alpha (||f||^2 - a^2) + beta (||f||^2 - b^2) >= m ||f||^2, since
E Var(f | G_i) = ||f||^2 - ||P_i f||^2. m decreases in lambda, so any upper bound of lambda may be used. alpha = beta = 1 gives 1 - lambda (Lemma 6).

**W2 (bound vectors).** V_w = vectors c (one entry per column) with Var f <= sum_x c[col(x)] E Var(f | all but x) for *every* pinned rectangle of width w and
height <= 2. (a) V_w is convex and upward closed. (b) It is closed under reversal (the mirror image of a pinned rectangle is one). (c) R_base (1, 1) is in V_2
(section B'). (d) For a split at column j + 1 (T2: lambda <= tanh(C5/4)), t in (0, 1), A in V_{w-j}, B in V_{j+1}:
c[col] = (t A[col - j] [col >= j + 1] + (1 - t) B[col] [col <= j + 1]) / m(t) is in V_w. This follows from W1 with alpha = t, beta = 1 - t and T3 written with
vectors: the update given X1 is a pinned rectangle whose columns are j+1..w in the same order, so A applies column by column, and the same holds for B.
So every "pure tree" built from (c) by steps (d) and reversals, and every convex combination of pure trees, is in V_w. R5 = the sum of the entries of c_6
is the last factor by section OS2 (checked: >= every entry of c_w, w <= 6).

**W3 (computation, exact).** theta_hi = 1 - 1/INV5 >= tanh(C5/4). For t = T/1000 a lower bound m~(t) <= t (1 - t)(1 - theta_hi^2)/((1 + sD)/2) is used, with sD >= sqrt(D) a rational upper bound (sD^2 >= D checked)
and the value rounded down to 1/10^12. The trees come from section CG (one tree for each width). It is evaluated exactly in Fractions (entries rounded up to 1/10^12). Floats change only the size of the bound, never its validity.
Result: c_6/R_base = (19.7480, 39.4960, 39.5631, 51.2915, 62.9528, 31.4764), sum 244.5278.

## CG. Pass-5 trees

Section W (#351141) is unchanged as a proof [P]: every tree built from the base vectors by split steps, its mirror image, and convex combinations are in V_w. This section concerns only the choice of the trees [C, floats propose]:
for a price vector q >= 0 the cheapest tree of width w is found recursively, because the cost of a split is (t cost_{w-j}(q restricted to columns j+1..w) + (1-t) cost_{j+1}(q restricted to 1..j+1))/m(t).
In this version the prices are (1, ..., 1), because the sum of the entries counts (section OS2), so one tree is enough and no master problem is solved. The tree is evaluated exactly (tree_vec, entries rounded up).

## Z. Lemma Z: blocks separated by chains of bridges

**What it replaces.** #300677 / #329941: rectangles with a side > N are bisected ("Large open rectangles"), and then both sides <= N are cut by telescoping, at a cost proportional to N in each direction (e^{2N_EXP} in the power;
N = e^20 in #350829 and #351141). Here all sides are cut by Lemma Z before pass 2; N = e^34 is only an intermediate size. The chains of bridges of this section are used for the step from the torus down to N (sections LG, TO) and for thin rectangles (ST6); below N the gaps are those of section ST, for which part (1) of the proof is replaced by ST1.

**Input [R].** (Section R and J.) A bridge of 2r+1 lines, r >= R_MIN, of transverse size <= H with 2 B H q^(1-r) + corner(r) <= J has log cross ratio <= 2 (W0 + J), uniformly in the facing lines, the pins and omitted legs (open transverse ends).

**Lemma Z [P given the input].** Let C bound the log cross ratio of the bridges of width b and transverse size H, theta = tanh(C/4), k >= 1, t = k(b+1) - 1, s >= 1, eps >= theta^k, 2 eps < 1, N = s + 2t. If every pinned
rectangle N' x H with N' <= N has Var f <= R sum_x V_x, then every pinned rectangle l x H has Var f <= R (1 + t/(s+t))/(1 - 2 eps) sum_x V_x.
Proof. If l <= N nothing is to be shown. Let l > N. On Z put blocks of s consecutive lines separated by gaps of t lines (period s + t), shifted by one of the s + t offsets, and restrict to 1..l. Let S_1, ..., S_m be the nonempty
(possibly truncated) blocks, in order. Between S_i and S_{i+1} there is a full gap = k bridges and k - 1 single separator lines. Lines before S_1 or after S_m are part of a truncated gap (< = t lines).
Since l > s + 2t, m >= 2.
(1) *Influence.* Gaps are conditionally independent given the blocks, so the density of (S_1..S_m) is prod_i ph_i(S_i) prod_i G_i(S_i, S_{i+1}), G_i the gap kernel (the truncated end gaps go into ph_1, ph_m).
The law of S_i given all other blocks depends only on S_{i-1}, S_{i+1}. Change S_{i+1} from z to z', S_{i-1} fixed. Given (S_{i-1}, z) the sequence z -> separators -> S_i is a Markov chain with k steps, each step kernel being a bridge kernel
times one-sided weights (the weights: internal factors of the line and the integral over the future). Multiplying by one-sided weights and normalizing does not change cross ratios, so by T1 any two rows of each step
kernel are within total variation theta, and total variation contracts by theta at each step: TV <= theta^k <= eps. The same holds for S_{i-1}. (This is #300677's "A chain of k successive bridges ...".)
(2) *Correlation.* Let A be the odd blocks, B the even ones. Given B, the blocks of A are independent, and vice versa. For a bounded g of the A blocks let osc_i(g) be its largest change when only S_i changes, |g| = sum_i osc_i(g), and
(Pg)(B) = E(g | B). If only the block S_j of B changes, only the laws of S_{j-1}, S_{j+1} change, each by <= eps in TV; exchanging the two factors of the product law one after the other, |Pg(B) - Pg(B')| <= eps (osc_{j-1}(g) + osc_{j+1}(g)).
Summing over j, |Pg| <= 2 eps |g|, since each A block has at most two B neighbours. The same for P* (from functions of B to functions of A). So D = P*P satisfies |D^n g| <= (2 eps)^{2n} |g|. For bounded g with mean zero:
D^n g has mean zero, so its sup norm is <= |D^n g|, and <g, D^n g> <= ||g||_1 (2 eps)^{2n} |g|. Since D is self-adjoint and >= 0, Cauchy-Schwarz gives <g, D g>^{2^j} <= <g, D^{2^j} g> for ||g||_2 = 1; taking roots, <g, D g> <= (2 eps)^2. Bounded
functions are dense, so the maximal correlation of sigma(A) and sigma(B) is <= 2 eps.
(3) *Two updates.* Lemma 6: Var f <= (E Var(f | A) + E Var(f | B))/(1 - 2 eps). Given A, the remaining lines fall into independent pieces: each even block with its two adjacent gaps (possibly truncated), or a truncated end gap. Each piece
is a pinned rectangle with at most s + 2t = N lines (the lines of A next to it act as pins). The variance of a function under a product law is at most the sum of the expected variances over one piece at a time. So E Var(f | A) <= R sum over x not in A of V_x,
and the same for B. A site in a block is counted once, a site in a gap twice.
(4) *Average over the s + t offsets.* A line is in a gap for exactly t of them. The left side does not depend on the offset. The factor is 1 + t/(s+t). QED.

**Z2 (choice of k) [P].** Let C bound the log cross ratio of the bridges, theta = tanh(C/4). -log theta = 2 artanh(e^{-C/2}) >= 2 e^{-C/2} (tanh(C/4) = (1 - y)/(1 + y), y = e^{-C/2}). With k = ceil((c/2) E), E >= e^{C/2} exact, theta^k <= e^{-c} <= 1/series_lo(c) =: eps.
All sizes t, s, N are integers and exact. Note 1 + t/(s+t) = 1 + t/(N - t). Use: LG (c = u), TO (c = A_TOR), thin rectangles (c = 2, C = C(24, 49) of TB7).

**Z3 (order of the steps) [P given the input].** R(X, Y) = sup of the constants over all pinned rectangles of width <= X and height <= Y. Sections TO and LG give R_L <= TORUS e^{R_LOSS} R(N_BIG, N_BIG), N_BIG = ceil(e^34) (rounded up).
  Section ST: every rectangle with both sides <= N_BIG is thin (one side <= 49) or thick. Two applications of ST1, first horizontally, then vertically, F = 3.8193 each: R(N_BIG, N_BIG) <= F^2 max(R_thin, R_2), and R_2 is the maximum.
  R_2: both sides <= P = Y2 = 467; pass 2 (vertical, 467 to Q = 59): 2 ceil((Y2 - b2)/h2) ceil((b2+h2)/h2) e^{C2},   C2 = C(r2, P) of TB7   (section TEL)
then pass 3 (horizontal, P to 6, b = 5, h = 1; sections OS1, OS2), pass 4 (vertical, Q to 2, b = h = 1; section DD), both by section TEL, and pass 5 (sections T, W, CG).
The statement is for every even L >= e^44; the claim concerns gamma = liminf gamma_L.

## ST. One long gap instead of a chain of bridges (strips)

**Idea.** In Lemma Z a gap is a chain of k bridges, and k grows like e^{C/2}: every bridge must forget its facing line across the whole height. Here the gap is one long bridge. Two rows and one column are deleted in it (response tables: cheap, because these sites are deep). Then the two ends are linked only by two strips of y0 = 23 rows, one at the top and one at the bottom,
and a strip is one-dimensional: its influence decays exponentially in its length by Birkhoff's theorem. So the gap has t = 233 lines, and only two tilings are needed.

Notation of Z, TB, Q, U5. A *gap* of t lines and height H: K(a, z) is the partition function of the columns 1..t, rows 1..H between the facing columns a (column 0) and z (column t + 1), including the bonds to a and z, with pins or omitted legs in the rows 0 and H + 1. Integers y0 >= 12, L0 >= 38, m >= 2, t = 2 L0 - 2 + (8 m - 1), t + 1 >= S, H >= 2 y0 + 2, H >= S (S = 50, the least depth sum of the family T2). I = {L0, ..., t + 1 - L0}: 8 m - 1 columns. x* = the middle column of the gap (t is odd), x* in I.

**ST1 (Lemma Z with one kernel per gap) [P].** Let C bound log[K(a,z)K(a',z')/(K(a,z')K(a',z))] for all gaps of t lines and height H, uniformly in the facing lines a, a', z, z' and in the transverse pins (the same in the four terms) or omitted legs. Put eps >= tanh(C/4), 2 eps < 1, s >= 1, N = s + 2t. If every pinned rectangle N' x H, N' <= N, has Var f <= R sum_x V_x, then every pinned rectangle l x H has Var f <= R (1 + t/(s+t))/(1 - 2 eps) sum_x V_x.
Proof. Lemma Z word for word; only part (1) changes. The density of the blocks is prod ph_i(S_i) prod K(S_i, S_{i+1}); K depends on S_i only through its last line and on S_{i+1} only through its first line. The law of S_i given all other blocks has the density proportional to ph_i(S_i) K(S_{i-1}, S_i) K(S_i, z). For z -> z' the ratio of the two densities is a constant times K(S_i, z')/K(S_i, z), and the quotient of two of its values is a cross ratio, at most e^C. T1: total variation <= (e^{C/2} - 1)/(e^{C/2} + 1) = tanh(C/4) <= eps. The same for S_{i-1}. (The number eps >= theta^k of Lemma Z is used only as this bound.) Parts (2), (3), (4) use eps only. QED
Only full gaps occur between two blocks, so t is always the same; truncated end gaps are in ph_1, ph_m as before.

**ST2 (deletions) [P given TB, RP6].** Delete from the gap, in this order, the sites of
  (i) row y0 + 1: first (x*, y0 + 1), then to the right and to the left as far as I goes;
  (ii) column x*: rows y0 + 2, ..., H - y0 - 1 downwards, then (x*, H - y0);
  (iii) row H - y0: from x* to the right and to the left as far as I goes.
(H = 2 y0 + 2: the rows y0 + 1 and H - y0 are neighbours and the column part is empty.) Let K' be the partition function after all deletions. K = K' prod_s A_s, A_s = the partition function before divided by the one after the deletion of s = the expectation of the integral of the factors of s, in the law AFTER the deletion (Q1).
*Neighbours.* (x*, y0+1) has four. Every other site has at least one deleted neighbour at its turn: in a row the one towards x*, in the column the one above; so at most three are left (two or three; the last site of the column part has lost the one above, and for H = 2 y0 + 2 the sites of row H - y0 have lost also the one above). So A_s = 1 + (sum of C over the pairs of the surviving neighbours)/3, at most three pairs.
*Which domain.* The tables bound r = C^tau - C^0 for every consistent domain of the rectangle G = [1,t] x [1,H] with pins a, z and the transverse ones. Depths are distances to the FACES OF G (to the pins). A deletion makes no pin and moves no face, so the depths of a site do not depend on what was deleted before; the earlier deletions only change the domain, over which the tables are uniform. A set of removed sites (status 2) in the interior of the rectangle, all others of status 0 with no used bond, is a consistent domain if the two outer layers are intact (#300677, section 2: "The outer two layers have status 0"). Here every deleted site has depth >= min(L0, y0 + 1) >= 3.
C^0 is the free law of the same domain, so it does not depend on a, z. Two values of C for two facing configurations differ by at most 2 U_k, k the kind of the pair.
*Cost.* C^tau >= C^0 - U >= -U. If the sum of the U of the (at most three) pairs is <= 3/100, then A_s >= A_LO := 99/100 and log A_s oscillates by at most (2/3)(sum of three U)/A_LO =: j_s, with a, z free and the transverse pins fixed.
 The first site: A = 1 + (six pairs)/3 + the four-spin term, which lies in [0 - p^4/5, p^4/5] around 0 as in #300677; j = osc_4pt + (2/3)(sum of six U)/lo_4n: with lo_4n <= A (the ring patch; (x*, y0+1) has depth >= 13 and nothing is deleted before it, so the patch at the seam applies).
 All j_s add up to J.  log CR(K) <= log CR(K') + 2 J: in K(a,z)K(a',z')/(K(a,z')K(a',z)) every A_s occurs twice above and twice below, and its log lies in an interval of length j_s.
*The sums.* Rows (i), (iii): vertical least depth a = y0 + 1 (H - y0 >= y0 + 2), lateral depths d_W = x, d_E = t + 1 - x, both >= L0 >= 38. TB5: U = A(y0+1) + B(y0+1) QB^{38 - d_E} + B_MIR(y0+1) QB^{38 - d_W}. The three surviving neighbours are N, S and one of E, W, so the triple of kinds is NS, EN, ES or NS, WN, WS: this is cost3 of the kinds after the exchange of the axes (rot), as for the lateral part of TB7. Over a row: (8m - 1) c(A) + 2 c(B) QB^{38 - L0}/(1 - 1/QB).
 Column (ii), rows with least vertical depth a = y0 + 2, ..., 33: A(a) + 2 B(a) QB^{38 - (t+1)/2}, triple EW + (EN, WN or ES, WS) = cost3. Rows with a >= 34: the profile of RP5/RP6 (as for the bridges with r >= 44): face(d) + face(H + 1 - d) + lateral part; lateral depth r + 1 = (t + 1)/2 on both sides, so all rows together cost at most 2 face_tail(34) + 2 BUD H QB'^{1-r} + corner(r) (QB' = 29/20, BUD = 130 the constant B of RP4). These costs contain the factor 1/A_min, A_min <= A, A_min the patch bound for rows with an intact neighbourhood; here A >= A_LO is used instead, so they are multiplied by A_min/A_LO.
 *The number for H = N_BIG = e^34:* t = 233, r = 116: 2 BUD H QB'^{1-r} = 260 * 5.83e14 * 1.45^{-115} = 0.042; it enters log CR(K) twice. This is the only term that grows with H. It is small as soon as t >= 2 log(H)/log QB' + const, so t need not be larger than about 200 even for H = e^34. run.py evaluates the sum exactly with H = N_BIG.

**ST3 (what is left is linked by the two strips only) [P].** After ST2 the sites left are
 L = columns < L0 (all rows) and the columns L0..x*-1 in the rows y0+2..H-y0-1;  R = its mirror image;  the top strip = columns I, rows 1..y0;  the bottom strip = columns I, rows H-y0+1..H.
Bonds: a site of the middle block (columns L0..x*-1, rows y0+2..H-y0-1) has its neighbours in the block, in column L0 - 1 (part of L), in the rows y0+1, H-y0 at columns of I (deleted) and in column x* (deleted). So L is connected to a, not to R, not to z. A site of the top strip has its neighbours in the strip, in row 0 (pin), in row y0+1 (deleted), in column L0-1 (L), in column t+2-L0 (R). For an empty middle block (H = 2 y0 + 2) the same holds with nothing in between.
Let sg, om be the spins of column L0 - 1 in the rows 1..y0 and H-y0+1..H, sg', om' those of column t + 2 - L0. Integrate the strips:
  K'(a,z) = int dM_a(sg, om) dM'_z(sg', om') T(sg, sg') B(om, om'),
M_a >= 0 collects everything in L with its bonds to a, M'_z everything in R; T(sg, sg') = partition function of the top strip with the facing columns sg, sg', the pins of row 0 and NO bond below row y0; B likewise. By E2.2 log CR(K') <= log CR(T (x) B) <= log CR(T) + log CR(B), uniformly in the pins.
(L0 >= 2, so column L0 - 1 belongs to the gap, resp. L0 - 1 = 0 would be a itself.)

**ST4 (one strip) [P given Q, E2, U5].** The top strip has 8m - 1 columns = m pieces of 7 columns and m - 1 single columns. Exactly as in U5 (Birkhoff), log CR(T) <= D tanh(D/4)^{m-1} if D bounds the log cross ratio of a piece; tanh(D/4) = 1 - 2/(e^{W_e} + 1) with D = 2 W_e.
*A piece:* columns -3..3, rows 1..y0 (row 1 next to the pins or omitted legs in row 0; nothing below row y0), facing columns +-4 fixed. Delete column 0 from the free edge: rows y0, y0 - 1, ..., 4 with row 1 held fixed (MB2), then 3, 2 without a fixed row, then the direct cross ratio for row 1. "Behind" = towards the free edge. Absent sites are handled as follows: a missing outer neighbour of a patch site is a leg vector 0; F(v) of Q4 is affine in each leg vector, so F > 0 for all |v_i| = r_i gives F > 0 for all |v_i| <= r_i, in particular for v_i = 0; and the radii of Q2 come from m(.,.,.), which is increasing, so missing neighbours in the trees only make them smaller. A missing site INSIDE a patch is not covered; only the row y0 has one.
 - *Row y0:* new patch "edge": rows y0, y0-1, y0-2 (relative rows 0..2, nothing behind), columns -2..2 without (0, y0): 14 sites. Radii: (+-3, y0) averaged, its other neighbours (+-4, y0), (+-3, y0 - 1) fixed, below absent: m(1,1,0) = 1/2; the other side legs 1; ahead (+-1, y0-3) averaged, three others fixed: p; (0, y0-3), (+-2, y0-3) fixed: 1. The averaged sites are not adjacent and have one bond into the patch each. y0 - 3 >= 2, so none is in the fixed row 1.
 - *Rows y0 - 1, ..., 6:* patch "wide, long" (relative rows -1..3): row -1 is y - (-1) = y + 1 <= y0, present; row 3 is y - 3 >= 3; ahead averaged (+-1, y-4), y - 4 >= 2. Sides (+-3, y), (+-3, y-2) averaged: three other neighbours. Behind: radius of (+-1, y+2): S_LOW = 2/5 by the tree (+-1,y+2), (+-1,y+3), (+-2,y+3), (+-1,y+4) if these sites exist; if some are beyond the edge, the radius is m with zeros, <= 2/5: y + 2 > y0: 0; y + 3 > y0: m(1,0,0) = 1/3; y + 4 > y0: m(1, m(p,0,0), 0) < 2/5. (0,y+1), (0,y+2), ... are deleted or absent.
 - *Row 5:* "wide, start" (relative rows -1..2 = rows 6, 5, 4, 3; ahead (+-1, 2) averaged, p; behind p >= the true radius; sides (+-3, 5) averaged).
 - *Row 4:* "row 3" patch (rows 5, 4, 3, 2, ahead the fixed row 1: radii 1; sides 1; behind 2/5 as above, y0 >= 8).
 - *Rows 3, 2* (row 1 not fixed any more): "row 3" with the rows 4, 3, 2, 1 and "row 2" (rows 4, 3, 2, 1), ahead pins or omitted legs: radii <= 1.
 - *Row 1:* E2.1 to E2.3 at ONE end: K_rem(a,a') = Z(a) Z'(a') int int rho_a(dl) rho'_a'(dr) g(l_1, r_1), |mean l_1|, |mean r_1| <= mu given everything outside the trees; log CR <= 2 log s <= lcr_open. The tree of E2.1 uses the rows 1..4 only, y0 >= 12.
 W_e = osc_edge + (y0 - 6) osc(wide, long) + osc(wide, start) + 2 osc(row 3) + osc(row 2) + lcr_open/2.
The bottom strip is the mirror image.

**ST5 (result) [P].** For S <= H <= H_MAX (S = 50 >= 2 y0 + 2 = 48): log CR(K) <= C_ST := 2 J + 4 W_e tanh(W_e/2)^{m-1}, J evaluated with H_MAX. So ST1 applies with eps >= tanh(C_ST/4).

**ST6 (which rectangles, two classes) [P].** S_THIN = S - 1 = 49. A pinned rectangle is *thin* if one side is <= S_THIN. (The model and all constants are symmetric under the exchange of the axes; for a thin rectangle call the short side the height.)
 *Thin, w x H, H <= S_THIN, w <= N_BIG:* Lemma Z in the direction of w with k bridges of width 2 r2 + 1 (r2 = 24, transverse size H <= S_THIN: C from TB7/U5), factor F_A, width N_A. Then pass 3 directly (H <= S_THIN <= Q = 59), pass 4, pass 5. Result R_thin = F_A 2 (N_A - 5) X, where X = (all factors of pass 3 except the number of steps) (pass 4)(pass 5).
 *Thick, both sides in (S_THIN, N_BIG]:* ST1 for the width (transverse size H > S_THIN): R <= F sup of the constants of the rectangles w' x H, w' <= N. Those with w' <= S_THIN are thin (rotate): R_thin, since H <= N_BIG. The others have w' in (S_THIN, N]: ST1 for the height (transverse size w' > S_THIN): R <= F sup over w' x H', H' <= N; H' <= S_THIN: thin; else pass 2 (transverse size w' <= N, height H' <= N, down to <= Q), then pass 3 (steps N - 5): R_2 = [2 steps2 overlap2 e^{C2}] 2 (N - 5) X. (If H' <= b2 pass 2 is empty, factor >= 1.)
 So sup <= F^2 max(R_thin, R_2), F >= 1. run.py checks F_A (N_A - 5) <= [2 steps2 overlap2 e^{C2}] (N - 5), so the maximum is R_2.
 The rectangles that come from a torus or a large rectangle (TO, LG) have both sides <= N_BIG, any shape: covered, since every rectangle is thin or thick.

**ST7 (values) [C].** (y0, m, L0) = (23, 19, 42) (a float estimate of the final bound chooses them; the bound is then computed exactly): I has 151 columns, t = 233, C_ST = 0.9738, F = (1 + t/(1+t))/(1 - 2 eps) = 3.8193, N = 467, TILE = F^2 = 14.5871. Thin class: k = 43 bridges of width 49, side 4299, factor 2.742; run.py checks that F_A (N_A - 5) is below 2 * steps2 * 6 * (N - 5) e^{C2}, so the maximum in ST6 is R_2.

## LG. Large rectangles by Lemma Z (replaces #300677's recursion "Large open rectangles")

Input: the bridges of width 2r+1 with 2 B H q^(1-r) <= J1, r >= 100, have log cross ratio <= C1 = 2(W0 + J1 + corner(100)) at transverse size <= H, open or periodic (E2.4 and #300677 for the periodic direction). For H >= e^N_EXP the choice r = 1 + ceil(log(2BH/J1)/log q) gives b + 1 = 2r + 2 <= ALPHA_B log H (checked) and r >= 100 (checked).
R(M,M) = largest constant of the pinned rectangles with both sides <= M; N* = N_BIG = ceil(E_UP^N_EXP), E_UP > e.

**LG1 [P given the input].** For every M > N*: R(M,M) <= e^{R_LOSS} R(N*,N*), R_LOSS = 18 TAU(2 N_EXP + 1)/e^N_EXP (rounded up), TAU(u) = (u/2 + 1) E ALPHA_B u, E >= e^{C1/2}.
Proof. One step: u = log M, M' = max(N*, ceil(sqrt M)) (< M). Apply Lemma Z with H = M, k = ceil((u/2)E), so eps := e^{-u} = 1/M >= theta^k (Z2), t = k(b+1) - 1 <= TAU(u), N = M', first horizontally and then vertically (transverse size now M' <= M: the same r, k, t may be used).
It needs s = M' - 2t >= 1, which follows from 4 TAU(u) <= M' below. Each application costs (1 + t/(M'-t))/(1 - 2/M), so one step has log cost <= 2[t/(M'-t) + (2/M)/(1-2/M)] <= 2[2 TAU/M' + 4/M] <= 6 TAU(u)/M' (t <= M'/2, M >= 4, TAU >= 4, M >= M').
Let M_1 be the last size > N* that occurs, M_2 the one before it, and so on. M_1: M' = N* >= e^{N_EXP}, sqrt(M_1) <= N*, so u_1 <= 2 log N* <= 2 N_EXP + 1 =: U (checked): cost <= 6 TAU(U)/e^{N_EXP}.
For j >= 2: M' = ceil(sqrt(M_j)) = M_{j-1} > N*, so u_2 >= 2 log(N* ) >= 2 N_EXP (sqrt(M_2) > N* as M' = ceil(sqrt(M_2)) > N* and N* is an integer) and sqrt(M_{j+1}) > M_j - 1 gives u_{j+1} >= 2 log(M_j - 1) >= 2u_j - 1. The cost is <= 6 TAU(u_j) e^{-u_j/2}, and TAU(u)e^{-u/2} decreases for u >= 8
(TAU'/TAU <= 2/u + ... : TAU is (u^2/2 + u) times a constant, (log)' = (u+1)/(u^2/2+u) <= 2/u <= 1/4 < 1/2). So the costs for j >= 2 are at most those at l_2 = 2 N_EXP, l_{j+1} = 2 l_j - 1, a sequence whose consecutive ratios are <= 4 e^{-(l_j - 1)/2} < 1/2.
Their sum is <= 2 * 6 TAU(2 N_EXP) e^{-N_EXP}. Total <= 18 TAU(U)/e^{N_EXP}. The condition 4 TAU(u) <= M' holds at every step by the same monotonicity (checked at U). QED

## TO. Opening the torus by part (1) of Lemma Z

**TO1 [P given the input of LG].** Let L >= e^{L0_EXP} and consider one periodic direction of length L (the transverse direction is periodic of length L or open of size <= L). Put two gaps of t = k(b+1) - 1 lines (k bridges, k-1 separators) around the cycle, with two nonempty arcs S1, S2 between them; b as in LG for H = L.
Given S1 the density of S2 is ph(S2) G_1(S1,S2) G_2(S2,S1), G_i the gap kernels. Change S1 to S1': first only in G_1, then only in G_2. In each change the other kernel is a fixed one-sided weight, so by part (1) of the proof of Lemma Z the law of S2 moves by at most theta^k <= eps in total variation. Together <= 2 eps, and the same with S1, S2 exchanged.
Lemma 5: the maximal correlation of S1, S2 is <= 2 eps. Lemma 6: Var f <= (E Var(f | S1) + E Var(f | S2))/(1 - 2 eps). Given S1, the rest (gap, S2, gap) is a pinned rectangle, open in this direction, with side <= L. Each site of a gap is counted twice, each site of an arc once. Average over the L rotations of the
construction (the left side Var f does not depend on them; the torus and the cylinder are invariant in the cut direction or, for a cylinder with pins, all bounds are uniform in the pins): a line is in a gap for 2t of the L rotations. So the cost is (1 + 2t/L)/(1 - 2 eps).
Do this for both directions: TORUS = ((1 + F_T)/(1 - 2 EPS_T))^2, F_T = 2 K_TOR ALPHA_B L0_EXP/e^{L0_EXP} >= 2t/L ((log L)/L decreases), K_TOR = ceil((A_TOR/2) E), EPS_T >= e^{-A_TOR} >= theta^{K_TOR}. QED
This is #300677's construction; new is that the bounds follow from Lemma Z, 5, 6, so nothing of its section "Opening both periodic directions" and "Large open rectangles" is borrowed any more. What remains borrowed there is only the input (the cross ratio of the wide bridges, i.e. W0 and B).

## N. Passes 1 and 2

**N1 (pass 1 is dropped, #353386) [P given Z].** Section ST gives after its two applications R(X2, Y2), X2 = Y2 = 467, with the constant total factor TILE. Earlier versions then used a pass with wide bridges to make the horizontal side small before pass 3. This step is only an inequality R(X2, .) <= factor * R(P, .); leaving it out is allowed: we put P := X2.
The price is the factor 2 (P - 5) of pass 3, linear in P, and wider bridges in pass 2, because their half-width r2 grows with log P.
**N2 (pass 2).** It cuts the vertical side Y2 down to Q = b2 + h2 = 59 with bridges of width b2 = 49 and stride 10, C2 = 7.9538 (TB7), by section TEL.
**N3 (pass 3).** C3 = 2 endsn + 2 osc_4n + 4 c_start + (Q - 11) c_long = 2.0452 + 0.8926 + 1.0328 + 9.4320 = 13.4026 (rows 1-3 and H-2..H; 4; 5, 6, 7 and H-3; 8..H-4) for Q = 59 rows, section OS1 (#378538: 16.5326 for 70 rows by the cross ratio). The rows of pass 3 use only patches, no trail or response bound.
**N4 (C1).** The torus and the large rectangles use bridges of width ~ log N; C1 = 7.3489 bounds their log cross ratio (section LG) and does not enter the power.

## TEL. The telescoping step (passes 2, 3, 4)

**TEL1 (density) [P].** Pinned rectangle of width w, law mu; X1 = columns 1..i, Y = columns i+1..i+b, X2 = the rest, both X1, X2 nonempty; e^{C'} bounds the cross ratio of the width-b bridge kernel K. mu = Phi1(X1) K(a,a') Phi2(X2)/Z after integrating Y. The law nu_i with exterior law mu_1 x mu_2 (product of the marginals of mu) and the
conditional law of Y from mu has the density dnu_i/dmu = [int rho'(b')K(a,b')][int rho(b)K(b,a')]/(K(a,a') int int rho rho' K(b,b')) <= e^{C'} (rho, rho' the one-sided weights of the facing columns; average K(a,b')K(b,a') <= e^{C'}K(a,a')K(b,b')). For pass 4 use the better bounds of sections DD and D, for pass 3 that of section OS1 (Lam = a bound of the density itself).

**TEL2 (lemma) [P].** Let 1 <= h <= b < w, M = ceil((w-b)/h), Lam >= 1 a bound of all densities dnu_i/dmu, and let every pinned rectangle of width <= b + h (same height) have Var f <= R sum_x V_x, V_x = E Var(f | all but x). Then Var_mu f <= 2 M ceil((b+h)/h) Lam R sum_x V_x.
Proof. Let X, Y be independent with law mu. Cuts i_k = kh (0 <= k < M), i_M = w - b; the i_k with k < M are exactly the multiples of h below w - b. Z_0 = X, Z_M = Y. For 0 < k < M take the columns <= i_k from Y, those > i_k + b from X, and fill the b columns between from the conditional law of mu given them. Z_k has law nu_{i_k}; Z_0, Z_M have law mu.
Z_{k-1} and Z_k agree on the columns <= i_{k-1} (both Y) and > i_k + b (both X); this holds for k = 1 (no column <= 0) and k = M (no column > w). Let S_k = columns i_{k-1}+1..i_k+b, at most b + h of them, and m_k = E_mu(f | outside S_k), a function of the common part. So
E|f(Z_{k-1}) - f(Z_k)|^2 <= 2E|(f-m_k)(Z_{k-1})|^2 + 2E|(f-m_k)(Z_k)|^2 <= 4 Lam E_mu Var(f | outside S_k) <= 4 Lam R sum_{x in S_k} V_x, because given the outside S_k is a pinned rectangle of width <= b + h.
By Cauchy-Schwarz over the M steps, 2 Var f = E|f(X)-f(Y)|^2 <= 4 M Lam R sum_x N_x V_x, N_x = number of k with x in S_k. Column c is in S_k iff (k-1)h + 1 <= c <= i_k + b, and i_k <= kh, so k-1 lies in [(c-b-h)/h, (c-1)/h], an interval of length (b+h-1)/h: at most floor((b+h-1)/h) + 1 = ceil((b+h)/h) integers. QED
For w <= b there is nothing to do (and R(w) <= the bound, since the factor is >= 1). The bound is increasing in w, so the side cap is the worst case.
Use: pass 2 (w = Y2, b = b2, h = h2 = 10), pass 3 (w = X2, b = 5, h = 1, with the column sums of OS2), pass 4 (w = Q, b = h = 1, with the sum of the densities, DD5). So this argument of #300677 is now proved here ([R] -> [P]).

## OS. Pass 3 with one-sided densities, pass 5 with column sums

**OS1 (density of an intermediate state row by row) [P given Q, TEL1].** Pass 3 cuts the width w >= 7 (for w <= 6 there is nothing to cut) with bridges of 5 columns, stride 1. Take an intermediate state, 1 <= i <= w - 6: X1 = columns 1..i, Y = columns i+1..i+5, X2 = columns i+6..w.

*The four partition functions.* Fix the pins of the rectangle. Let Phi1(X1) be the product of all factors inside X1 (bonds, pins), Phi2(X2) likewise, b = the spins of column i, b' = those of column i + 6, K(b, b') = the integral over Y of all factors that contain a spin of Y (bonds inside Y, to b, to b', and the transverse pins of Y).
Let rho(b) = the integral of Phi1 over the columns 1..i-1, rho'(b') = the integral of Phi2 over the columns i+7..w. (For i = 1, resp. w = i + 6, nothing is integrated.) Then by TEL1, with a, a' the values of the columns i, i + 6 of the state,
  D(a, a') = P1(a) P2(a') / (K(a, a') P0),   P1(a) = int rho'(b') K(a, b') db',   P2(a') = int rho(b) K(b, a') db,   P0 = int int rho(b) rho'(b') K(b, b') db db'.
(The marginal of X1 under mu is Phi1 P1(a)/P0, that of X2 is Phi2 P2(a')/P0, mu(X1, X2) = Phi1 K(a, a') Phi2/P0.) So K, P1, P2, P0 are the partition functions of the rectangles Y, Y u X2, X1 u Y, X1 u Y u X2: with the facing columns a and a' as pins (K), a on the left and the pins of the rectangle on the right (P1), the pins on the left and a' on the right (P2),
the pins on both sides (P0). They come from one and the same rectangle, so the transverse pins (or omitted legs) of the five columns of Y are the same in all four. A constant factor in rho or rho' cancels.

*Deletion.* Delete the middle column i + 3 of Y in the order of Q3 from all four at the same time. Each function is multiplied by the ratio A of Q1 in its own law (the law after the deletion), so
  D = D_rem * product over the rows of A_{P1} A_{P2} / (A_K A_{P0}).
Every A is the A of one of the patches of section Q; what differs is only which sites at distance 3 from the middle column may be averaged:
 - K: columns i and i + 6 are fixed: side legs 1 on both sides (patches of width 5).
 - P1: column i is fixed; column i + 6 is integrated. A spin (+3, k) of it has one bond into the patch, two vertical neighbours in column i + 6 (or pins) and one neighbour in column i + 7, which is a pin of the rectangle if X2 has only this one column. So it has at most three other neighbours in every case, and for the rows k = 0, 2 it may be averaged with the radius p = 3/5, all others fixed (Q2; the sites (3,0), (3,2) are not adjacent to each other nor to another averaged site). P2: the mirror image.
 - P0: both sides like this: the "wide" patches. (Q2 asks for r >= 3 only because the columns +-3 must be integrated and their spins must have at most three other neighbours. Here that holds for the reason just given.)
 Row 1 is held fixed during the sweep over the rows 4..H-3 (MB2). This applies to each of the four functions separately, because each A is an average, over the spins held fixed, of values in the interval of the patch.
Cost of a row in log D, H >= 12:
 rows 8..H-4:      c_long = 2 log 1.1587 - log 1.0467 - log 1.0539 <= 0.1965       (new patch "one side, long" for the upper end; "long", "wide, long" for the lower ends);
 rows 5, 6, 7, H-3: c_start = 2 log 1.1779 - log 1.0320 - log 1.0385 <= 0.2582     (no one-sided patch: the upper end of "start" holds for all);
 rows 4 (seam), 3, 2, H-2, H-1: twice the osc of the ring and of the patches "row 3", "row 2": all four values lie in the same interval.
*What is left.* Nothing outside Y was touched, so P1 after the deletions is int rho'(b') K_rem(a, b') db' with the same rho', and so on. If e^c bounds the cross ratio of K_rem, the average of K_rem(a, b') K_rem(b, a') <= e^c K_rem(a, a') K_rem(b, b') over rho(b) rho'(b') gives D_rem <= e^c. By section E2 (width 5: the trees reach the columns +-2 only; the transverse direction is open) c = 2 lcr_last is allowed.
So for 12 <= H <= Q: log D <= 2 endsn + 2 osc_4n + 4 c_start + (H - 11) c_long, increasing in H; for H = Q = 59: 2.0452 + 0.8926 + 1.0328 + 9.4320 = 13.4026. TEL2 needs nothing but this bound of the densities.
*Heights 1 <= H <= 11:* the density is at most the cross ratio of K (TEL1), for which the old bounds are kept: 2 W_short for H <= 6 (DW6), 2(osc_4n + 4 * 0.51 + 2 osc_r1 + osc(start)) for H = 7, 8, 2(ends6 + osc_4n + (H - 7) osc(start)) for H = 9, 10, 11. They are at most 8.44 < 13.4026. C3 is the maximum over all these forms. QED

**OS2 (column sums) [P].** In TEL2 with stride h = 1 one has M = w - b and i_k = k for all k <= M, so the sets S_k = columns k..k+b (k = 1..M) all have exactly b + 1 columns, also the first and the last one, and all M terms of the telescoping sum are bounded in the same way: E|f(Z_{k-1}) - f(Z_k)|^2 <= 4 Lam E_mu Var(f | outside S_k). (Nothing else occurs in TEL2: Z_0 = X and Z_M = Y have the law mu, i.e. density 1 <= Lam.)
Suppose that every pinned rectangle of width b + 1 and of the given heights has Var g <= sum_{j=1}^{b+1} v_j sum_{x in column j} V_x(g), with one vector v for all pins, omitted legs and heights. Column c is the column number c - k + 1 of S_k. So
  sum_k E Var(f | outside S_k) <= sum_x V_x sum_{k: c(x) in S_k} v_{c(x)-k+1} <= (v_1 + ... + v_{b+1}) sum_x V_x,
because the numbers c - k + 1 are different for different k. The factor ceil((b+h)/h) R of TEL2 (here 6 max_j v_j) is replaced by sum_j v_j. For w <= b the input itself is used, w = b + 1 is one rectangle: factor max v <= sum v.
*Use.* Pass 5 gives for every pinned rectangle of width 6 and height 1 or 2 a vector v (section W: one entry per column; W2 is a statement for all pinned rectangles of height <= 2, and the only constants in it, R_base and C5, are uniform in the pins, omitted legs and heights). Pass 4 cuts the height H <= Q of a rectangle of width 6 with b = h = 1: S_k = two rows, a 6 x 2 rectangle with the same v for each k.
So its result is the vector 2 SUM4 * 2 v (DD5), again one entry per column and uniform in pins and H. Pass 3 then has the factor sum_j v_j. Rectangles of width w <= 5 at the input of pass 3 have the vectors of smaller width; their largest entry is at most sum_j v_j (checked). QED
*The trees.* To make sum_j v_j small one takes the cheapest tree for the prices (1, ..., 1) (section CG with fixed prices; one tree, no mixture). The restriction of these prices to a part of the columns is again (1, ..., 1), so the least sum obeys a recursion in w alone: 1, 2, 15.1123, 54.8587, 114.1901, 244.5278 in units of R_base for w = 1, ..., 6. The exact value is R5 = 244.5278 R_base = 5064.919.

**OS3 (pass 2 with half-width 24: what changed in the hypotheses) [P].** Earlier versions used r2 >= 30 and tables with the depth sums S = 62. Now R2_MIN = 24 and S = 50. The places where this enters:
 - *Lateral depth.* A bridge of width 2r + 1 has its middle column at depth r + 1 on both sides, sum 2r + 2 >= 50. So T1 (vertical sum >= 35, horizontal sum >= 50) is used at the lateral depth 25 for 35 <= H <= 49, T2 (50, 50) at 25 in pass 2 and at 30 for the bridges with r >= 44, H >= 50 (they have lateral depth >= 45 >= 30, sums >= 90; the tables do not increase).
 - *Rows with both transverse depths >= 38.* TB5 with the axes exchanged at the depth a = r2 + 1 = 25 (an own cell). TB5 is stated for the family (50, .) and lateral depths >= 38; its A and B are new cells computed with S = 50.
 - *The bound C(r, P)* of TB7 holds for 24 <= r and r + 1 <= 41.
 - *U5.* The chain must fit into 49 columns: six pieces of width 7 and five separators (47 columns) or eight pieces of width 5 and seven separators (47 columns), remainder s = 2, 4, ... for 49, 51, ... It is used for H <= 49, since from H = 50 on the table T2 holds.
 - *Not affected:* W0 is for r >= 44; the profile f, g (RP6) keeps SIDE = 40 and is used only for r >= 44; pass 3 (width 5) uses no table; ST uses T2, A, B at H >= 50.

## K. Exact step counts

Lemma TEL2: telescoping over a side of length w with bridge width b and stride h has ceil((w - b)/h) steps and costs 2 * steps * ceil((b + h)/h) * e^C'. The count increases in w, so the side cap is the worst case.
Pass 2: w <= Y2 = 467, b = 49, h = 10, 42 steps, ceil((b + h)/h) = 6. Pass 3: w <= 467, b = 5, h = 1, 462 steps, with sum_j v_j in place of ceil((b + h)/h) R (section OS2). Pass 4: w <= 59, b = h = 1, 58 steps, factor 2; the 58 steps times the largest density are replaced by SUM4 (DD5).

## V. The same numbers in less time (from #371675)

This section describes what #371675 changed against #355622, only about time. Five computations are organized differently; each gives the same integers as before (V1 to V5), so all tests are the same tests.

**V1 (trails that cannot arrive) [P].** The explicit trails outside a block (upper end, sections 2 and 3a) contribute only at their first arrival at one of the 12 outer sites. A trail that stands at a site p, already counted there, with `left` steps to go can contribute again only at an outer site other than p, because p is visited.
Each step changes one coordinate by 1, so this needs at least far(p) = min |p - o|_1 steps, o over the outer sites other than p. The arrival at a site is counted first, when the site is entered; only then the test is made: if far(p) > left the trail is not continued. A trail with far(p) = left goes on, so one that reaches an outer site exactly with its last step (left = 0 there) is counted. The sums and the lists of paths are the same. (The run that only counts the frequent block states does not use this.)

**V2 (parity classes) [P].** A site tensor has the entries int prod_l (1 or n^{a_l}) dn (or the same under lambda_1 = (3/5) dn + (2/5) delta_0), a_l in {x, y, z}; by n^a -> -n^a it vanishes unless each axis occurs an even number of times among its legs, counted with the factor n^x of a mark at the site. A factor of a removed edge keeps only the entries with 1.
Let g(i) in {0,1}^3 be the parities of the numbers of x, y, z in a multi-index i. Contract the sites of one half of a block: every inner bond index occurs at two sites, so it cancels in the sum of the parities, and an entry with leg index i and cut index b vanishes unless g(i) + g(b) = (parity of the number of marks in this half) e_x. The whole block is the matrix
product of its two halves over the 2 or 3 bonds of the cut. So it is the direct sum of 8 matrix products, one for each class g(i), and only the entries (i, j) with g(i) = g(j) (total number of marks even) can be nonzero; every pairing of the legs with equal axes on the two legs of a pair has this property. `Cut` computes exactly these entries.
run.py checks for both halves of every tensor that all entries outside the classes are 0, and that max|M_1| max|M_2| 4^(bonds) 3^6 < 2^53, so the float64 products and the later sums over at most 3^6 axes are exact. For the 3 x 3 block this replaces a tensor of 4^12 entries by one of about 4^12 / 8 and products of size about 2048 x 8 x 128.

**V3 (channels of column 0) [P].** In the block matrices of section Q5 the part of column 0 is a sum of products Y M over a few pairs of spin components. A column of M that is zero for all these pairs gives a zero column of the sum; these columns are left out before the product and not only after it.

**V4 (residual of Q6 by block columns) [P].** L is lower triangular, so (L L^T)_{ij} = sum_{k <= min(i,j)} L_ik L_jk. The residual R = G - delta I - L L^T is symmetric; its part i >= j is computed for blocks of columns j_0 <= j < j_1 as G[j_0:, j_0:j_1] - L[j_0:, :j_1] L[j_0:j_1, :j_1]^T (minus delta on the diagonal), and each entry below the diagonal block
is added to both row sums. All row sums of L_ij^2 are below 2^52 (checked after every block, so the int64 sums cannot wrap around), so by Cauchy-Schwarz every partial sum is an integer below 2^53. If an entry of R is >= 2^42 > delta the test fails for this delta; otherwise the sums of |R_ij| stay below 2^61.

**V5.** The five-site integer vectors of the dressings (upper end, 2b) do not depend on the prime; they are formed once. The sign table of the coherent-state conventions is Re prod_l z_l with z_l = 1, q_l, i q_l, q_l for the four values of a leg of parity q_l, the same table as before.

## A. Arithmetic, error analysis, checks

**Arithmetic.** All decisions use Python integers and Fractions or int64 / float64-exact matrix products with range checks. Matrix products in float64 are products of integers whose partial sums stay below 2^53. The new code (states, barriers, kernels, response profiles, row costs) and that of #353386 follow the same rule;
the rounding of the scaled matrices of section Q is bounded exactly per row and enters the test (Q6). Floats only propose: patch values, spin bases' conditioning, scalings, Cholesky factors, L4B's start, the multipliers k and s0 per box, the bisected
constants themselves, the trees and their weights, the decimal exponent. Each proposal is then accepted or rejected by an exact test. Square roots and exponentials enter through rational bounds of the correct side.
inv_gap_hi = scale * e^power with #329941's Taylor upper bound for e^x. The lower end is the largest three-digit decimal mant * 10^-k with mant * inv_gap_hi <= 1, found by an exact Fraction floor. No sampling, no hard-coded results.
The walk sums of sections RC, DW and RP are int64 arrays on the grid 1/Z_GRID with every product rounded to the safe side and every range checked; the last step of each solver is the exact verification that the array is a supersolution for every state and every choice of the adversary. The profile tables are fractions; each value is accepted
only by the exact inequality (iii) of RP1. The choice of the tables, of x_0, y_0 and of the free integers is a proposal.

**Independent checks of what is new (other code; not part of the proof and not in this folder).**
(v) *Bond test with a short last factor.* For 1, 2 and 3 vectors the polynomials tested by run.py, put together again at 75 random rational points, are exactly e1, e2, e3 of the matrix X computed from explicit rational vectors (moments by pairings, own code). Largest theta found by climbing and by a dense scan (float): 0.5893, 0.6267, 0.6699, claimed 0.675. With 0.66 (3 vectors), 0.62 (2), 0.55 (1) the test of run.py fails, as it must.
(w) *B'2.* 400 random finite measures nu on rational points: TV(P_u, P_v) = lam TV(P_p, P_q) to 1e-9 and lam <= tanh(D/4) in all cases; the control tanh(D/8) is violated.
(x) *B'3, B'4.* Hill climbing over all pins, with 0, 1, 2 omitted pins (float, can only refute): total variation at most 0.2544 for the path (bound 0.2864) and 0.4439 for the diagonal (bound 0.5563). The largest true constant of a 2 x 2 block found is 3.33 (R_base = 20.71).
(y) *Only on paper:* B'2 to B'4 (which pins occur, the two steps of B'4). The tests (w), (x) can only refute.

**Independent checks made for #380582 (quoted with their numbers).**
(o) *The twelve tests A, B, C of section DD.* For every total spin the matrix of run.py was compared with an own construction of the quadratic form (Cartesian sphere moments, exact values from 12 primes) at a random highest-weight vector: equal within the exact rounding bound, largest relative difference 1.5e-10; positive definite again with another factorization. Bases, couplings and rounded matrices: from run.py.
(p) *Four neighbours.* Own operators on the leg qubits (moments by pairings, floating point), extreme eigenvalues with the four-spin term: path 1.8435 (claimed 1.844), row missing 1.8559 (1.856), ring 0.9581 and 1.4954 (0.9575, 1.496), one outer leg of radius 1: 0.9310 (0.9305). Without the four-spin term the last value is 0.9290, below the claim: the term is needed.
(q) *End factor.* Own branch and bound in the angles to q (interval bounds from D6 (ii), floating point): both claims proved there (92815 and 36297 boxes); largest values found 3.4071 (claimed 3.41) and 3.5521 (3.56).
(r) *DD1 and the use of the patches.* Own tensor contraction (exact fractions, rational unit vectors): 15 configurations with H = 3, 4: the product formula and the lower bound of K hold exactly. Controls: without K the formula is wrong in all cases; with 0.8 instead of 2/3 the bound of K is violated.
 Hill climbing in floating point over all pins and both facing rows, H = 5 and 6, inside states and i = 1 (local search, no proof): every A_P1, A_P2, A_P0 of the inner sites in the order of DD1 stays within its bound; the closest are 0.07 % (upper bounds) and 1.6 % (lower bounds); log D stays 1.41 below log LAM4.
(s) *DD5 on small models* (two-valued spins, complete enumeration, 300 random chains of 3 to 6 rows, densities up to 9e3): the variance is at most 0.265 of the bound; with all densities replaced by 1 it exceeds the bound by a factor 20.
(t) *Assembly.* Own floating-point assembly (as in (m) below, with own formulas for every state i and every w <= 59, H <= 6): 6.36e-28 (run.py, with its coarser bounds and roundings: 5.72e-28).
(u) *Only on paper:* DD1 to DD5 and Q8 (which sites are averaged, the order of the deletions, the rests that cancel); (r), (s) can only refute.

**Independent checks made for #379472 (quoted with their numbers).**
(h) *All cells of the new tables (TB, depth sums 35/50).* The second program of item (a) (own state machine, 116 states, 1152 rows, the adversary may declare any subset of the five sites used; no import of run.py), every cell and every centre: 241 systems, all hold, largest ratio 0.9999. A common end in TB5 for each of the 21 depths and each kind: 126 of 126, largest ratio 0.9911; with A lowered by 3 % violations are reported. Not checked by this program, as in (a): the statements TB1, TB2 and the constants C_o, C_p.
(i) *New patches.* "Free edge", both ends: for every total spin the matrix of run.py was compared with an own construction of the quadratic form (Cartesian sphere moments, exact values from several primes) at a random highest-weight vector, largest relative difference 8.1e-11, and its positive definiteness was decided again with another factorization; with the ends 1.0695 and 1.1233 the test fails. "One side, long", upper end 1.1587: the same check with 14 primes, largest relative difference 3.6e-11, positive definite again for all ten total spins.
 Hill climbing over all pins (float): "free edge" [1.07339, 1.12346], "one side, long" 1.15864, "long" 1.04837, all inside.
(j) *Section ST on exact small models* (two-valued spins with weights 1 + k s s', random pins, complete enumeration of both facing lines): 616 cases of ST2 and ST3. log CR(K) <= log CR(strips) + 2 J: largest ratio 0.740; log CR(K') <= the sum over the two strips: largest ratio 1.000000. Controls, which must fail: the ratio is 906 if the middle column is not deleted, 3110 if 2 J is left out, 10.8 if one site of a row is not deleted.
(k) *Section OS1 on exact small models* (two-valued spins, X1 and X2 of 1 or 2 columns, 3 to 6 rows): the product formula for D holds to 2e-15 in 43,510 cases, every A lies in the interval of its kind (computed over all corners of the leg cube), the row cost is at most 0.976 of the claimed one. Controls: A of K against the interval with one side averaged, and of P1, P2 against the one with both sides averaged, leave it.
(l) *Section OS2 on exact small models* (generalized eigenvalues, rectangles up to 8 x 1 and 4 x 2, all outside configurations of every window): 851 cases, the inequality with the weight of every column is reached (ratio 1.000000), the one with the sum of v 0.940. With max v instead of the sum it is violated (2.83).
(m) *Assembly.* Own floating-point assembly from the tables and the patch intervals to the final bound (strips site by site, every height 1..463 of pass 2, C3 for every height 1..59, own recursion for the least column sum, thin and thick class): 6.38e-29 (run.py, with its coarser bounds and roundings: 5.74e-29). Taken from run.py there: the profile f, g and its corner part, the torus factor, C4, C5, R_base.
(n) *Only in floating point or only on paper:* the lemmas ST1 to ST6 and OS1 to OS3 are proofs on paper; (j) to (l) test them on other, smaller models and can only refute. The choices y0, m, L0, r2, h2 and the trees are float proposals.

**Independent checks made for #378538 and earlier versions (quoted with their numbers; not repeated unless stated above).**
(g) *Joint end factor (D6).* *D6:* own quadrature on the sphere (no closed formulas of section D): the polynomials N, L agree with it at 2000 random points (1e-12); least partial derivative of N on a grid of the cube 0.084, of L on x + u + v >= -2.2 0.017 (on the whole cube it is negative, so the condition is needed); the largest Omega found by hill climbing is 22.9526 < 23, in both cases (|b| or |b'| short);
the full density of D2 for H = 2, 3, 4, 6 with two, one or no pins, hill climbing: at most 2.93, 4.49, 6.05, 9.20 against the bounds 3.14, 4.72, 6.30, 9.45.
*U5 with different widths:* exact kernels, heights 1, 2, 3, chains 7 + 1 + 5 and 5 + 1 + 3, 966 sets of pins: at most 0.334 of the bound; with one tanh factor too many the bound is violated (up to 2500 times), so the test can fail.
*New cells of A, B:* the second program with completions in a box of half side 35: for each of the 21 depths a = 21..41 and each kind one common end satisfies (1), (2), (3): 126 of 126, largest ratio 0.9912. The cells of T0, T1, T2 are those of #376865, for which every centre was checked (item (a)).
The items (a) to (f) were done for #376865 (sections TB, U5); the check of all cells was repeated for the new tables, item (h).
(a) *Every cell and every centre of the depth tables (TB1-TB6).* A second program with its own state machine (the adversary may declare ANY subset of the five sites used) and no steps of depths: every least depth (a, b) of a cell is a centre of its own, up to half the least sum of the opposite depths. The opposite faces stand at the least distance that occurs; a mark for which the opposite face is the nearer one takes the maximum of both readings. A solution V counts only if one more step gives step(V) <= V (1 - 10^-9).
For the 158 cells of #376865: 432 systems (T0, T1, T2, and A, B at the lateral depth 38), all hold, largest ratio 0.9994. Not checked by this program: the tables (as proposals), C_o, C_p, the class bounds of DW8 (the three start values of (2b) were computed again), and the statements TB1, TB2.
(b) *The tables as they are used (TB4, TB5).* Every entry of T0, T1, T2 (depths 3..42, six kinds) is at least a value proved for it by a cell or by TB1 (d), the tables do not increase in either depth, and T2(a, b) <= A(a) + B(a) q^{38 - b} for b < 38: 37,200 comparisons, no violation.
(d) *Not checked by a second program in this version:* the unchanged parts (see below), and the inequality (iii) for the profiles f, g with the kernel box R = 8 (check (1) was made with R = 11, B = 128). Compared as exact fractions, the new f and g are at least those of #371675 at every x = -2..120, with the same beta, beta', SIDE, q, q_c, h, EPS, so the bound of RP5 with the new tables also follows from the old ones.
(f) *Attempts to refute (floating point; exact contraction of the classical model on small rectangles, own code, pins optimized locally).* TB1 (e) (a): 80 random domains 5 x 7, 5 x 8 with a first trail stopped at y on a line L and a second trail from the other neighbour: largest rho/(q/p) = 0.967 (no class above 1), least A 0.993; the same bounds used at depth 2, where they are not claimed, are violated (1.0009), so the test can fail.
Free law with y anywhere: 5991 domains, largest rho_0/R^0_k = 1.0000, all correlations >= 0. Last factor 9/25: 0.99995 of the bound reached; two adjacent spins (not covered) give 1.31 times the bound. U5: exact kernels, heights 1, 2, 3, widths 5, 11, 17, 1503 sets of pins: at most 0.40 of the bound. TB1 (d): on rectangles 3 x 3 to 6 x 6 the largest |r| found is 0.72 of the bound; |r| <= C^free alone would be violated (4.4).
(e) *Proofs on paper only:* the lemmas TB1 to TB5, TB7 and U5.

**Checks made for #371675 and earlier versions (other code; not repeated).** They concern unchanged parts; their numbers W0, B and step counts are those of #371675.
(1) *Departure weights, adversary, profiles f, g (sections DW, RP1, RP5).* Own state machine in which the adversary may declare ANY subset of the five sites (three neighbours ahead, two corners) used, not only the choices listed in DW4. The class weights (mid, int, free) are recomputed from own plane sums, with the same formulas DW1-DW3; so this checks the arithmetic, not the lemma. The class bounds of DW8 for the tier H1 were taken as claimed.
For each face and pair type the sum of all marks weighted with f(X - l)/f(X) was bounded by one backward integer supersolution, without bins. Inequality (iii) holds in this form for f at X = 5, 6, 7, 8, 10, 12, 15, 20, 30 and for g at X = 7..12, 14, 17, 20, 25, 40, and in the tails. Other depths were not tested this way; the tables were read from run.py; the kernels per bin were not compared.
(2) *Barrier constants, walk bounds, W0, B, budgets.* With the same machine: the constants D (none is larger than the one of run.py), the plane sums and the sums with a deleted ray; with them and the tables f, g an own assembly gives W0 = 4.5295 <= 4.5767 and the same B = 128 (the least integer), and the budgets of pass 2, of section Z and of LG hold.
Taken from run.py or the cited work there: the tables f and g, the patch intervals, the constants for H < 12, the ring at the seam and the constants [R]; the starting row was tried only in a few places.
(3) *Star constant.* 23619/500000 confirmed by other code (exact), 23620/500000 fails for the same test matrix.
(5) *Patches of #355622.* "wide, long" and "wide, start", lower and upper bounds: for every total spin J the matrix of run.py was compared with an own construction of the quadratic form (as in (i)), equal within the exact rounding bound (largest relative difference 8.0e-11), and its positive definiteness was decided again with another factorization.
The spin bases, the coupling coefficients and the rounded matrices were read from run.py; the bases were tested for S+ = 0, rank and dimension. The placement of the averaged sites (Q2, Q3) is a proof on paper, not a computation.
(6) *From the earlier rounds, unchanged constants:* the six other spin patches (#353386: matrices tested against another construction with random vectors, positive definiteness decided again with another factorization), Q_END, SIG1, KAPPA, THETA_E (#352682), floating-point tests of Lemma TEL2, TO and E2.2 that can only refute.
Not checked by a second program: the kernels per bin and the values of f and g at the depths not listed in (1), the proof steps DW1-DW4 (DW3 was not tested on examples), the exact (H1) ring tests, the ring at the seam and the patches for H < 12.

**Credits.** #329941 (Samuil Petkov): the whole recursion and its code. #300677 (treybeathard-jpg): the criterion gamma >= s/(2R), the budgets, strides, the density argument of the telescoping (proved again in section TEL), the auxiliary-site argument for the radii and the bound for the mean (used in sections MB, Q), the
two-update argument, the chain of successive bridges (used in section Z), the construction of the torus opening (used in section TO) and the step count. #344753 (FMP-engineer-1): the star constant 23619/500000.
#308146 (nobody519): the B^2 star test and an earlier lower end. Aronow-Lopatto (hexagonmath.org/pdf/2611.00580v1) and Zhong (hexagonmath.org/pdf/2611.00644v2), as cited there; the arXiv numbers given for them in earlier versions were wrong. Upper end: our #344104. Our #349372: L1 and the patch and star sections' first
version. Our #350344: sections P, S, R, J. Our #350829: sections T, K. Our #351141: section W. Our #352682: sections G, D, B', CG, Z. Our #353386: sections MB, Q, E2, N, TEL, LG, TO. Our #354984: section RC and the depth profile of section RP. Our #355116: sections DW1-DW5, DW7, the kernels of RP2. Our #355322: DW8, DW6 for H = 5, 6. Our #355622: the patches "wide, long" and "wide, start" of section Q. Our #371675: section V (and an intersection of the row costs with trail bounds, not used here). Our #376131 and #376865: sections TB and U5. Our #378538: the joint end factor D6 and the chains of width 7 in U5. Our #379472: sections ST and OS, the patches "free edge" and "one side, long", the tables for the depth sums 50. #379636 (laurilehtinen): the dressing parameter t = 337/400 of the upper end. Our #380582: sections DD and Q8, the four-spin term inside the ring test. New here: B'2, the short last factor in B'1, B'3, B'4.

**Replay.** `python3 -I run.py` under Python 3.12 + NumPy, one core, 2 GB, no network (tools/physics_run.sh, Docker): exit 0 after 233 s, "certified" (exact rational comparison with claim.json).
Last line: {"interval": ["104e-29", "199/12500"]}.

# Upper end (from #344104; the arithmetic of some steps is organized as in section V)

## 1. Trial vectors

Omega is the valence-bond-solid ground state, P_e the projection P^(4) on edge e, H = sum P_e, N = L^2, and

    Phi^a = sum_x (-1)^x S^a_x Omega (a = x, y, z),     Psi^a = (1 - tH) Phi^a - sum_p D_p^a,     t = 337/400,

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

The block tensors of the state weights (3a) and of the equalities are computed by parity classes (section V2). The other tensors are int64 with a range check before every contraction (large ones are split into signed limbs); a matrix product goes through
float64 BLAS only when all its partial sums are integers below 2^53, where float64 is exact; walk supersolutions are
verified in int64; weights, coefficients and the final decision use Python integers and fractions. Otherwise floating point only proposes the
supersolutions, the vector f of 2d and the constant v4 for the 2 x 4 block, and all of them are then verified exactly. The polynomials of 2d are treated in integers; the smallness of t^L and of
eta at L = 10^5 is checked through logarithms with a large reserve. No sampling, no hard-coded intermediate values.
lam = 199/12500, t = 337/400 (from #379636), the operators in `WORDS`, the multipliers in `EQS` and the numbers in `ALPHA`, `COEF`, `WALK` are chosen in advance; every choice is valid, and the bound for this one is verified. The block-state weights are found by bisection in floats and then checked exactly as in (3a).

## 5. Consistency checks made outside `run.py` (not part of the proof)

**New ingredients of this version.**

- *Energy of the trial vector.* If (3) is right, the energy <Psi, H Psi>/<Psi, Psi> cannot exceed the certified value. Classical Monte Carlo of the outer vectors on a 16 x 16 torus with state vectors of the clusters inside (other code, no table
  of 2b, all pairs found by enumeration) for E0, OV, TT and J, and a worm algorithm on the 32 x 32 torus for chi = 9.817 +- 0.008, give **0.015546 +- 0.000026** for the trial vector with t = 33/40 of #344104 (certified there: 0.01593); this was not repeated for t = 337/400.
  That certified value is above it, as it must be; the difference 0.00038 is the loss of the lower bound on chi and of the box.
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

Run (#344104): `python3 -I run.py` (Python 3.12, NumPy; one core, 270 to 380 s and 1.3 GB in the sandbox image). The program asks for a single BLAS
thread before NumPy is loaded; this changes the speed only.
