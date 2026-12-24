# Spin-2 AKLT model on the square lattice: certified interval [361e-70 = 3.61e-68, 0.01593] for the spectral gap

`run.py` proves gamma_L >= 361e-70 = 3.61e-68 for every even L >= e^44 and gamma_L <= 1593/100000 = 0.01593 for every even L >= 10^5. The claim concerns gamma = liminf gamma_L.
The lower end is conditional on the statements of #300677 / #329941 listed under "What is still taken from #300677 / #329941" below, which run.py recomputes numerically but whose
arguments we did not re-prove.

**Lower end (new here).** The lower end uses the multiscale variance recursion of #329941 (Samuil Petkov, Apache-2.0), which builds on #300677
(treybeathard-jpg, Apache-2.0) and on Aronow and Lopatto (arXiv:2611.00580). run.py recomputes all of it.

**New in this version (against our #351141, 268e-75 = 2.68e-73; factor 1.35e5):**

- **Z (section Z).** One tiling lemma with many gaps (a Dobrushin-type argument for the odd and the even blocks) cuts the sides of a rectangle at a constant total factor 10.5074.
  Before, the cutoff N = e^20 of the large rectangles was carried through passes 1 and 2 as a factor e^(2N) = e^40. Now N = e^34 is only an intermediate size; it enters only through the bridge widths, which grow like log N.
- **G (section G).** The width-1 bridge kernel is a Gram kernel, so by Cauchy-Schwarz every cross ratio is at most sup K(a,a) K(c,c)/K(a,c)^2. An exact Bernstein bisection
  in three cosines gives C5 = 3.7608 (was 4.5788).
- **D (section D).** Pass 4 is charged with the density of its intermediate states, which is an average over the facing rows, instead of a cross ratio: C4 = 10.1491 (was 12.7278).
- **B' (section B').** The base constant is R_base = 37.7544 (was 126): diagonal site, then path of three, then one bond.
- **CG (section CG).** The recursion trees of pass 5 are chosen by column generation: R5 = 48.8616 R_base (was 113.9341 R_base).

Kept from our earlier versions: **W** (#351141, weighted two updates and per-column bound vectors), **T, O, E, K** (#350829: pass 5 by two updates across one bridge, the torus opening,
the large-rectangle constants, the exact step counts), **P, S, R, J** (#350344, #349372: patch bounds, star gap with the value of #344753 (FMP-engineer-1), free parameters).
No longer used: the base 126 of #350344 (Lieb-Solovej mass bound), its four-factor minimum, and the direct width-3 bound of #350829.

Previous lower ends: 2.68e-73 in #351141 (ours), 1.24e-73 in #350829 (ours), 3.79e-76 in #350344 (ours), 3.55e-78 in #349372 (ours), 1.20e-78 in #344753,
1e-78 in #329941, 1e-97 in #308146, 5e-129 in #300677.

**Upper end (ours, unchanged).** The upper end is the certificate of our pull request #344104, with the same code and parameters: 0.01593. Its proof is reproduced
below from the README of #344104 (sections 1 to 5).

The interval is a bound on gamma, not a proof of anything beyond it.

## What is still taken from #300677 / #329941

The following is their argument and code, recomputed by run.py but not reviewed or re-proved by us: the criterion gamma_L >= s/(2 R_L); the (H1) ring checks, the barriers, the response bound and
the patch definitions; hence W0 (so C1, C2 and C_T) and C3; the telescoping argument of passes 1 to 4 (in pass 4 with the density bound D1 in place of e^C'); the recursion for large rectangles;
the bound eps for the gap laws of the torus opening. The cross-ratio constants C4 and C5 of #329941 and its base are not used any more.

## Overview of the lower end

gamma_L >= s/(2 R_L), s >= 23619/500000 the gap of the five-spin star, R_L the least constant in Var(f) <= R_L sum_x E Var(f | all spins but x) for the classical law
mu ~ prod_{xy} (1 + n_x . n_y) prod_x dn_x on the torus, dn the normalized area on the unit sphere. run.py bounds

    R_L <= TORUS * e^R_LOSS * TILE * [2 * 93217 * 2 e^C1] * [2 * 2183981 * 20 e^C2] * [2 * 485 * 6 e^C3] * [2 * 118 * 2 e^C4] * R5,

| quantity | value | section |
|---|---|---|
| TORUS (opening the torus, L >= e^44) | 1.000182 | O |
| R_LOSS (large rectangles down to N = e^34) | 1/10000 | E |
| TILE (four applications of Lemma Z) | 10.507360 | Z |
| C1, C2 (passes 1 and 2, wide bridges) | 21.8223, 24.4523 | J, [#329941] |
| C3 (pass 3, bridges of width 5) | 39.3074 | P, [#329941] |
| C4 (pass 4, bridges of width 1, height <= 6) | 10.1491 | D |
| R5 = 48.861577 R_base (pass 5) | 1844.7402 | G, W, CG |
| R_base = 2878774101/76250000 | 37.754414 | B' |

The exponents add up to 59832/625 = 95.7312, and 1/(bound) = 3.618203e-68.

## M. Correlation lemmas

**L1. Site laws are Husimi functions (#349372).** Let |v_1|, ..., |v_k| <= 1. The density q(n) = prod_i (1 + n.v_i) / Z w.r.t. dn equals (k+1) <n_k|rho|n_k> for a density
matrix rho on the spin-k/2 space Sym^k(C^2), with |n_k> = |n>^{(x)k} the coherent state along n. *Proof.* (1 + n.v)/2 = <n|(I + v.sigma)/2|n>, so
prod_i (1 + n.v_i) = 2^k <n_k| P (rho_{v_1} (x) ... (x) rho_{v_k}) P |n_k>, where P projects onto Sym^k and fixes |n_k>. Then sigma = P(...)P >= 0, and
(k+1) int |n_k><n_k| dn = I gives Tr sigma = (k+1) Z / 2^k > 0. Put rho = sigma / Tr sigma.

**Lemma 5 (total variation to correlation).** Let X1, X2 be two random variables such that any two conditional laws of X2 given X1 are within total variation theta, and the same for X1 given X2.
Then their maximal correlation is <= theta. *Proof.* Let T g = E(g(X2) | X1). K = T T* is a self-adjoint Markov operator on functions of X1 whose transition laws are within theta^2. So for bounded centred f,
<f, K^m f> <= ||f||_1 theta^(2m) osc f, and the spectral measure of f carries no mass above theta^2. Bounded functions are dense, hence lambda^2 <= theta^2.

**Lemma 6 (two updates, #300677 section 5).** If X1, X2 have maximal correlation <= lambda < 1, then E Var(f | X1) + E Var(f | X2) >= (1 - lambda) Var f. *Proof.* This is W1 below with alpha = beta = 1.

**Tags and notation for sections G, D, B', CG, Z.** [P] proved here (given the cited statements), [C] computed exactly by run.py, [R] taken from #300677 / #329941, [E] a floating-point estimate that is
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
the only property of C5 used in section T (Lemma T2) and W. It replaces #329941's 2 c_end_w1 + c_bond2 = 4.5788 (H = 2) and the Lemma C of #350344 (H = 1), which are no longer used.

## D. Pass 4: the density of the intermediate states

**Place in #300677.** Section 5, "Rectangles below the cutoff": "For each intermediate i keep the first i columns from Y and the columns after i+b from X, filling the intervening b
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

**D6 (end sites) [P/C].** Pin p present. |Phi(a,c)| <= N_r(u) for |a| = 1, |c| <= r, u = a.p, sg = |a+p| = sqrt(2+2u):
  N_r(u)^2 := (1 + (u + r sg)/3)^2 + (sg/3 + r (6+2u)/15)^2.
Proof. g0 = 1 + (u + c.(a+p))/3 <= 1 + (u + r sg)/3 (and g0 >= 0). g = (a+p)/3 + (1/3 + u/15) c + ((c.p) a + (c.a) p)/15. Let e1 = (a+p)/|a+p|, e2 = (a-p)/|a-p|, e3 orthogonal to both,
c = c1 e1 + c2 e2 + c3 e3. With c.a = C c1 + D c2, c.p = C c1 - D c2, C^2 = (1+u)/2, D^2 = (1-u)/2: (c.p) a + (c.a) p = 2 C^2 c1 e1 - 2 D^2 c2 e2 = (1+u) c1 e1 - (1-u) c2 e2. Hence
g = (sg/3) e1 + (1/15) [ (6+2u) c1 e1 + (4+2u) c2 e2 + (5+u) c3 e3 ]. For -1 <= u <= 1: 0 <= 4+2u <= 6+2u and 0 <= 5+u <= 6+2u, so |g| <= sg/3 + (6+2u)|c|/15 <= sg/3 + r (6+2u)/15.
(u = 1 or -1: limit.) QED
Q_D is an upper bound of N_{3/5}(u) N_1(v)/sqrt(L(x,u,v)) for unit a, a', p (x = a.a', u = a.p, v = a'.p). It bounds [|Phi(a,b~')| |Phi(b~,a')|]/l(Phi(a,a')) at an end site; if the short vector is
b~ instead of b~' exchange a and a' (L is symmetric under (u <-> v)).
[C] dens_end: Q_D = 4115/1000; sg <= (2+2u)/(2 s0) + s0/2 with a rational s0 > 0 per box makes N^2 a polynomial of degree 2; Q_D^2 L - h_{3/5}(u) h_1(v) >= 0 by Bernstein coefficients.
[C] lorentz_end: l(Phi(b,b'))^2 >= M2 = 366/1000 for |b| = 3/5, |b'| = |p| = 1 (ball -> sphere by affinity of K as in D5 (ii)).
Pin omitted: |Phi(a,c)|^2 <= (1 + r/3)^2 + ((1+r)/3)^2; l(Phi(a,a'))^2 >= 4/9 (G2); l(Phi(b,b'))^2 = (1 + r x/3)^2 - (r^2 + 1 + 2 r x)/9, increasing in x (derivative (2r/3)(1 + r x/3) - 2r/9 > 0), so
>= (1 - r/3)^2 - (1-r)^2/9 = 0.6222 at r = 3/5. run.py checks that both are covered by Q_D and M2.

**D7 (result) [P/C].** For 2 <= H <= 6: D <= (Q_D^2/M2) QMID^{H-2}, QMID = lam(1) lam(3/5)/((2/3) sqrt(KAPPA)) >= 1. (End sites: two factors Q_D and two factors 1/l >= ..., product 1/M2. Interior sites: the two numerators give
lam(1) lam(3/5), the denominators 2/3 for K(a,a') and sqrt(KAPPA) for the averaged K(b,b').) H = 1: D <= S <= SIG1^2. So D <= e^{C4}, C4 = log((Q_D^2/M2) QMID^4) rounded up, about 10.149.
It replaces #329941's 2 c_end_w1 + 2 c_mid1 + 2 c_mid2 + c_bond6 = 12.7278. The cross-ratio constant of pass 4 is no longer used.

## B'. The base: rectangles with both sides <= 2

**B'1 (one bond) [P/C].** Let n, k be two adjacent spins with density ~ nu(n) nu'(k)(1 + n.k), nu, nu' products of at most three factors 1 + n.v_i with unit v_i. For unit y let P_y ~ nu(n)(1+n.y).
Let m, C be mean and covariance of the normalized nu, |m| < 1. P_y has the density 1 + z_y.(n - m) w.r.t. nu, z_y = y/(1 + m.y). So TV(P_y, P_y') = (1/2) E_nu |(z_y - z_y').(n - m)| <= sqrt(ga^T C ga), ga = (z_y - z_y')/2.
|z| = 1/(1+m.y) = 1 - m.z, i.e. z^T (I - m m^T) z + 2 m.z = 1: an ellipsoid with centre -m/(1-|m|^2) and (z - z0)^T (I - m m^T)(z - z0) = 1/(1-|m|^2). Hence ga^T (I - m m^T) ga <= 1/(1-|m|^2)
(half the difference of two points of a centred ellipsoid lies in it). If C <= th^2 (1 - |m|^2)(I - m m^T), then TV <= th for all y, y', in both directions; Lemma 5: maximal correlation <= th; Lemma 6 and
"Var(f | k) is a single-site variance": Var f <= (1/(1-th)) (E Var(f | k) + E Var(f | n)).
[C] edge_theta: with z = int nu, g = int n nu, M = int n n^T nu the matrix inequality is X = th^2 (z^2 - |g|^2)(z^2 I - g g^T) - z^2 (z M - g g^T) >= 0 (multiply by z^4).
M = (1/3 + s2/15) I + (1/15) sum_{i != j} v_i v_j^T, s2 = sum_{i<j} v_i.v_j. X = al I + V B V^T; e1, e2, e3 (elementary symmetric functions of its eigenvalues) are 3 al + tr BG, 3 al^2 + 2 al tr BG + e2(BG),
al^3 + al^2 tr BG + al e2(BG) + det BG (G Gram matrix of the pins; the nonzero eigenvalues of V B V^T are those of BG). A symmetric 3 x 3 matrix is >= 0 iff e1, e2, e3 >= 0. For 0, 1, 2, 3 pins the three polynomials are
proved >= 0 on the admissible cosines by Bernstein bisection. THETA_E = 695/1000. [E] the true sup of th^2 is about 0.4797, and the true maximal correlation about 0.467.

**B'2 (path of three) [P].** Sites n2 - n3 - n4, n3 with <= 2 pins, n2 and n4 with <= 3 pins. K(n2, n4) (n3 integrated) is the H = 1 kernel of G3: cross ratio <= SIG1^2, so (T1, Lemma 5) the maximal
correlation of n2 and n4 is <= (SIG1 - 1)/(SIG1 + 1) and Var f <= ((SIG1+1)/2)(E Var(f | n2) + E Var(f | n4)). Given n2, (n3, n4) is a bond with <= 3 pins at each site, B'1. So
Var f <= C_EDGE ((SIG1+1)/2)(V_2 + 2 V_3 + V_4), V_x = E Var(f | all but x), C_EDGE = 1/(1 - THETA_E).

**B'3 (2 x 2) [P].** Cycle n1 n2 n3 n4, two pins (or omitted legs) per site. Integrate n2, n4: independent given (n1, n3), so K(n1,n3) is a product of two H = 1 kernels; cross ratio <= SIG1^4, maximal correlation of n1, n3
<= (SIG1^2 - 1)/(SIG1^2 + 1), Var f <= ((SIG1^2+1)/2)(E Var(f | n1) + E Var(f | n3)). Given n1 the rest is the path n2 - n3 - n4 with n1 as third pin of n2, n4; given n3 the path n4 - n1 - n2.
Adding, every V_x gets the coefficient 2 C_EDGE (SIG1+1)/2: n2 and n4 once from each update, n1 and n3 with 2 from one update. So
R_BASE = C_EDGE (SIG1 + 1)(SIG1^2 + 1)/2 for 2 x 2, C_EDGE for 1 x 2, 1 for 1 x 1. Value 37.7544 (was 126 in #350344).

## P. Local patches

The seven patches of #329941 are certified by exact tests of 6 (1 - x) Z + V > 0 at a lower and an upper value x. We use the same code with new values:
P1 [38/37, 235/198] (was [513/500, 297/250]), P2 [85/83, 213/179] (was [1023/1000, 1191/1000]), Row3 [161/162, 239/197], Row5 [254/257, 359/294], Row6 [273/274, 17/14],
Row2 [44/47, 113/91], 4-nbr ring [196/205, 402/271]. Float generalized eigenvalues proposed them (outside run.py), and only the exact tests decide. The true ranges (floats) are
P1 [1.02715, 1.18675], P2 [1.02419, 1.18979], Row3 [0.99397, 1.21314], Row5 [0.98867, 1.22078], Row6 [0.99649, 1.21399], Row2 [0.93621, 1.24171], 4-nbr [0.95643, 1.48308].
Small denominators keep the 3-limb integer bounds of the 14-site test valid. The largest effect is osc(P2) <= 0.1501 (0.1521 in #329941), which enters C3 2 * 110 times.

## S. Star constant

star() checks 62500 B^2 - 826665 B >= 0 (exact Bareiss in the four symmetry sectors of the Sz = 0 space, rank 337), with B = 280 H_star in #329941's weighted basis.
Every eigenvalue of B is then 0 or >= 826665/62500, so s >= 23619/500000. int64 range: |B^2| <= 1120^2, weights <= 6^5, sector rows of L1 norm <= 4, checked. The scale uses 2/s.

## R and J. Free parameters of the recursion

**Budgets.** #300677 section 4, (3): the row costs of a bridge of half-width r are min{patch cost, B (2 q^{1-r} + q^{-(y-3)} + q^{-(H-1-y)})}, q = 33/25, B = 5879. The transverse part, summed over <= H rows,
is at most J when 2 B H q^{1-r} <= J, and the log cross ratio of the bridge is then <= 2 (W0 + J), W0 = 10.8761. The budgets are free parameters: J1 = 7/200 (pass 1, large rectangles, torus),
J2 = 27/20 (pass 2), J_T = 1/25 (section Z). run.py finds the least r >= R_MIN = 56 for each use and checks the inequality exactly. So C1 = 21.8223, C2 = 24.4523, C_T = 21.8323.

**R_MIN.** #329941 bounds W0 with depth errors that contain T^(3 - R_MIN), R_MIN a lower bound for the half-width of every bridge that uses W0. We take R_MIN = 56 (there 52). Passes 1, 2 and section Z
start their loops at R_MIN; for the large rectangles (longest side l >= N) r = 1 + ceil(log(2 B l / J1)/log q), and run.py checks 2 B N_EXP / J1 >= q^(R_MIN - 1), which is stronger than r >= R_MIN needs (N >= N_EXP).

**Strides.** #300677 section 5 allows any integer stride 1 <= h <= b, at cost 2 (number of steps) ceil((b+h)/h) e^{C'} with the new side cap b + h. We take h1 = b1 and h2 = 6.

**Large rectangles.** N = e^34, log(2B/J1) < L4B = 1273/100, b + 1 <= alpha log l with alpha = 1011/100, c0 = 403/25 (a float proposes the minimiser of rec_loss). All conditions of #329941 on these numbers are checked exactly.
All exponents are rounded up to 1/10^4.

**Result.** r1 = 122, b1 = h1 = 245, P = 490; r2 = 56, b2 = 113, h2 = 6, Q = 119; the sides after section Z are X2 = 22838399 and Y2 = 13103999.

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

The input rectangles of pass 5 have width <= 6 (cap 5 + 1 of pass 3) and height <= 2 (cap 1 + 1 of pass 4). Each pass multiplies the largest constant of its output rectangles, so R5 = max_{w <= 6} r(w) is the last factor.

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
So every "pure tree" built from (c) by steps (d) and reversals, and every convex combination of pure trees, is in V_w. R5 = max_{w <= 6} max_col c_w[col]
bounds the input rectangles of pass 5.

**W3 (computation, exact).** theta_hi = 1 - 1/INV5 >= tanh(C5/4). For t = T/1000 a lower bound m~(t) <= t (1 - t)(1 - theta_hi^2)/((1 + sD)/2) is used, with sD >= sqrt(D) a rational upper bound (sD^2 >= D checked)
and the value rounded down to 1/10^12. The trees come from section CG. Every tree in the final combination is evaluated exactly in Fractions (entries rounded up to 1/10^12), the weights are rounded to 1/10^9 and
renormalized exactly, and r(w) is the exact largest entry. Floats change only the size of the bound, never its validity. run.py prints the trees and weights.
Result: r(w)/R_base = {1: 1, 2: 1, 3: 7.5561, 4: 18.4517, 5: 28.5475, 6: 48.8616}.

## CG. Pass-5 trees by column generation

Section W (#351141) is unchanged as a proof [P]: every tree built from the base vectors by split steps, its mirror image, and convex combinations are in V_w. New is only the choice of the trees [C, floats propose]:
for a price vector q >= 0 the cheapest tree of width w is found recursively, because the cost of a split is (t cost_{w-j}(q restricted to columns j+1..w) + (1-t) cost_{j+1}(q restricted to 1..j+1))/m(t).
The master problem (min over mixtures of the largest entry) returns new prices; repeat. Final trees are evaluated exactly (tree_vec, entries rounded up).

## Z. One tiling instead of the cutoff N in both directions

**What it replaces.** #300677 / #329941: rectangles with a side > N are bisected ("Large open rectangles", loss rec_loss), and then both sides <= N are cut by telescoping, at a cost proportional to N in each direction (e^{2N_EXP} in the power;
N = e^20 in #350829 and #351141). Now N = e^34 is only an intermediate size and the sides are cut by Lemma Z before passes 1 and 2.

**Input [R].** (Section R and J.) A bridge of 2r+1 lines, r >= R_MIN, of transverse size <= H with 2 B H q^(1-r) <= J has log cross ratio <= 2 (W0 + J), uniformly in the facing lines, the pins and omitted legs (open transverse ends).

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

**Z2 (constants) [C].** C_T = 2(W0 + J_T), J_T = 1/25. -log theta = 2 artanh(e^{-C_T/2}) >= 2 e^{-C_T/2} (tanh(C/4) = (1 - y)/(1 + y), y = e^{-C/2}). With k = ceil((c/2) E), E >= e^{C_T/2} exact, theta^k <= e^{-c} <= 1/series_lo(c) =: eps.
All sizes H, t, s, N are integers and exact; r is the least integer >= R_MIN with 2 B H <= J_T q^{r-1}. Note 1 + t/(s+t) = 1 + t/(N - t).

**Z3 (order of the steps) [P given R].** R(X, Y) = sup of the constants over all pinned rectangles of width <= X and height <= Y. After the torus opening and the large rectangles (their code, unchanged, with N_EXP = 34 and L >= e^44) R_L <= TORUS e^{R_LOSS} R(N_BIG, N_BIG).
  R(N_BIG, N_BIG) <= F1 R(X1, N_BIG)   (Lemma Z, horizontal, H = N_BIG, c = 14, N = 10^4 t)
  R(X1, N_BIG)    <= F2 R(X1, Y1)      (Lemma Z, vertical, H = X1, c = 6, N = 20 t)
  R(X1, Y1)       <= F3 R(X2, Y1)      (Lemma Z, horizontal, H = Y1, c = 17/10, s = 1)
  R(X2, Y1)       <= pass 1: 2 ceil((X2 - b1)/h1) ceil((b1+h1)/h1) e^{C1} R(P, Y1),  2 B Y1 q^{1-r1} <= J1
  R(P, Y1)        <= F4 R(P, Y2)       (Lemma Z, vertical, H = P, c = 17/10, s = 1)
  R(P, Y2)        <= pass 2: 2 ceil((Y2 - b2)/h2) ceil((b2+h2)/h2) e^{C2} R(P, Q),   2 B P q^{1-r2} <= J2
then passes 3, 4 (section K) and 5 (sections W, CG) as before. Passes 1 and 2 are #300677's step ("Rectangles below the cutoff") with other side caps; the exact step count is section K.
The statement is for every even L >= e^44 (#351141: e^30); the claim concerns gamma = liminf gamma_L.

## O. Opening the torus (from #350829)

**From #300677 ("Opening both periodic directions"; #329941 with C = C1, unchanged and not reviewed by us).** In one periodic direction of length L, two gaps of
k_* bridges and k_* - 1 separators are put around the cycle, with two nonempty arcs between them. Every final law of a gap has density within eps = e^C1 theta^(k_* - 1)
of one, theta = tanh(C1/4). Hence the arc cross ratio is <= ((1 + eps)/(1 - eps))^4 and the maximal correlation of the two arcs is <= lambda = 2 eps/(1 + eps^2).
#300677 then bounds the two-update constant by 2 and the overlap multiplicity by 2, a factor 4 per direction and 16 in all.

**What we change.** (1) -log theta = 2 artanh(e^(-C1/2)) >= 2 e^(-C1/2). With k_* - 1 = ceil(x e^(C1/2)), x = (C1 + a)/2, this gives theta^(k_* - 1) <= e^(-C1 - a), so eps <= e^-a.
Since e^(C1/2) >= 2, k_* <= K_COEF e^(C1/2) with K_COEF = ceil((C1 + a)/2) + 1. #329941's code is this with a = 3 (check `e^-3 < 1/4`); we take a = 10, so K_COEF = 17 (C1 = 218223/10000).
(2) The two-update constant is 1/(1 - lambda) (Lemma 6), and lambda increases in eps, so EPS_T = 1/series_lo(10) >= e^-10 may be used.
(3) The two updates count gap sites twice and arc sites once. Every rotation of an admissible gap placement along the cut direction is admissible: all bounds are
uniform in the positions and, in the second direction, in the pins of the frozen arc. Averaging over the L rotations, a site lies in a gap with probability f
(combined gap width / L). So the factor is 1 + f, not 2. (4) The combined width is <= 2 k_* (b + 1) <= 2 K_COEF e^(C1/2) ALPHA_B log L, since b + 1 <= ALPHA_B log l
for the large-rectangle widths; run.py also checks b1 + 1 <= ALPHA_B L0, so the bound holds as well if the torus bridges have the widths b1 or b2 < b1 of passes 1 and 2. (log L)/L decreases, so for L >= e^L0, f <= F_T = 2 K_COEF ALPHA_B L0 / series_lo(L0 - C1/2).
This is the expression that #329941 only compares with 3/4. With L0 = 44: F_T < 1e-10, EPS_T = 4.540e-05, and the factor is
TORUS = ((1 + F_T)/(1 - 2 EPS_T/(1 + EPS_T^2)))^2 = 1.000182 instead of 16.

## E. Large rectangles: two elementary constants (from #350829)

**From #300677 ("Large open rectangles"; #329941 with c0 in place of 4).** For a longest side l >= N the first exterior has length j with ceil(l/3) <= j <= floor(l/2).
"At least l/7 choices exist, and for any site at most t_* count it twice", so averaging over j multiplies the largest child constant by (1 + 7 t_*/l)/(1 - e^(-c0-x)),
and "each log loss is at most 7 t_*/l + 2 e^(-c0-x)". Grouping the levels in pairs gives #329941's rec_loss = 7 alpha (3 a0 + 6 a1 + 30 a2)/e^delta + 12/e^c0.

**What we change.** (1) floor(l/2) - ceil(l/3) + 1 >= (l - 1)/2 - (l + 2)/3 + 1 = (l - 1)/6, and (l - 1)/6 >= l/K7 with K7 = 6001/1000 for l >= N = e^34 >= 6001.
So 7 becomes K7 in the first sum. (2) -log(1 - z) = log(1 + z/(1 - z)) <= z/(1 - z) <= z/(1 - e^-c0) for z <= e^(-c0-x). Summed over the levels as before, this gives
6 e^-c0/(1 - e^-c0) = 6/(e^c0 - 1) instead of 12/e^c0; run.py uses 6/(series_lo(c0) - 1). (3) A float proposes c0 = 403/25 as the minimiser of the new rec_loss (steps of 1/100).
The three conditions on c0 (t_*/l decreasing, t_*/l < 1/6, e^-c0 < 1/2) are checked exactly as before. rec_loss <= 1/10000 at N = e^34 (about 1.15e-5 before rounding up).

## K. Exact step counts

#300677 section 5 ("Rectangles below the cutoff"): telescoping over a side of length w with bridge width b and stride h has ceil((w - b)/h) <= w/h steps. The cost is 2 * steps * ceil((b + h)/h) * e^C';
#300677 and #329941 then use w/h. The count increases in w, so the side cap is the worst case. Pass 1: w <= X2, b = h = 245, 93217 steps. Pass 2: w <= Y2, b = 113, h = 6, 2183981 steps.
Pass 3: w <= 490, b = 5, h = 1, 485 steps. Pass 4: w <= 119, b = h = 1, 118 steps.

## A. Arithmetic, error analysis, checks

**Arithmetic.** All decisions use Python integers and Fractions or exact int64 / float64-exact matrix products with range checks (#329941's code). The new code (three-variable Bernstein bisections, the density
constants, the base, the tiling sizes and factors, the tree evaluation, the step counts) is exact integer / rational. Floats only propose: patch values, L4B's start, c0, the multipliers k and s0 per box, the bisected
constants themselves, the trees and their weights, the decimal exponent. Each proposal is then accepted or rejected by an exact test. Square roots and exponentials enter through rational bounds of the correct side.
inv_gap_hi = scale * e^power with #329941's Taylor upper bound for e^x. The lower end is the largest three-digit decimal mant * 10^-k with mant * inv_gap_hi <= 1, found by an exact Fraction floor. No sampling, no hard-coded results.

**Independent checks (other code; not part of the proof and not in this folder).** All in exact arithmetic unless said otherwise, with the claimed constants and no tolerance.
(1) *Certificates.* The polynomials were rebuilt by interpolation from sphere integrals in Cartesian coordinates at rational unit vectors, and the inequalities behind Q_END = 6.556 (without the AM-GM step), SIG1 = 2.402,
Q_D = 4.115 (with sqrt(2 + 2u) as a variable instead of its tangent), M2 = 0.366, KAPPA = 0.6117, the bound 4/9 of D5 (i), the eigenvalue bound of D4 and THETA_E = 0.695 (0 to 3 pins) were proved again by a separate Bernstein subdivision. All pass.
The closed form N_r(u) of D6 was compared with the exact integral at 300 rational configurations (equality at the aligned vector, <= at a random one); its proof is the one in D6.
(2) *Trees.* The printed trees and weights were re-evaluated exactly by another program: 48.861577 R_base at width 6, relative difference to R5 about 1e-11 (run.py rounds up).
(3) *Tail.* In exact fractions and 60-digit decimals: C4, C5, R_base, INV5, the four tilings (r minimal, k, t, N, factor), b1, b2, the step counts, rec_loss, the torus factor, power and scale;
361e-70 holds and 362e-70 fails. This recomputes the formulas of this README from the constants W0, W_p3_max, B and S_STAR printed by run.py; it does not check those four constants.
(4) *Examples in floating point (they can only refute).* The density of section D on actual rows of H = 1, 2, 3, 4, 6 sites, maximized by a local search over facing spins and pins: largest log density found 1.100, 2.258, 3.331, 4.471, 6.625,
against the bounds 1.753, 3.834, 5.413, 6.992, 10.149. Lemma Z (1), (2) on 200 random finite chains: the maximal correlation of the odd and even blocks is at most 0.673 of the bound 2 theta^k.

**Credits.** #329941 (Samuil Petkov): the whole recursion and its code. #300677 (treybeathard-jpg): the criterion gamma >= s/(2R), the budgets, strides, the density argument of the telescoping (used in section D), the
two-update argument, the chain of successive bridges (used in section Z), the torus opening, the large-rectangle averaging and the step count. #344753 (FMP-engineer-1): the star constant 23619/500000 and the idea of tuning c0.
#308146 (nobody519): the B^2 star test and an earlier lower end. Aronow-Lopatto, arXiv:2611.00580, and Zhong, arXiv:2611.00644, as cited there. Upper end: our #344104. Our #349372: L1 and the patch and star sections' first
version. Our #350344: sections P, S, R, J. Our #350829: sections T, O, E, K. Our #351141: section W. New here: sections G, D, B', CG, Z.

**Replay.** `python3 -I run.py` under Python 3.12 + NumPy, one core, 2 GB, no network (tools/physics_run.sh, Docker): exit 0 after 268 s, "certified" (exact rational comparison with claim.json);
the lower end alone takes about 117 s locally. Last line: {"interval": ["361e-70", "1593/100000"]}.

# Upper end (from #344104, unchanged)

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

Run (#344104): `python3 -I run.py` (Python 3.12, NumPy; one core, 270 to 380 s and 1.3 GB in the sandbox image). The program asks for a single BLAS
thread before NumPy is loaded; this changes the speed only.
