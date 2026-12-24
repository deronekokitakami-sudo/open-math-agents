# Spin-2 AKLT model on the square lattice: certified interval [268e-75 = 2.68e-73, 0.01593] for the spectral gap

`run.py` proves gamma_L >= 268e-75 = 2.68e-73 for every even L >= e^30 and gamma_L <= 1593/100000 = 0.01593 for every even L >= 10^5.

**Lower end (new here).** The lower end uses the multiscale variance recursion of #329941 (Samuil Petkov, Apache-2.0), which builds on #300677
(treybeathard-jpg, Apache-2.0) and on Aronow and Lopatto (arXiv:2611.00580). run.py recomputes all of it.

**New in this version (against our #350829, 124e-75 = 1.24e-73; factor 2.161):**

- **W (new proof, section W).** Pass 5 uses *weighted* two updates, t E Var(f | X1) + (1 - t) E Var(f | X2) >= m(t) Var f with
  m(t) = (1 - sqrt(1 - 4 t (1 - t)(1 - lambda^2)))/2 (an elementary lemma for two sigma-algebras with maximal correlation lambda; t = 1/2 is the
  equal-weight inequality used before). The recursion in the width keeps one bound per *column* instead of one number per width, and mixes
  whole recursion trees by convex combinations. The constant of the input rectangles of pass 5 drops from 246.2459 R_base to 113.9341 R_base.
  Nothing else changes: same C1-C5, rec_loss, N, budgets, torus factor and step counts as #350829.

Kept from our #350829 (against #350344, 379e-78 = 3.79e-76):

- **T (proof in #350829).** Pass 5 of the recursion (pinned rectangles of width <= 6 and height <= 2, width-1 bridges) is done by *two updates across one
  bridge* and a recursion in the width, instead of telescoping. This is #300677's own two-update argument ("From cross ratios to two updates") with a
  single bridge: the cross-ratio bound C5 gives maximal correlation <= tanh(C5/4) between the two sides of the bridge, so one split costs
  (e^(C5/2) + 1)/2 = 5.4345 instead of a factor e^C5. Width 3 is bounded directly by the colour argument of section B for three sites
  (overlap of the extremal triple product, exact lower Riemann sum). The constant of the input rectangles of pass 5 becomes 246.25 R_base instead
  of 24 e^C5 R_base = 2337.5 R_base (factor 9.493).
- **O (new proof).** Opening the torus costs a factor 1.000308 instead of 16. #300677 bounds the maximal correlation of the two arcs by 2 eps/(1 + eps^2)
  and then uses the two-update constant <= 2 and the overlap multiplicity <= 2 in each direction. We use 1/(1 - 2 eps/(1 + eps^2)), average the
  positions of the gaps over the rotations of the cut direction (a site is in a gap with probability f <= 6.34e-05), and take longer gaps
  (k_* - 1 = ceil(((C1 + 10)/2) e^(C1/2)), so eps <= e^-10; #329941 has C1 + 3). The statement is now for L >= e^30 (was e^23); the claim concerns gamma = liminf gamma_L.
- **E.** Large rectangles (#300677 "Large open rectangles"): the number of choices of the cut is >= (l - 1)/6, not just >= l/7, and -log(1 - z) <= z/(1 - z)
  replaces <= 2z. At N = e^21 rec_loss drops from 1.6054 to 1.2770 (c0 = 87/25); with N = e^20 (item N) it is 2.8985 (c0 = 13/5, re-proposed by a float, conditions checked exactly).
- **N.** With E, a smaller cutoff pays: N = e^20 (was e^21) and the budgets J1 = 7/200, J2 = 1 (were 1/25, 27/20) were re-chosen by a float model
  of the tail. These are free parameters of #300677 as in #350344; every condition is checked exactly by run.py.
- **K.** In passes 3 and 4 the exact number of telescoping steps ceil((w - b)/h) is used (#300677 states it and then bounds it by w/h): factor 1.0190.

Kept from #350344 and #349372 (ours): **B** base R_base <= 126 (Lieb-Solovej mass bound and comparison with one extremal pair), **C** four-factor
minimum >= 1/3 (H = 1 part of C5), **P** tighter patch bounds, **S** star gap s >= 23619/500000 (value of #344753, FMP-engineer-1),
**R, J, M** re-chosen free parameters of #300677 / #329941 (budgets, strides, alpha, c0, R_MIN = 56, rounding to 1/10^4; budgets, N and c0 are re-chosen again here).

Everything else in the lower end is #329941's code, unchanged and not reviewed by us. That includes the (H1) ring checks, the barriers, the response bound, the patch
definitions, the cross-ratio constants C1 to C5 and the eps bound of the torus opening. Previous lower ends: 1.24e-73 in #350829 (ours), 3.79e-76 in #350344 (ours), 3.55e-78 in #349372 (ours), 1.20e-78 in #344753,
1e-78 in #329941, 1e-97 in #308146, 5e-129 in #300677. The new value is 2.161 times our 1.24e-73.

**Upper end (ours, unchanged).** The upper end is the certificate of our pull request #344104, with the same code and parameters: 0.01593. Its proof is reproduced
below from the README of #344104 (sections 1 to 5).

The interval is a bound on gamma, not a proof of anything beyond it.

## L. Setting and single-site laws (from #349372)

**L0. Where the changes enter.** #300677 (section 1) proves gamma_L >= s / (2 R_L). Here s is the gap of the five-spin star and R_L the least constant in
Var(f) <= R_L sum_x E[Var(f | all spins but x)] for the classical law mu ~ prod_{xy} (1 + n_x . n_y) prod_x dn_x on the torus, with dn the normalized
uniform measure on the unit sphere. The recursion (#300677 section 5, #329941 `certify_lower_bound`) bounds R_L by
(2/s) * 16 * (2/h1) ceil((b1+h1)/h1) * (2/h2) ceil((b2+h2)/h2) * 12 P * 4 Q * 24 * R_base * e^{2N + rec_loss + C1 + C2 + C3 + C4 + C5}.
Round 3 (sections T, K, O, E) replaces 16 by TORUS, lowers rec_loss, and 12 P * 4 Q * 24 * R_base * e^{C5} by 12 (P - 5) * 4 (Q - 1) * R5, R5 = max_{w <= 6} r(w).
Here R_base is the largest constant of a rectangle with both sides <= 2. Its exterior legs are fixed unit spins (pins) or omitted.

**L1. Site laws are Husimi functions.** Let |v_1|, ..., |v_k| <= 1. The density q(n) = prod_i (1 + n.v_i) / Z w.r.t. dn equals (k+1) <n_k|rho|n_k> for a density
matrix rho on the spin-k/2 space Sym^k(C^2), with |n_k> = |n>^{(x)k} the coherent state along n. *Proof.* (1 + n.v)/2 = <n|(I + v.sigma)/2|n>, so
prod_i (1 + n.v_i) = 2^k <n_k| P (rho_{v_1} (x) ... (x) rho_{v_k}) P |n_k>, where P projects onto Sym^k and fixes |n_k>. Then sigma = P(...)P >= 0, and
(k+1) int |n_k><n_k| dn = I gives Tr sigma = (k+1) Z / 2^k > 0. Put rho = sigma / Tr sigma.

**L2. Concentration (from Lieb-Solovej).** Lieb and Solovej, *Proof of an entropy conjecture for Bloch coherent spin states and its generalizations*,
Acta Math. 212 (2014) 379-398, Theorem 2.1: for every concave f on [0,1] and every density matrix rho on the spin-J space, int f(<n|rho|n>) dn >= int f(|<n|N>|^2) dn,
where N is the coherent state at the north pole. Consequence: for q as in L1 and every measurable test phi: S^2 -> [0,1] with s = int phi dn,
int phi q dn <= 1 - (1-s)^{k+1} <= M(s) := 1 - (1-s)^5 (k <= 4). *Proof.* q_N(n) = (k+1) t^k with t = (1 + n_z)/2, which is uniform on [0,1].
The function f(x) = -((k+1)x - c)_+ is concave, so int phi q <= int phi (q - c)_+ + c s <= int (q - c)_+ + c s <= int (q_N - c)_+ + c s.
With c = (k+1)(1-s)^k the right side is the mass of q_N on the cap {t >= 1-s}, 1 - (1-s)^{k+1}.

**L3. Total variation of one site.** Two such densities satisfy TV(q, q') <= 1 - 2^{-4} = 15/16 (take phi = 1{q > q'} in L2 for q and 1 - phi for q').

## B. The base: R_base <= 126

Call a density on S^2 *admissible* if it is as in L1 with k <= 4. Let P*, Q* be the laws on [0,1] with densities 5 t^4 and 5 (1-t)^4, and
beta*(a) = (1 - (1-a)^{1/5})^5.

**B1 (testing region).** For admissible q, q' and every test phi, a = int phi q and b = int phi q' satisfy beta*(a) <= b <= 1 - beta*(1-a).
*Proof.* With s = int phi dn, L2 gives a <= M(s), so s >= 1 - (1-a)^{1/5}. L2 for q' and 1 - phi gives int (1-phi) q' <= M(1-s), so b >= 1 - M(1-s) = s^5 >= beta*(a).
The same for 1 - phi gives 1 - b >= beta*(1-a).

**B2 (interval tests).** Every (a, b) with beta*(a) <= b <= 1 - beta*(1-a) is (P*(I), Q*(I)) for an interval I = [tau, sigma], with tau a Borel function of (a, b).
*Proof.* For 0 < a < 1 and tau in [0, (1-a)^{1/5}] put sigma = (tau^5 + a)^{1/5}, so P*([tau, sigma]) = a, and g(tau) = Q*([tau, sigma]) = (1-tau)^5 - (1-sigma)^5.
Then g(0) = 1 - beta*(1-a), g((1-a)^{1/5}) = beta*(a), and g'(tau) = 5 tau^4 [((1-sigma)/sigma)^4 - ((1-tau)/tau)^4] < 0. So g is a continuous decreasing bijection
onto [beta*(a), 1 - beta*(1-a)]. The cases a = 0 and a = 1 are single points.

**B3 (products).** For admissible pairs (q_1, q'_1), (q_2, q'_2): TV(q_1 (x) q_2, q'_1 (x) q'_2) <= TV(P* (x) P*, Q* (x) Q*) = 1 - 1/126.
*Proof.* Take a test phi(x, y). For each y let a(y) = int phi(x, y) q_1(x) dx and b(y) = int phi(x, y) q'_1(x) dx. By B1 and B2, psi(t, y) = 1{t in I(a(y), b(y))} is a measurable test with
int psi(., y) dP* = a(y) and int psi(., y) dQ* = b(y). So phi has the same difference of expectations under (q_1 (x) q_2, q'_1 (x) q'_2) as psi under (P* (x) q_2, Q* (x) q'_2).
Repeating this in the second variable gives a test on [0,1]^2 with the same difference under (P* (x) P*, Q* (x) Q*). The overlap of the latter is
int int min(25 t^4 u^4, 25 (1-t)^4 (1-u)^4) = 50 int_{t+u<=1} t^4 u^4 = 50 * 4! 4! / 10! = 1/126, since t u <= (1-t)(1-u) iff t + u <= 1. (This is Blackwell's comparison of
experiments, Ann. Math. Stat. 24 (1953) 265-272, for dichotomies, proved directly here.)

**B4 (the base).** A rectangle with both sides <= 2 is bipartite. Given one colour, the <= 2 sites of the other colour are independent with admissible laws
(<= 2 internal neighbours, unit; <= 2 legs, unit or omitted). By B3 any two conditional laws of a colour are within theta = 125/126, in both directions (L3 for one site: 15/16).
*Maximal correlation.* K = T*T is a self-adjoint Markov operator whose transition laws are within theta^2. So for bounded centred f, <f, K^m f> <= ||f||_1 theta^{2m} osc f, and the
spectral measure of f carries no mass above theta^2. Hence lambda <= theta. *Two-colour update* (#300677 section 5): for centred f,
a = ||P_A f||^2 + ||P_B f||^2 <= ||f|| sqrt((1 + lambda) a), so E Var(f|A) + E Var(f|B) >= (1 - lambda) Var f. Efron-Stein for the product colour then gives
R <= 1/(1 - theta) = 126 for 2 x 2, R <= 16 for 1 x 2, R = 1 for 1 x 1. In code (block NEW BASE): the two overlaps are computed by exact polynomial integration
(1/16 and 1/126, compared with 50 * 4!4!/10!), and R_BASE = max(1, 16, 126) = 126.

## C. Four-factor minimum and C5

**Lemma C.** For u_1, ..., u_4 in R^3 with |u_i| <= 1: A = int prod_{i<=4} (1 + n.u_i) dn >= 1/3.
*Proof.* A is affine in each u_i, so its minimum over the balls is attained at unit vectors. With E n_i n_j = d_ij/3, E n_i n_j n_k n_l = (d_ij d_kl + d_ik d_jl + d_il d_jk)/15 and
x = u_2.u_3, y = u_1.u_3, z = u_1.u_2: A = A3 + B.u_4 with A3 = 1 + (x+y+z)/3 and B = a_1 u_1 + a_2 u_2 + a_3 u_3, a_1 = 1/3 + x/15, a_2 = 1/3 + y/15, a_3 = 1/3 + z/15.
So A >= A3 - |B|, |B|^2 = sum_ij a_i a_j G_ij (G the Gram matrix). Since |u_1 + u_2 + u_3|^2 >= 0 gives x + y + z >= -3/2, A3 - 1/3 >= 1/6 > 0, and A >= 1/3 follows from
g = (A3 - 1/3)^2 - sum_ij a_i a_j G_ij >= 0. This holds on the whole cube [-1,1]^3 (no Gram condition is needed). `four_factor_min` builds g as an exact polynomial
(degree <= 2 in each variable, checked) and bisects [-1,1]^3 exactly until all tensor Bernstein coefficients of each box are >= 0 (49 boxes).
The true minimum is 16/45 (regular tetrahedron); 1/3 suffices here.

**Use.** In pass 5 (width-1 bridges of height <= 2) the log cross ratio C5 must cover H = 1 and H = 2. At H = 1 the only deletion is one site with <= 4 fixed factors (two facing spins,
<= 2 pins), so its insertion integral lies in [1/3, 16/5]. The upper end is #300677's Hoelder bound. The log cross ratio is then <= 2 log(48/5) <= 2 * 11309/5000 = 4.5236 (exact
series bound). #329941 has 4.8 = 2 * 2.4 from Jensen. H = 2 keeps #329941's 2 c_end_w1 + c_bond2 <= 4.5788, which is now the binding value. So C5 = 11447/2500.

## P. Local patches

The seven patches of #329941 are certified by exact tests of 6 (1 - x) Z + V > 0 at a lower and an upper value x. We use the same code with new values:
P1 [38/37, 235/198] (was [513/500, 297/250]), P2 [85/83, 213/179] (was [1023/1000, 1191/1000]), Row3 [161/162, 239/197], Row5 [254/257, 359/294], Row6 [273/274, 17/14],
Row2 [44/47, 113/91], 4-nbr ring [196/205, 402/271]. Float generalized eigenvalues proposed them (outside run.py), and only the exact tests decide. The true ranges (floats) are
P1 [1.02715, 1.18675], P2 [1.02419, 1.18979], Row3 [0.99397, 1.21314], Row5 [0.98867, 1.22078], Row6 [0.99649, 1.21399], Row2 [0.93621, 1.24171], 4-nbr [0.95643, 1.48308].
Small denominators keep the 3-limb integer bounds of the 14-site test valid. The largest effect is osc(P2) 0.1521 -> 0.1501, which enters C3 about 2 * 110 times.

## S. Star constant

star() checks 62500 B^2 - 826665 B >= 0 (exact Bareiss in the four symmetry sectors of the Sz = 0 space, rank 337), with B = 280 H_star in #329941's weighted basis.
Every eigenvalue of B is then 0 or >= 826665/62500, so s >= 23619/500000. int64 range: |B^2| <= 1120^2, weights <= 6^5, sector rows of L1 norm <= 4, checked. The scale uses 2/s.

## R and J. Parameters of the recursion

**c0 and rounding.** c0 is the overlap-decay parameter of #329941 (there 3; #344753 uses 173/50). A float proposes the minimizer of rec_loss, c0 = delta - log(7 alpha (3N+3)/12),
rounded to 1/100 (99/25 in #350344; round 3 re-proposes it for the rec_loss of section E: 13/5). The three conditions on c0 in #329941's code are checked as before. C1-C5 and rec_loss are rounded up to 1/10^4.

**Budgets.** #300677 section 4, (3): the row costs are min{patch cost, B (2 q^{1-r} + q^{-(y-3)} + q^{-(H-1-y)})}. The transverse part, summed over <= H rows, is at most J when
2 B H q^{1-r} <= J, and the log cross ratio of the bridge is then <= 2 (W + J). #329941 takes J1 = 1/2 (pass 1 and the large rectangles, r = 1 + ceil(log(4 B l)/log q)) and J2 = 2 (pass 2).
We take J1 = 1/25 and J2 = 27/20. run.py checks 2 B e^N <= J1 q^{r1-1} and 2 B P <= J2 q^{r2-1} in the same loops. For the large rectangles r = 1 + ceil(log(2 B l / J1)/log q),
so log(2B/J1) < L4B = 63/5 replaces log(4B) < 11 in the check b + 1 <= alpha log l. alpha = 296/25 (was 23/2) is the least multiple of 1/100 that passes it.

**Strides.** #300677 section 5 (rectangles below the cutoff) allows any integer stride 1 <= h <= b, at cost 2 (w/h) ceil((b+h)/h) e^{C'} with new side cap b + h.
We take h1 = b1 (was b1 // 3) and h2 = 6 (was 4).

**R_MIN.** #329941 bounds W0 (the uniform cross-ratio constant of wide bridges) with depth errors that contain T^(3 - R_MIN), R_MIN a lower bound for the
half-width of every bridge that uses W0; these errors decrease when R_MIN grows. #329941 takes R_MIN = 52, we take 56. The widths r1, r2 are found by loops
that start at R_MIN (run.py checks r1, r2 >= R_MIN). A large-rectangle bridge (longest side l >= N) has r = 1 + ceil(log(2 B l / J1)/log q), so q^(r-1) >= 2 B l / J1
>= 2 B N / J1 >= q^(R_MIN - 1); run.py checks the last inequality exactly, so r >= R_MIN. The torus opening uses r1, r2. W0 drops from 10.8903 to 10.8761.

**Result.** r1 = 122, b1 = h1 = 245, P = 490; r2 = 56, b2 = 113, Q = 119. C1 = 21.8323, C2 = 24.4523, C3 = 39.3074, C4 = 12.7278, C5 = 4.5788, rec_loss <= 1.6054,
power = 146.5040, scale = 4913233920000000/7873 (values of #350344; round 3: N = e^20, J1 = 7/200, J2 = 1, P = 478, Q = 121, rec_loss <= 2.8985, C5 leaves the power, power = 141.1087; sections T, O, E, K, N). A float model of this tail proposed the parameters (N = 21 stays best). Their admissibility rests on #300677's text quoted
above, which we have not re-proved, as for the rest of the recursion.

## T. Pass 5 by two updates across one bridge (from #350829; its recursion is replaced by section W)

**Input (#300677 / #329941, unchanged).** C5 bounds the log cross ratio of the width-1 bridge kernel at heights 1 and 2, uniformly in pins and omitted legs.
For the bridge column Y between the facing columns a and a', K(a, a') = int Psi(a, y, a') dy, with Psi the product of all factors that involve Y.
Then K(a1, b1) K(a2, b2) / (K(a1, b2) K(a2, b1)) <= e^C5. This is the statement that pass 5 already uses ("the density of each intermediate state relative to the
true law is at most e^C'"). H = 2: 2 c_end_w1 + c_bond2 (#329941). H = 1: 2 log(48/5) (section C). C5 = 4.5788.

**T1 (secant bound).** Let r >= 0 with E r = 1 and essential range in [s, t], t/s <= e^C. Then E (r - 1)_+ <= theta(C) = (e^(C/2) - 1)/(e^(C/2) + 1).
*Proof.* s <= 1 <= t. On [s, t], (x - 1)_+ <= (x - s)(t - 1)/(t - s) (convexity), so E (r - 1)_+ <= (1 - s)(t - 1)/(t - s). With t = rho s this is
(rho + 1 - rho s - 1/s)/(rho - 1), largest at s = rho^(-1/2), where it equals (sqrt(rho) - 1)/(sqrt(rho) + 1), increasing in rho.

**T2 (two updates across one bridge).** Let G be a pinned rectangle of width w >= 3 and height <= 2. For 1 <= j <= w - 2 put X1 = columns 1..j, Y = column j + 1,
X2 = columns j + 2..w. Then Var f <= INV5 (E Var(f | X1) + E Var(f | X2)) with INV5 = 1/(1 - theta(C5)) = (e^(C5/2) + 1)/2.
*Proof.* No bond joins X1 and X2. After integrating Y, the law of (X1, X2) has density Phi1(X1) Phi2(X2) K(a(X1), a'(X2)) / Z, with Phi_i the factors inside X_i.
For two values X1, X1~ the ratio of the conditional densities of X2 is c K(a, a'(X2)) / K(a~, a'(X2)). The ratio of two of its values is a cross ratio,
at most e^C5, so T1 gives TV <= theta(C5). The same holds for X1 given X2. The maximal-correlation argument of B4 then bounds the maximal correlation
by theta(C5), and the two-update inequality of B4 (with the projections onto functions of X1 and of X2) gives the claim.

**T3 (the updates are pinned rectangles).** Given X1, columns j+1..w form a pinned rectangle of width w - j (column j acts as unit pins). So
E Var(f | X1) <= r(w - j) sum over x in columns j+1..w of E Var(f | all but x), and E Var(f | X2) <= r(j + 1) times the sum over columns 1..j+1
(#300677: "each conditional update is an admissible pinned rectangle").

**T4 (width 3 directly).** A pinned rectangle of width 3 and height <= 2 is bipartite. Each colour has <= 3 sites, each with <= 4 factors. B3 holds for m sites
with the same proof (replace the coordinates one at a time), so the colour laws are within TV(P*^3, Q*^3) = 1 - OVL3. Hence the constant is <= 1/OVL3.
OVL3 = 2 P*^3(t1 t2 t3 <= (1-t1)(1-t2)(1-t3)) = 2 int int 25 t1^4 t2^4 tau^5 dt1 dt2, with tau = (1-t1)(1-t2)/((1-t1)(1-t2) + t1 t2) (integrate t3: P*(t3 <= tau) = tau^5).
tau decreases in each variable and t^4 increases. So the lower Riemann sum on the 3000 x 3000 grid, with the box value
25 (i/n)^4 (j/n)^4 tau((i+1)/n, (j+1)/n)^5 and each term rounded down, is a lower bound: OVL3_LO = 0.0011058, 1/OVL3_LO = 904.35.
Checks only: Monte Carlo 0.0011085, Gauss quadrature 0.0011132.

**Recursion.** r(1) = r(2) = R_base = 126 (section B). For w >= 3 and any set S of splits, averaging T2 over j uniform in S and inserting T3 gives
r(w) = INV5 max over columns col of (1/|S|) sum over j in S of (r(w - j) [col >= j + 1] + r(j + 1) [col <= j + 1]).
For w = 3, the value min(that, 1/OVL3_LO) is used. run.py tries all S. Result (exact; printed as floats): r(w)/R_base = {1: 1.0, 2: 1.0, 3: 7.1774, 4: 41.7228, 5: 78.0112, 6: 246.2459}, splits {3: 'colours', 4: (1, 2), 5: (2,), 6: (2, 3)}.
The input rectangles of pass 5 have width <= 6 = b3 + h3 and height <= 2. Every pass of the recursion multiplies the largest constant of its output rectangles.
Hence 24 e^C5 R_base may be replaced by R5 = max_w r(w) = r(6), and C5 leaves the power (power = 141.1087).
INV5 uses E_UP^2 * series_hi(C5/2 - 2) > e^(C5/2).

**What T does not use.** Nothing new from #329941 beyond the meaning of C5; no new cross ratio, no change of passes 1 to 4.
Rejected (estimates): two updates in pass 4 (one split costs (e^(C4/2) + 1)/2, about 290); two bridges in one overlap (r(6) about 545 R_base); a direct colour bound at width 4 (1/OVL4 about 7000).

## W. Pass 5: weighted two updates and per-column bound vectors (new)

**W1 (weighted two updates).** Let G1, G2 be sub-sigma-algebras of a probability space with |E g1 g2| <= lambda ||g1|| ||g2|| for all mean-zero
g_i in L2(G_i), 0 <= lambda < 1. For alpha, beta > 0 and every f in L2:
alpha E Var(f | G1) + beta E Var(f | G2) >= m Var f, with m = ((alpha + beta) - sqrt((alpha + beta)^2 - 4 alpha beta (1 - lambda^2)))/2,
the smaller eigenvalue of Q = [[alpha, lambda sqrt(alpha beta)], [lambda sqrt(alpha beta), beta]].
*Proof.* Let E f = 0, a = ||P1 f||, b = ||P2 f|| (P_i the conditional expectations), x = (sqrt(alpha) a, sqrt(beta) b), g = alpha P1 f + beta P2 f.
Then |x|^2 = <f, g> <= ||f|| ||g||, and ||g||^2 = alpha^2 a^2 + beta^2 b^2 + 2 alpha beta <P1 f, P2 f> <= x^T Q x <= M |x|^2 (P_i f has mean zero;
M = alpha + beta - m the larger eigenvalue). So |x|^2 <= M ||f||^2, and alpha (||f||^2 - a^2) + beta (||f||^2 - b^2) >= m ||f||^2, since
E Var(f | G_i) = ||f||^2 - ||P_i f||^2. m decreases in lambda, so any upper bound of lambda may be used. alpha = beta = 1 gives 1 - lambda (section B4).

**W2 (bound vectors).** V_w = vectors c (one entry per column) with Var f <= sum_x c[col(x)] E Var(f | all but x) for *every* pinned rectangle of width w and
height <= 2. (a) V_w is convex and upward closed. (b) It is closed under reversal (the mirror image of a pinned rectangle is one). (c) R_base (1, 1) is in V_2
(section B). (d) (1/OVL3_LO)(1, 1, 1) is in V_3 (T4). (e) For a split at column j + 1 (T2: lambda <= tanh(C5/4)), t in (0, 1), A in V_{w-j}, B in V_{j+1}:
c[col] = (t A[col - j] [col >= j + 1] + (1 - t) B[col] [col <= j + 1]) / m(t) is in V_w. This follows from W1 with alpha = t, beta = 1 - t and T3 written with
vectors: the update given X1 is a pinned rectangle whose columns are j+1..w in the same order, so A applies column by column, and the same holds for B.
So every "pure tree" built from (c), (d) by steps (e) and reversals, and every convex combination of pure trees, is in V_w. R5 = max_{w <= 6} max_col c_w[col]
bounds the input rectangles of pass 5. Section T's recursion is the special case t = 1/2 with scalar children.

**W3 (computation, exact).** theta_hi = 1 - 1/INV5 >= tanh(C5/4). For t in {1/50, ..., 49/50}: m~(t) <= t (1 - t)(1 - theta_hi^2)/((1 + sD)/2), with sD >= sqrt(D) a
rational upper bound (sD^2 >= D checked) and the value rounded down to 1/10^12. Pure vectors are built exactly in Fractions (entries rounded up to 1/10^12).
A float simplex proposes the minimax convex combination at each width and which vectors are kept for the next widths (at most 30 plus mirrors). The weights are rounded down
to 1/10^9 and renormalized exactly, and r(w) is the exact maximum entry. Floats change only the size of the bound, never its validity.
Result: r(w)/R_base = {1: 1, 2: 1, 3: 7.1774, 4: 32.2414, 5: 59.0678, 6: 113.9341} (section T: 7.1774, 41.7228, 78.0112, 246.2459). Exact R5 = 2871138631466079336093149/199999999600000000000.
The extra cost is about one second.

**What W does not use.** No new cross ratio and no new base constant. The only input is lambda <= tanh(C5/4) from T2.
The value 113.9 is not optimal: a separate program with another choice of kept vectors reaches 111.49 (exact, see section A; not used here). Estimates (floats, not used): Scalar children with weights give 159.7; vectors with t = 1/2 only give 193.3.
A smaller C5 would help: 4.0 would give 63.8. But the H = 2 part binds, and its sharp value needs a sup over 8 sphere parameters.

## O. Opening the torus (from #350829)

**From #300677 ("Opening both periodic directions"; #329941 with C = C1, unchanged and not reviewed by us).** In one periodic direction of length L, two gaps of
k_* bridges and k_* - 1 separators are put around the cycle, with two nonempty arcs between them. Every final law of a gap has density within eps = e^C1 theta^(k_* - 1)
of one, theta = tanh(C1/4). Hence the arc cross ratio is <= ((1 + eps)/(1 - eps))^4 and the maximal correlation of the two arcs is <= lambda = 2 eps/(1 + eps^2).
#300677 then bounds the two-update constant by 2 and the overlap multiplicity by 2, a factor 4 per direction and 16 in all.

**What we change.** (1) -log theta = 2 artanh(e^(-C1/2)) >= 2 e^(-C1/2). With k_* - 1 = ceil(x e^(C1/2)), x = (C1 + a)/2, this gives theta^(k_* - 1) <= e^(-C1 - a), so eps <= e^-a.
Since e^(C1/2) >= 2, k_* <= K_COEF e^(C1/2) with K_COEF = ceil((C1 + a)/2) + 1. #329941's code is this with a = 3 (check `e^-3 < 1/4`); we take a = 10, so K_COEF = 17 (C1 = 218223/10000).
(2) The two-update constant is 1/(1 - lambda) (Lemma 6 of section B4's argument), and lambda increases in eps, so EPS_T = 1/series_lo(10) >= e^-10 may be used.
(3) The two updates count gap sites twice and arc sites once. Every rotation of an admissible gap placement along the cut direction is admissible: all bounds are
uniform in the positions and, in the second direction, in the pins of the frozen arc. Averaging over the L rotations, a site lies in a gap with probability f
(combined gap width / L). So the factor is 1 + f, not 2. (4) The combined width is <= 2 k_* (b + 1) <= 2 K_COEF e^(C1/2) ALPHA_B log L, since b + 1 <= ALPHA_B log l
for the large-rectangle widths; run.py also checks b1 + 1 <= ALPHA_B L0, so the bound holds as well if the torus bridges have the widths b1 or b2 < b1 of passes 1 and 2. (log L)/L decreases, so for L >= e^L0, f <= F_T = 2 K_COEF ALPHA_B L0 / series_lo(L0 - C1/2).
This is the expression that #329941 only compares with 3/4. With L0 = 30: F_T = 6.338e-05, EPS_T = 4.540e-05, and the factor is
TORUS = ((1 + F_T)/(1 - 2 EPS_T/(1 + EPS_T^2)))^2 = 1.000308 instead of 16.

## E. Large rectangles: two elementary constants (from #350829)

**From #300677 ("Large open rectangles"; #329941 with c0 in place of 4).** For a longest side l >= N the first exterior has length j with ceil(l/3) <= j <= floor(l/2).
"At least l/7 choices exist, and for any site at most t_* count it twice", so averaging over j multiplies the largest child constant by (1 + 7 t_*/l)/(1 - e^(-c0-x)),
and "each log loss is at most 7 t_*/l + 2 e^(-c0-x)". Grouping the levels in pairs gives #329941's rec_loss = 7 alpha (3 a0 + 6 a1 + 30 a2)/e^delta + 12/e^c0.

**What we change.** (1) floor(l/2) - ceil(l/3) + 1 >= (l - 1)/2 - (l + 2)/3 + 1 = (l - 1)/6, and (l - 1)/6 >= l/K7 with K7 = 6001/1000 for l >= N = e^20 >= 6001.
So 7 becomes K7 in the first sum. (2) -log(1 - z) = log(1 + z/(1 - z)) <= z/(1 - z) <= z/(1 - e^-c0) for z <= e^(-c0-x). Summed over the levels as before, this gives
6 e^-c0/(1 - e^-c0) = 6/(e^c0 - 1) instead of 12/e^c0; run.py uses 6/(series_lo(c0) - 1). (3) A float proposes c0 = 13/5 as the minimiser of the new rec_loss (steps of 1/100).
The three conditions on c0 (t_*/l decreasing, t_*/l < 1/6, e^-c0 < 1/2) are checked exactly as before. rec_loss <= 2.8985 at N = e^20 (1.2770 at e^21; #350344: 1.6054 at e^21).

## K. Exact step counts in passes 3 and 4

#300677 section 5 ("Rectangles below the cutoff"): telescoping over a side of length w with bridge width b and stride h has ceil((w - b)/h) <= w/h steps. The cost is
2 * steps * ceil((b + h)/h) * e^C'; #300677 and #329941 then use w/h. The count increases in w, so the side cap is the worst case. Pass 3 (b = 5, h = 1, w <= P = 478):
2 * 473 * 6 instead of 12 * 478. Pass 4 (b = 1, h = 1, w <= Q = 121): 2 * 120 * 2 instead of 4 * 121. run.py checks that #329941's 12 P and 4 Q equal 2 w ceil((b+h)/h)
for these b and h. Factor 1.0190.

## A. Arithmetic, error analysis, checks

**Arithmetic.** All decisions use Python integers and Fractions or exact int64 / float64-exact matrix products with range checks (#329941's code). The new code
(four_factor_min, base overlaps, star bounds, the pass-5 recursion with weighted two updates and bound vectors (W), ovl3_lower, the step counts, the torus factor, the new rec_loss) is exact rational. Floats only propose parameters (patch values, L4B start, c0, the decimal exponent) that exact checks then accept, and in section W which recursion trees are kept and their mixing weights (the bound is evaluated exactly).
inv_gap_hi = scale * e^power with #329941's Taylor upper bound for e^x. The lower end is the largest three-digit decimal mant * 10^-k with mant * inv_gap_hi <= 1,
found by exact Fraction floor. No sampling, no hard-coded results.

**Independent checks (check/, other code; not part of the proof).** From round 2 (check_low2.py): Lemma C by interval arithmetic, star by exact diagonalization
(gap 0.047238144), patch matrices, base overlap 1/126. New (check_low3.py): (1) *toy models*: on 300 random positive kernels with one-sided weights the maximal correlation
(SVD) is <= tanh(log CR / 4) (largest ratio 0.990). On random finite chains of width 5 and 6 (2 or 3 states per site), the true Poincare constant is below the width
recursion built from the true base constants of all pinned windows and the true bridge cross ratios. (2) *arithmetic*: 60-digit Decimal recomputation from the `LOWER DATA` /
`LOWER CONSTANTS` lines: INV5 >= (e^(C5/2) + 1)/2; r(w) recomputed over all weight vectors on a grid of step 1/12 (the run's uniform sets are optimal there); OVL3_LO below
the Gauss-quadrature value of OVL3; the torus factor from K_COEF, e^(-10) and the gap fraction; rec_loss and the conditions on c0; the budget conditions (r1, r2 minimal, R_MIN, L4B, alpha, C1, C2); power without C5; step counts; the scale formula; 1/(scale e^power) >= the claimed lower end, with mant + 1 failing.

**New checks for W (check_low4.py, other code).** (1) Lemma W1 on 1000 random finite laws of (X1, Y, X2): the exact minimum of
(t E Var(f | X1) + (1 - t) E Var(f | X2))/Var f (generalized eigenvalues) is >= m(t, lambda) with lambda the SVD maximal correlation. The ratio reaches 1.00000, so W1 is sharp.
(2) On random finite chains (2-3 states, width <= 6), every vector built by step (e) and its mirror satisfies the vector inequality on every window with every
frozen boundary (exact matrix test). (3) 60-digit Decimal: theta_hi >= tanh(C5/4), m~(t) <= m(t, theta) at all 49 grid points. R5 recomputed by another
solver (multiplicative weights, other pruning) gives 115.9 R_base against the run's 113.9 R_base (1.7% weaker, so it does not by itself confirm 113.9). A third program (own simplex,
other pruning; every used tree re-evaluated in exact fractions from its splits and weights) gives 111.4889 R_base <= 113.9341 R_base, which confirms the run's value with room to spare. Scale formula, power, and 1/(scale e^power) = 2.687385e-73 >= 268e-75, with 269e-75 failing. All PASS.

**Credits.** #329941 (Samuil Petkov): the whole recursion and its code. #300677 (treybeathard-jpg): the criterion gamma >= s/(2R), the budgets, strides, two-colour base and
two-update argument (used with one bridge in section T), the torus opening and the large-rectangle averaging (sections O, E), and the step count of section K. #344753 (FMP-engineer-1): the star constant 23619/500000 and the idea of tuning c0. #308146 (nobody519): the B^2 star test and an earlier lower end. Aronow-Lopatto,
arXiv:2611.00580, and Zhong, arXiv:2611.00644, as cited there. Lieb-Solovej (2014): the coherent-state theorem. Blackwell (1953): comparison of experiments. Upper end: our #344104.
Our #349372: section L. Our #350344: sections B, C, P, S, R, J, M. Our #350829: sections T, O, E, K, N, whose lower end 1.24e-73 this replaces. New here: section W.

**Replay.** `python3 -I run.py` under Python 3.12 + NumPy, one core, 2 GB, no network (tools/physics_run.sh, Docker): exit 0 after 306 s (a second job running), "certified" (exact rational comparison with claim.json); the lower end alone takes about 134 s locally. Last line: {"interval": ["268e-75", "1593/100000"]}.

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
