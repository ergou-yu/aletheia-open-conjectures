# Complete Catalog: Open Conjectures, Externally Resolved Entries, Proved Theorems & Self-Refutations

This catalog maintains a strict four-way epistemic boundary:
1. **Part I**: **15 Active Zone-B Open Conjectures** (`machine_verified = False`, `release_eligible = False`, 0 blocking objections, non-superseded),
2. **Part II**: **Externally Resolved Conjectures** (discovered independently and subsequently closed externally — moved out of Part I immediately upon verification),
3. **Part III**: **Newly Proved Structural Theorems** (including 15 kernel-verified Core Lean 4.29.1 theorem modules), and
4. **Part IV**: **Lakatos Self-Refutations & Transparently Filtered Candidates** (never presented as active open conjectures).

---

## Part I — Active Zone-B Open Conjectures (15 Entries, 0 Blockers)

### Track 1: Combinatorics, Matroid Theory & Special Functions (3 Entries)

1. **`CONJ-702` — Rank-2 Matroid Ehrhart $h^*$-Polynomial Excess-Mass Classification & $s=5$ Isolated Real-Rooted Island** (`10/12`, Zone B, Condorcet #1)
   - **Frontier Anchor**: Directly follows Houshan Fu (Sep 2026, `arXiv:2609.37439`), who proved real-rootedness for 3-class rank-2 matroids $M_2(a, b, c)$ with $a \le 3$ and disproved Ferroni's conjecture at $M_2(4, 561, 600)$.
   - **Statement**: For any rank-2 paving matroid $M_2(a_1, \dots, a_{m-2}, b, c)$ ($a_1 \le \dots \le a_{m-2} \le b \le c$), real-rootedness of $h^*(M; z)$ is governed by the **excess mass** $s(M) = \sum_{i=1}^{m-2} a_i$ (not $\min a_i$): $s \in \{1, 2, 3, 5\}$ are unconditionally real-rooted for all $m \ge 3$ and all partitions of $s$, whereas $s = 4$ and all $s \ge 6$ admit non-real-rooted examples.
   - **Proved vs Open Split**: $m = 3, s \le 3$ is proved by Fu (2026); the $b \to \infty$ cliff limit for $s = 5$ is unconditionally proved by our `THM-M70-6`; the open content is $(s = 5, m \ge 3) \cup (s \in \{2, 3\}, m \ge 4)$ across finite-$b$, sub-cliff, proportional, and $m \ge 4$ head-perturbation regimes.
   - **Lean 4 Backing**: `ThmM70_1_Rank2ExcessMass.lean` + `ThmM70_6_BesselHerglotzPick.lean` + `OpenConjectureStatements.lean` (`CONJ_702_ExcessMass5Island_Statement`).
   - **Dossier**: [`conjectures/04-combinatorics-matroid-theory/CONJ-702_rank2_matroid_ehrhart_hstar_excess_mass_island.tex`](conjectures/04-combinatorics-matroid-theory/CONJ-702_rank2_matroid_ehrhart_hstar_excess_mass_island.tex) (`sha256: 519342c7848ce9df`)

2. **`CONJ-703` — Rank-2 Matroid $h^*$-Polynomial Bessel Extremal Complex-Root Cone & Hurwitz Stability** (`9/12`, Zone B, Condorcet #2)
   - **Statement**: Every root $z$ of $h^*(M; z)$ for any rank-2 matroid $M$ lies strictly inside the acute negative-real-axis sector $|\arg(-z)| < \theta_2^* = 1.9920467178^\circ$, where $\theta_2^* = 2\arg(x^*)$ is achieved uniquely in the sliding-window Bessel limit at $(K=3, \nu=37)$ ($s=4, c-b=39$, $x^* = 45.29666794216481 + 0.7875114889210293i$). Consequently, every rank-2 matroid $h^*$-polynomial is strictly Hurwitz stable.
   - **Evidence**: Exhaustive 45-digit sweep over $K = 3..35$; exact $O(1/b)$ asymptotic angle slope $\kappa_1(35) = -608.6595\,\mathrm{deg}\cdot b < 0$ verified up to $b = 10^6$ (`1.99143800 deg < 1.99204672 deg`), confirming strict approach from below.
   - **Lean 4 Backing**: `ThmM70_1_Rank2ExcessMass.lean` + `ThmM70_6_BesselHerglotzPick.lean`.
   - **Dossier**: [`conjectures/04-combinatorics-matroid-theory/CONJ-703_rank2_matroid_hstar_bessel_root_cone_hurwitz.tex`](conjectures/04-combinatorics-matroid-theory/CONJ-703_rank2_matroid_hstar_bessel_root_cone_hurwitz.tex) (`sha256: 61205f33d7260caa`)

3. **`CONJ-303-r1` — Non-Equilibrium Cross-ULC & Unicyclic Fiber Bijection for Directed Spanning-Tree Polynomials** (Zone B)
   - **Statement**: Structural ultra-log-concavity and unicyclic fiber bijection conjecture for directed spanning-tree polynomials of non-equilibrium Markov graphs, tightly coupled to `CONJ-302-r1` via the exact reduction theorem `CLM-006` (`Theorem 13`).
   - **Lean 4 Backing**: `CLM006_Theorem13_CrossULCBridge.lean` (421 lines, Gate-K kernel-verified Core Lean 4.29.1).
   - **Dossier**: [`conjectures/04-combinatorics-matroid-theory/CONJ-303-r1_directed_spanning_tree_cross_ulc_bijection.pdf`](conjectures/04-combinatorics-matroid-theory/CONJ-303-r1_directed_spanning_tree_cross_ulc_bijection.pdf) (`sha256: 5a00ef91fdc4eaca`)

---

### Track 2: Number Theory & Diophantine Approximation — Euler $\gamma$ & Irregular Motives (9 Entries)

4. **`CONJ-403-r1` — Zero Irrationality-Measure Barrier for All Finite-Order Non-Fuchsian Confluent Meijer-$G$ & CMF Approximations to $\gamma$** (`10/12`, Zone B, **Cross-Provider** Condorcet #1)
   - **Statement**: For every finite order $r \ge 2$ and every non-constant rational approximation sequence $P_n/Q_n \to \gamma$ generated along a positive rational ray of a confluent Meijer-$G$ / exponential-integral MOP / Conservative Matrix Field recurrence whose minimal $\mathbb{Q}[n]$-recurrence is non-Fuchsian at $\infty$ (gauge-invariant Birkhoff–Newton slope span $\Delta\sigma = \sigma_{\max} - \sigma_{\min} > 0$), the reduced irrationality rate satisfies $\lim_{n\to\infty} \frac{-\ln|\gamma - P_n/Q_n|}{\ln Q_n} = 0$.
   - **Lean 4 Backing**: `CLM024_BirkhoffNewtonSlopeAndPrimeBands.lean` (`s38_logfree_prime_bands_lcm_clearing_and_slope`).
   - **Dossier**: [`conjectures/03-number-theory/CONJ-403-r1_non_fuchsian_meijerG_cmf_euler_gamma_barrier.tex`](conjectures/03-number-theory/CONJ-403-r1_non_fuchsian_meijerG_cmf_euler_gamma_barrier.tex) (`sha256: a94b71e5644bcce0`)

5. **`CONJ-932` — Uniform Adelic Decoupling of the Euler Irregular Motive $(\delta, g(1))$ on Congruence Lattices $\Gamma_m$** (`9/12`, Zone B, Wave 66 Condorcet #1)
   - **Statement**: Quantitative uniform adelic decoupling conjecture pairing the real irregular period $\delta = e E_1(1)$ and the profinite $p$-adic Euler series $g_p(1) = \sum_{k=0}^\infty (-1)^k k! \in \mathbb{Z}_p$ on the congruence lattices $\Gamma_m = \{(B, A) \in \mathbb{Z}^2 : m! \mid (A - G_m B)\}$. At $m = 1$, it specializes to $\delta \notin \mathbb{Q}$ with irrationality measure $\mu(\delta) = 2$; for general $m$, it strengthens Roth's theorem by a factor of $m!$ with a sharp phase transition at $\varepsilon = 0$.
   - **Lean 4 Backing**: `Prop65_1_CongruenceLattice.lean`.
   - **Dossier**: [`conjectures/03-number-theory/CONJ-932_euler_irregular_motive_adelic_decoupling.tex`](conjectures/03-number-theory/CONJ-932_euler_irregular_motive_adelic_decoupling.tex) (`sha256: 94ee452ae002a640`)

6. **`CONJ-930` — Sharp Borel–Cantelli Profinite Spectral Flatness of Euler $p$-Adic Congruence Lattices $\Gamma_m$** (`8/12`, Zone B, Wave 66 Condorcet #2)
   - **Statement**: Sharp Borel–Cantelli spectral flatness conjecture for the successive minima $\lambda_1(\Gamma_m)$ of $\Gamma_m$, asserting concentration around the exact Haar exponent $1/2$ ($\log \lambda_1(\Gamma_m) / \log(m!) \to 1/2$), exponentially sharper than the 37-year $\frac{\ln 2}{2} m$ Padé barrier; verified across 995 exact lattices ($m = 6..1000$, zero LLL).
   - **Lean 4 Backing**: `Prop65_1_CongruenceLattice.lean` + `OpenConjectureStatements.lean` (`CONJ_930_EulerCongruenceLatticeFlatness_Statement`).
   - **Dossier**: [`conjectures/03-number-theory/CONJ-930_euler_padic_congruence_lattice_spectral_flatness.tex`](conjectures/03-number-theory/CONJ-930_euler_padic_congruence_lattice_spectral_flatness.tex) (`sha256: 81bb5a4b29ab08ce`)

7. **`CONJ-911` — 1D Positive Hyperbolic-Fiber Real-$S$ Decoupling & Unconstrained Integer-$D$ Conjecture for $\gamma$** (`9/12`, Zone B, **Cross-Provider** Sprint #45–#52 Condorcet #1; strictly subsumes `CONJ-910`)
   - **Statement**: Leveraging the exact hyperbolic fiber quotient (`THM-M45-1`) and Abel composite basis $E_k(u)$ (`THM-M45-4`), asks for an unbounded sequence $M_k$, unconstrained integer polynomials $D_{M_k} \in \mathbb{Z}[u]$, and real auxiliary polynomials $S_{M_k}(u) = (1-u)(D_{M_k}(1) + \sum_{r\text{ comp}} \beta_r E_r(u))$ with $D_{M_k}(u) + S_{M_k}(u)/\ln u \ge 0$ on $(0,1)$ achieving supercritical denominator-clearing decay $L_{M_k} \mathcal{I}(D_{M_k}, S_{M_k}) \to 0$. True implies $\gamma \notin \mathbb{Q}$ unconditionally; false yields an explicit Riesz dual measure obstruction closing all 1D/2D positive Sondow–Gram cones.
   - **Lean 4 Backing**: `CLM031_HyperbolicFiberDecouplingAndFarkas.lean` + `CLM033_FareyExclusionAndPeelingCascade.lean`.
   - **Dossier**: [`conjectures/03-number-theory/CONJ-911_hyperbolic_fiber_real_S_decoupling_unconstrained_D.tex`](conjectures/03-number-theory/CONJ-911_hyperbolic_fiber_real_S_decoupling_unconstrained_D.tex) (`sha256: 896f3f004efd2b63`)

8. **`CONJ-502-r3` — Doubly-Balanced Shifted Log-Free Markov–Lukács Single-Crossing Cone Exact $L^1$ Capacity Preservation** (`9/12`, Zone B, **Cross-Provider**; upgrades `CONJ-502-r1/r2`)
   - **Statement**: For every fixed shift $\theta \in [0, 0.35]$, imposing all $\pi(M)$ prime log-free constraints and double-balance ($M_1 = M_2 = 0$) on the Markov–Lukács single-crossing cone incurs zero $O(1)$ asymptotic $L^1$ capacity loss, saturating the closed-form shifted MRS capacity $\eta_{\mathrm{SC}}(\theta) > 2\ln(2+\sqrt{3}) \approx 2.633916$.
   - **Lean 4 Backing**: `CLM027_FiveSixthsCancellationAndVandermonde.lean`.
   - **Dossier**: [`conjectures/03-number-theory/CONJ-502-r3_doubly_balanced_markov_lukacs_cone_capacity.tex`](conjectures/03-number-theory/CONJ-502-r3_doubly_balanced_markov_lukacs_cone_capacity.tex) (`sha256: e9d4a3e31b6b615d`)

9. **`CONJ-501-r1` — Abel–Plana $L^2$ RKHS Full-Prime-Elimination Spectral Collapse Exact $\Theta(\pi(M)/M)$ Rate** (`9/12`, Zone B, **Cross-Provider** Sprint #39 #2; quantitatively sharpens `CONJ-401-r1`)
   - **Lean 4 Backing**: `CLM024_BirkhoffNewtonSlopeAndPrimeBands.lean`.
   - **Dossier**: [`conjectures/03-number-theory/CONJ-501-r1_abel_plana_rkhs_prime_elimination_spectral_collapse.tex`](conjectures/03-number-theory/CONJ-501-r1_abel_plana_rkhs_prime_elimination_spectral_collapse.tex) (`sha256: 6916a3134e910d3c`)

10. **`CONJ-601-r2` — Doubly-Balanced Shifted-Support Vaaler-Immune Cone-Cover Bi-Width Non-Flatness & $\gamma \notin \mathbb{Q}$** (`9/12`, Zone B, **Cross-Provider** Sprint #42–#52; repairs refuted `CONJ-601-r1`)
    - **Lean 4 Backing**: `CLM027_FiveSixthsCancellationAndVandermonde.lean`.
    - **Dossier**: [`conjectures/03-number-theory/CONJ-601-r2_doubly_balanced_shifted_vaaler_cone_nonflatness.tex`](conjectures/03-number-theory/CONJ-601-r2_doubly_balanced_shifted_vaaler_cone_nonflatness.tex) (`sha256: 75d20efe1f2d66a7`)

11. **`CONJ-602` — Log-Free $\mathfrak{m}^2$-Slice Vaaler-Immune Cone-Cover Quadratic-Exponential Volume Preservation** (`9/12`, Zone B, **Cross-Provider** Sprint #40 #3)
    - **Lean 4 Backing**: `CLM027_FiveSixthsCancellationAndVandermonde.lean`.
    - **Dossier**: [`conjectures/03-number-theory/CONJ-602_logfree_m2_slice_vaaler_cone_quadratic_volume.tex`](conjectures/03-number-theory/CONJ-602_logfree_m2_slice_vaaler_cone_quadratic_volume.tex) (`sha256: 8ecb9463b08bc87e`)

12. **`CONJ-603-r2` — $\gamma$-Free Residual-Fiber Non-LLL Wavelet-Monoid Cover & Transverse Non-Flatness** (`8/12`, Zone B, **Cross-Provider** Sprint #43–#52; upgrades `CONJ-603-r1`)
    - **Lean 4 Backing**: `CLM031_HyperbolicFiberDecouplingAndFarkas.lean`.
    - **Dossier**: [`conjectures/03-number-theory/CONJ-603-r2_gamma_free_residual_fiber_wavelet_monoid_cover.tex`](conjectures/03-number-theory/CONJ-603-r2_gamma_free_residual_fiber_wavelet_monoid_cover.tex) (`sha256: e4b37f1c0301da7a`)

---

### Track 3: Convex & Discrete Geometry (2 Entries)

13. **`CONJ-201` — Sublinear Exponential Separation Between Zonoid Codimension Projection-Volume Monotonicity and DCT Collapse** (`10/12`, Zone B, Condorcet #1)
    - **Lean 4 Backing**: `ZonoidSubmodularityCore.lean`.
    - **Dossier**: [`conjectures/01-convex-geometry/CONJ-201_zonoid_projection_volume_vs_dct.pdf`](conjectures/01-convex-geometry/CONJ-201_zonoid_projection_volume_vs_dct.pdf) (`sha256: 7431f50e9c6f2b82`)

14. **`CONJ-101` — Dimension-Independent Sub-Bézout Separation for Zonoid Segment Log-Submodularity Constants** (`9/12`, Zone B; re-validated 2026-12-24 alongside `THM-P3U-1..3` and $K_{2,4}$ $R_5 = 16/15 > 49/48$)
    - **Lean 4 Backing**: `ZonoidSubmodularityCore.lean` + `ThmP3U_DiscreteZonotopeLogSub.lean`.
    - **Dossier**: [`conjectures/01-convex-geometry/CONJ-101_zonoid_segment_log_submodularity.pdf`](conjectures/01-convex-geometry/CONJ-101_zonoid_segment_log_submodularity.pdf) (`sha256: 59fc95c8c8df868e`)

---

### Track 4: Molecular Biology & Non-Equilibrium Biophysics (1 Entry)

15. **`CONJ-302-r1` — Thermodynamic–Topological Interpolating Hopfield Barrier for Non-Equilibrium Gene Regulation** (`10/12`, Zone B, Gate C unlocked, Gate D registered)
    - **Lean 4 Backing**: 5 full Gate-K `machine_verified` Core Lean 4.29.1 proofs (`CLM002`–`CLM006`, totaling 2,338 lines) covering Span-1 matroid necklace surgery, Walk-T leaf collapse, exact benchmark bounds ($Q_3$, $K_{3,3}$), Thomson–Dirichlet resistance energy, and the Theorem 13 cross-ULC bridge.
    - **Dossier**: [`conjectures/02-molecular-biology-biophysics/CONJ-302-r1_noneq_gene_regulation_hopfield_barrier.pdf`](conjectures/02-molecular-biology-biophysics/CONJ-302-r1_noneq_gene_regulation_hopfield_barrier.pdf) (`sha256: e4c9573943d39257`)

---

## Part II — Externally Resolved Conjecture (Moved Out of Active Open List)

- **`CONJ-941-r1` — Prime-Width Constant-Row $k$-Friezes & Real-Cyclotomic Norm-1 Thue Non-Existence ($\ell \ge 11$)** — **`PROVED_EXTERNALLY` (2026-12-24 22:35)**:
  - **Discovery & Resolution History**: Independently formulated on 2026-12-24 18:17 after Aletheia proved infinite families for $w \le 4$ (`THM-X2`) and complete elimination of all odd $w \ge 5$ and all composite odd $w+1$ (`THM-X3`). Later the same evening (22:35), comparison with an external proof (`Winter-2026-Part4.pdf`) confirmed the remaining prime-width case is completely solved via the Lehmer sequence identity $R_{2N} = R_N S_N$ and the Bilu–Hanrot–Voutier (2001) primitive prime divisor theorem (which forces $2N \le 30$, with small-index checks eliminating $N = 7, 13$).
  - **Preserved Assets**: Dossier moved to [`conjectures/resolved-externally/CONJ-941-r1_prime_width_kfrieze_cyclotomic_thue.tex`](conjectures/resolved-externally/CONJ-941-r1_prime_width_kfrieze_cyclotomic_thue.tex) (`sha256: 9eecccba3c3aec1f`); our independently proved obstruction theorems `THM-X1`–`THM-X4` remain kernel-verified in `ThmX1_X4_KFriezeObstruction.lean`.

---

## Part III — Highlighted Newly Proved Structural Theorems (Separated from Open Conjectures)

- **`THM-M70-6` (Unconditional 10-Line Herglotz–Pick Hyperbolicity of $\Psi_{4,\nu}$ for $\nu > -1$)**: Independently discovered by both isolated Red and Blue teams during Stage 2b debate, proving $\Psi_{4,\nu}(x) = \sum_{j=0}^3 (-1)^j J_{\nu+2j}(x)$ has exclusively real simple nonzero zeros for every $\nu > -1$, sharp at $\nu = -1$ ($\Psi_{4,-1}(x) = \frac{4(x^2-12)}{x^2} J_3(x)$) with certified complex zeros at $\nu = -2.5$. Core algebraic reduction, boundary factorization, pole simplicity, and imaginary-part sign opposition are formalized in `ThmM70_6_BesselHerglotzPick.lean`.
- **`THM-M70-1` (Excess-Mass Tail-Identity Invariance)**: Proved in `ThmM70_1_Rank2ExcessMass.lean` for all $s, b, c$ and all partitions of $s$.
- **`THM-P3U-1`–`THM-P3U-4` (2026-12-24 23:25 Discrete Lattice Zonotope Log-Submodularity Theorems)**:
  - `THM-P3U-1`: All-dimension finiteness $C_d^{\mathrm{zon,seg}} \le 2^{2d-2} c_d^{\mathrm{zon}} < 4^d / 2$ (contrasting with $C_d^{\mathrm{seg}} = +\infty$ for general lattice polytopes in $d \ge 4$).
  - `THM-P3U-2`: Exact 3D lattice zonotope constant $C_3^{\mathrm{zon,seg}} = 9 > 8$ (beating the continuous cube ceiling 8 via $b_1=(0,3,1), b_2=(-3,0,-1)$, matched by the 5-line AM-GM/pigeonhole proof $\min(X,Y,Z)-s \le 1/8$). Formalized in `ThmP3U_DiscreteZonotopeLogSub.lean`.
  - `THM-P3U-3`: Sharp hypercube law $C_d^{\mathrm{cube,seg}} = \Theta(4^d / d^3)$ with $d=4$ checkerboard limit $24 > 16 = 2^4$ (formalized in `ThmP3U_DiscreteZonotopeLogSub.lean`).
  - `THM-P3U-4`: Sharpened 3D full-polytope lower bound $C_3^{\mathrm{full}} \ge 225/32 = 7.03125 > 32/5$.
- **`THM-X1`–`THM-X4` ($k$-Frieze Classification Away from Prime $\ell \ge 11$)**: Lyness invariant & period-5 exclusion for $k \ge 2$, infinite families for $w \le 4$, and complete elimination of all odd $w \ge 5$ and all composite odd $w+1$ (`ThmX1_X4_KFriezeObstruction.lean`).
- **`PROP-65-1` & `CLM-024/027/031/033` (Euler $\gamma$ Structural Arithmetic & Obstruction Cores)**: Five Core Lean 4.29.1 modules in `EulerMotive/` proving profinite congruence-lattice stability, mutual exclusion, Birkhoff–Newton slope separation, $5/6$ cancellation, hyperbolic fiber syzygies, and Farey exclusion.
- **`CLM-002`–`CLM-006` (Biophysics Hopfield Barrier Structural Proofs)**: Five full Gate-K Core Lean 4.29.1 proofs (`BiophysicsHopfield/`, 2,338 lines).

---

## Part IV — Transparently Filtered Candidates & Lakatos Self-Refutations

To maintain strict anti-inflation discipline, the following candidates were **excluded** from the active Zone-B open archive and preserved transparently in `bundles/`:

- **`CONJ-701`** (`6/12`, Zone D `LOCAL_EXERCISE`, `CRF2_unscreened_quick_kill` via `OBJ-01`): Killed as an open conjecture because both isolated debate teams unconditionally proved it in 10 lines → promoted to `THM-M70-6`.
- **`CONJ-945`** (`3/12`, Zone D `STERILE_DROP`, `CRF2_unscreened_quick_kill` via `OBJ-01` in `christmas_2026_p3_upgrade_20261224.json`): Killed because Blue Team proved both $C_3^{\mathrm{zon,seg}}=9$ and $C_d^{\mathrm{cube,seg}}=\Theta(4^d/d^3)$ → promoted to `THM-P3U-2..3`; residual multi-generator question conservatively rescoped as Zone M `CONJ-945-r1` (`7/12`).
- **`CONJ-704`** (`7/12`, Zone M `WORKING_HYPOTHESIS`, blocked by `OBJ-09`): General connected matroid Hurwitz cone ($30.1\times$ gap between $1.992^\circ$ observed and $60^\circ$ boundary, plus direct-sum counterexample $M_2(4,1200,1239)\oplus U_{1,2}$ keeping $1.424125^\circ$ complex root).
- **`CONJ-942-r1` / `CONJ-943`** (Zone M / Zone D in Christmas 2026 SUMaC bundle) & **`CONJ-931`** (Zone D in Wave 66 Euler bundle): Filtered out during Stage 2b witness-beats-rhetoric adjudication (`CONJ-943` explicitly refuted by Blue Team at $m=72$: $R_E = 125044/6241 = 20.03589 > 20$).
- **`CONJ-601-r1`, `CONJ-801`, `CONJ-901`, `CONJ-912`** (Refuted / retired during Euler-$\gamma$ Sprints #41–#48): All explicitly refuted by unconditional obstruction theorems (`THM-M41-2`, Opus diameter conservation, `THM-M44-1`, and tri-provider `THM-M48-3/4` zero-integral kernel collapse).
- **`CONJ-202`** (`9/12`, blocked by `OBJ-15` in `pure_math_zonoid_upgrade_20261127.json`) & **`CONJ-301-r1`** (blocked by `OBJ-22` pending full-text comparison against Jie Gu *PRE* 2026 `arXiv:2606.05498`): Held out until blocking objections close.
