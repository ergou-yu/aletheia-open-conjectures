# Complete Catalog: Open Conjectures, Proved Structural Theorems & Self-Refutations

This catalog maintains a strict boundary between:
1. **Part I**: Active Zone-B Open Conjectures (`machine_verified = False`, `release_eligible = False`),
2. **Part II**: Newly Proved Structural Theorems (including Lean 4.29.1 kernel-verified cores), and
3. **Part III**: Lakatos Self-Refutations & Transparently Filtered Candidates (never presented as active open conjectures).

---

## Part I — Curated Active Zone-B Open Conjectures (11 Entries, 0 Blockers)

### Track 1: Combinatorics, Matroid Theory & Special Functions

1. **`CONJ-702` — Rank-2 Matroid Ehrhart $h^*$-Polynomial Excess-Mass Classification & $s=5$ Isolated Real-Rooted Island** (`10/12`, Zone B, Condorcet #1)
   - **Frontier Anchor**: Directly follows Houshan Fu (Sep 2026, `arXiv:2609.37439`), who proved real-rootedness for 3-class rank-2 matroids $M_2(a, b, c)$ with $a \le 3$ and disproved Ferroni's conjecture at $M_2(4, 561, 600)$.
   - **Statement**: For any rank-2 paving matroid $M_2(a_1, \dots, a_{m-2}, b, c)$ ($a_1 \le \dots \le a_{m-2} \le b \le c$), real-rootedness of $h^*(M; z)$ is governed by the **excess mass** $s(M) = \sum_{i=1}^{m-2} a_i$ (not $\min a_i$): $s \in \{1, 2, 3, 5\}$ are unconditionally real-rooted for all $m \ge 3$ and all partitions of $s$, whereas $s = 4$ and all $s \ge 6$ admit non-real-rooted examples.
   - **Proved vs Open Split**: $m = 3, s \le 3$ is proved by Fu (2026); the $b \to \infty$ cliff limit for $s = 5$ is unconditionally proved by our `THM-M70-6`; the open content is $(s = 5, m \ge 3) \cup (s \in \{2, 3\}, m \ge 4)$ across finite-$b$, sub-cliff, proportional, and $m \ge 4$ head-perturbation regimes.
   - **Lean 4 Backing**: `ThmM70_1_Rank2ExcessMass.lean` (exact partition-invariance of all tail coefficients $k > s$, including all 5 partitions of $s=4$ and all 7 partitions of $s=5$) + `ThmM70_6_BesselHerglotzPick.lean`.
   - **Dossier**: [`conjectures/04-combinatorics-matroid-theory/CONJ-702_rank2_matroid_ehrhart_hstar_excess_mass_island.tex`](conjectures/04-combinatorics-matroid-theory/CONJ-702_rank2_matroid_ehrhart_hstar_excess_mass_island.tex) (`sha256: 519342c7848ce9df`)

2. **`CONJ-703` — Rank-2 Matroid $h^*$-Polynomial Bessel Extremal Complex-Root Cone & Hurwitz Stability** (`9/12`, Zone B, Condorcet #2)
   - **Statement**: Every root $z$ of $h^*(M; z)$ for any rank-2 matroid $M$ lies strictly inside the acute negative-real-axis sector $|\arg(-z)| < \theta_2^* = 1.9920467178^\circ$, where $\theta_2^* = 2\arg(x^*)$ is achieved uniquely in the sliding-window Bessel limit at $(K=3, \nu=37)$ ($s=4, c-b=39$, $x^* = 45.29666794216481 + 0.7875114889210293i$). Consequently, every rank-2 matroid $h^*$-polynomial is strictly Hurwitz stable.
   - **Evidence**: Exhaustive 45-digit sweep over $K = 3..35$; exact $O(1/b)$ asymptotic angle slope $\kappa_1(35) = -608.6595\,\mathrm{deg}\cdot b < 0$ verified up to $b = 10^6$ (`1.99143800 deg < 1.99204672 deg`), confirming strict approach from below.
   - **Dossier**: [`conjectures/04-combinatorics-matroid-theory/CONJ-703_rank2_matroid_hstar_bessel_root_cone_hurwitz.tex`](conjectures/04-combinatorics-matroid-theory/CONJ-703_rank2_matroid_hstar_bessel_root_cone_hurwitz.tex) (`sha256: 61205f33d7260caa`)

3. **`CONJ-303-r1` — Non-Equilibrium Cross-ULC & Unicyclic Fiber Bijection for Directed Spanning-Tree Polynomials** (Zone B)
   - **Statement**: Structural ultra-log-concavity and unicyclic fiber bijection conjecture for directed spanning-tree polynomials of non-equilibrium Markov graphs, tightly coupled to `CONJ-302-r1` via the exact reduction theorem `CLM-006` (`Theorem 13`).
   - **Lean 4 Backing**: `CLM006_Theorem13_CrossULCBridge.lean` (421 lines, Gate-K kernel-verified Core Lean 4.29.1).
   - **Dossier**: [`conjectures/04-combinatorics-matroid-theory/CONJ-303-r1_directed_spanning_tree_cross_ulc_bijection.pdf`](conjectures/04-combinatorics-matroid-theory/CONJ-303-r1_directed_spanning_tree_cross_ulc_bijection.pdf) (`sha256: 5a00ef91fdc4eaca`)

---

### Track 2: Number Theory & Diophantine Approximation

4. **`CONJ-941-r1` — Prime-Width Constant-Row $k$-Friezes & Real-Cyclotomic Norm-1 Thue Non-Existence** (`10/12`, Zone B)
   - **Statement**: For every odd prime $\ell \ge 11$ (width $w = \ell - 1 \ge 10$), there exists no constant-row positive integer $k$-frieze $(1, u_1, \dots, u_w, 1)$ ($u_r^2 - u_{r-1}u_{r+1} = k \ge 1$). Equivalently, the maximal real-cyclotomic norm-1 Thue equation $\operatorname{Nm}_{\mathbb{Q}(\cos(2\pi/\ell))/\mathbb{Q}}(p + 2\cos(2\pi/\ell)\,q) = 1$ has no coprime positive integer solution $(p, q)$ in the positivity window $2\cos(\pi/\ell) < p/q < 2$.
   - **Proved vs Open Split**: Widths $w = 1, 2, 3, 4$ have infinite families (`THM-X2`); **100% of odd $w \ge 5$** and **100% of composite odd $w + 1$** have 0 solutions (`THM-X3`); $w = 6$ ($\ell = 7$) has 0 solutions by Baulin (1960). Unbounded unit rank $r = (\ell - 3)/2 \to \infty$ blocks uniform Baker–Matveev bounds, while `W_n(2,1) = 1` and `|W_n(1,1)| = 1` rule out local congruence obstructions.
   - **Lean 4 Backing**: `ThmX1_X4_KFriezeObstruction.lean` (proves Lyness invariant, period-5 exclusion for $k \ge 2$, Pell/Fibonacci-Pell infinite families, width-3 period-2 triangular family, Chebyshev composite-odd divisibility `W_d ∣ W_{r(2d+1)+d}`, and zero-local-obstruction unit identities).
   - **Dossier**: [`conjectures/03-number-theory/CONJ-941-r1_prime_width_kfrieze_cyclotomic_thue.tex`](conjectures/03-number-theory/CONJ-941-r1_prime_width_kfrieze_cyclotomic_thue.tex) (`sha256: 9eecccba3c3aec1f`)

5. **`CONJ-932` — Uniform Adelic Decoupling of the Euler Irregular Motive $(\delta, g(1))$ on Congruence Lattices $\Gamma_m$** (`9/12`, Zone B, Condorcet #1)
   - **Statement**: Quantitative uniform adelic decoupling conjecture pairing the real irregular period $\delta = e E_1(1)$ and the profinite $p$-adic Euler series $g_p(1) = \sum_{k=0}^\infty (-1)^k k! \in \mathbb{Z}_p$ on the congruence lattices $\Gamma_m = \{(B, A) \in \mathbb{Z}^2 : m! \mid (A - G_m B)\}$. At $m = 1$, it specializes to $\delta \notin \mathbb{Q}$ with irrationality measure $\mu(\delta) = 2$; for general $m$, it strengthens Roth's theorem by a factor of $m!$ with a sharp phase transition at $\varepsilon = 0$.
   - **Lean 4 Backing**: `Prop65_1_CongruenceLattice.lean`.
   - **Dossier**: [`conjectures/03-number-theory/CONJ-932_euler_irregular_motive_adelic_decoupling.tex`](conjectures/03-number-theory/CONJ-932_euler_irregular_motive_adelic_decoupling.tex) (`sha256: 94ee452ae002a640`)

6. **`CONJ-930` — Sharp Borel–Cantelli Profinite Spectral Flatness of Euler $p$-Adic Congruence Lattices $\Gamma_m$** (`8/12`, Zone B, Condorcet #2)
   - **Statement**: Sharp Borel–Cantelli spectral flatness conjecture for the successive minima $\lambda_1(\Gamma_m)$ of $\Gamma_m$, asserting concentration around the exact Haar exponent $1/2$ ($\log \lambda_1(\Gamma_m) / \log(m!) \to 1/2$), exponentially sharper than the 37-year $\frac{\ln 2}{2} m$ Padé barrier; verified across 995 exact lattices ($m = 6..1000$, zero LLL).
   - **Lean 4 Backing**: `Prop65_1_CongruenceLattice.lean`.
   - **Dossier**: [`conjectures/03-number-theory/CONJ-930_euler_padic_congruence_lattice_spectral_flatness.tex`](conjectures/03-number-theory/CONJ-930_euler_padic_congruence_lattice_spectral_flatness.tex) (`sha256: 81bb5a4b29ab08ce`)

7. **`CONJ-403-r1` — Zero Irrationality-Measure Barrier for All Finite-Order Non-Fuchsian Confluent Meijer-$G$ & CMF Approximations to $\gamma$** (`10/12`, Zone B, Cross-Provider Condorcet #1)
   - **Dossier**: [`conjectures/03-number-theory/CONJ-403-r1_non_fuchsian_meijerG_cmf_euler_gamma_barrier.tex`](conjectures/03-number-theory/CONJ-403-r1_non_fuchsian_meijerG_cmf_euler_gamma_barrier.tex) (`sha256: a94b71e5644bcce0`)

8. **`CONJ-502-r3` — Doubly-Balanced Shifted Log-Free Markov–Lukács Single-Crossing Cone Exact $L^1$ Capacity Preservation** (`9/12`, Zone B)
   - **Dossier**: [`conjectures/03-number-theory/CONJ-502-r3_doubly_balanced_markov_lukacs_cone_capacity.tex`](conjectures/03-number-theory/CONJ-502-r3_doubly_balanced_markov_lukacs_cone_capacity.tex) (`sha256: e9d4a3e31b6b615d`)

---

### Track 3: Convex Geometry

9. **`CONJ-201` — Sublinear Exponential Separation Between Zonoid Codimension Projection-Volume Monotonicity and DCT Collapse** (`10/12`, Zone B)
   - **Lean 4 Backing**: `ZonoidSubmodularityCore.lean`.
   - **Dossier**: [`conjectures/01-convex-geometry/CONJ-201_zonoid_projection_volume_vs_dct.pdf`](conjectures/01-convex-geometry/CONJ-201_zonoid_projection_volume_vs_dct.pdf) (`sha256: 7431f50e9c6f2b82`)

10. **`CONJ-101` — Dimension-Independent Sub-Bézout Separation for Zonoid Segment Log-Submodularity Constants** (`9/12`, Zone B)
    - **Lean 4 Backing**: `ZonoidSubmodularityCore.lean`.
    - **Dossier**: [`conjectures/01-convex-geometry/CONJ-101_zonoid_segment_log_submodularity.pdf`](conjectures/01-convex-geometry/CONJ-101_zonoid_segment_log_submodularity.pdf) (`sha256: 59fc95c8c8df868e`)

---

### Track 4: Molecular Biology & Non-Equilibrium Biophysics

11. **`CONJ-302-r1` — Thermodynamic–Topological Interpolating Hopfield Barrier for Non-Equilibrium Gene Regulation** (`10/12`, Zone B, Gate C unlocked, Gate D registered)
    - **Lean 4 Backing**: 5 full Gate-K `machine_verified` Core Lean 4.29.1 proofs (`CLM002`–`CLM006`, totaling 2,338 lines) covering Span-1 matroid necklace surgery, Walk-T leaf collapse, exact benchmark bounds ($Q_3$, $K_{3,3}$), Thomson–Dirichlet resistance energy, and the Theorem 13 cross-ULC bridge.
    - **Dossier**: [`conjectures/02-molecular-biology-biophysics/CONJ-302-r1_noneq_gene_regulation_hopfield_barrier.pdf`](conjectures/02-molecular-biology-biophysics/CONJ-302-r1_noneq_gene_regulation_hopfield_barrier.pdf) (`sha256: e4c9573943d39257`)

---

## Part II — Highlighted Newly Proved Structural Theorems (Separated from Open Conjectures)

- **`THM-M70-6` (Unconditional 10-Line Herglotz–Pick Hyperbolicity of $\Psi_{4,\nu}$ for $\nu > -1$)**: Independently discovered by both isolated Red and Blue teams during Stage 2b debate, proving $\Psi_{4,\nu}(x) = \sum_{j=0}^3 (-1)^j J_{\nu+2j}(x)$ has exclusively real simple nonzero zeros for every $\nu > -1$, sharp at $\nu = -1$ ($\Psi_{4,-1}(x) = \frac{4(x^2-12)}{x^2} J_3(x)$) with certified complex zeros at $\nu = -2.5$. Core algebraic reduction, boundary factorization, pole simplicity, and imaginary-part sign opposition are formalized in `ThmM70_6_BesselHerglotzPick.lean`.
- **`THM-M70-1` (Excess-Mass Tail-Identity Invariance)**: Proved in `ThmM70_1_Rank2ExcessMass.lean` for all $s, b, c$ and all partitions of $s$.
- **`THM-X1`–`THM-X4` ($k$-Frieze Classification Away from Prime $\ell \ge 11$)**: Lyness invariant & period-5 exclusion for $k \ge 2$, infinite families for $w \le 4$, and complete elimination of all odd $w \ge 5$ and all composite odd $w+1$ (algebraic core proved in `ThmX1_X4_KFriezeObstruction.lean`).
- **`PROP-65-1` (No-Go Obstruction for 1D Borel $e^{-t}$-Weighted Arakelov Bundles on $\Gamma_m$)**: Proves $O(\sqrt{N})$ Archimedean ceiling vs $m!$ congruence-lattice mutual exclusion (`Prop65_1_CongruenceLattice.lean`).
- **`CLM-002`–`CLM-006` (Biophysics Hopfield Barrier Structural Proofs)**: Five full Core Lean 4.29.1 proofs (`formal/lean/AletheiaConjectures/BiophysicsHopfield/`).

---

## Part III — Transparently Filtered Candidates & Lakatos Self-Refutations

To maintain strict anti-inflation discipline, the following candidates were **excluded** from the active Zone-B archive and preserved transparently in `bundles/`:

- **`CONJ-701`** (`6/12`, Zone D `LOCAL_EXERCISE`, `CRF2_unscreened_quick_kill` via `OBJ-01`): Killed as an open conjecture because both isolated debate teams unconditionally proved it in 10 lines → promoted to `THM-M70-6`.
- **`CONJ-704`** (`7/12`, Zone M `WORKING_HYPOTHESIS`, blocked by `OBJ-09`): General connected matroid Hurwitz cone ($30.1\times$ gap between $1.992^\circ$ observed and $60^\circ$ boundary, zero connected $\operatorname{rank}\ge 3, \operatorname{corank}\ge 3$ non-real-rooted witness, plus direct-sum counterexample $M_2(4,1200,1239)\oplus U_{1,2}$ keeping $1.424125^\circ$ complex root).
- **`CONJ-942-r1` / `CONJ-943`** (Zone M / Zone D in Christmas 2026 SUMAC bundle) & **`CONJ-931`** (Zone D in Wave 66 Euler bundle): Filtered out during Stage 2b witness-beats-rhetoric adjudication.
- **`CONJ-301-r1`** (Zone B pending full-text comparison against Jie Gu *PRE* 2026 `arXiv:2606.05498` under `OBJ-22`): Held out of this release until literature clearance is finalized.
