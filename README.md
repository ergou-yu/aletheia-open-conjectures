# Aletheia Open Conjectures & Core Lean 4 Formalizations

> **Curated Open Mathematical Conjectures, Kernel-Checked Core Lean 4.29.1 Structural Theorems, Formal `Prop` Specifications, and Cryptographically Audited Discovery Evidence**
>
> **精选开放数学猜想、Core Lean 4.29.1 机器验证结构定理、形式化命题规格与可复现审计档案库**

[![Lean 4.29.1](https://img.shields.io/badge/Lean-v4.29.1%20Core--Only-blue)](formal/lean/lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-Zero%20Dependencies-brightgreen)](formal/lean/lakefile.toml)
[![Sorry Count](https://img.shields.io/badge/sorry%20%2F%20custom%20axioms-0-brightgreen)](verification/verify_repo_integrity.py)
[![Epistemic Status](https://img.shields.io/badge/Open%20Conjectures-15%20Active%20(Unproved)-orange)](GOVERNANCE.md)

📖 **深度讲解文档（中文）**：[Aletheia 发现这些数学猜想的完整过程与机制解析](docs/ALETHEIA_DISCOVERY_PROCESS.zh-CN.md)

---

## Epistemic & Verification Boundary / 认识论与核验边界声明

This repository strictly separates **machine-verified theorems**, **open mathematical conjectures**, and **externally resolved or self-refuted candidates**:

1. **Lean 4.29.1 Formalizations (`formal/lean/`)**: All **16 Lean modules** (15 kernel-verified theorem modules + 1 type-checked `OpenConjectureStatements.lean` specification module) compile under **Core Lean 4.29.1 only** (`Init` / `Lean` tactics, **zero Mathlib**, **zero Batteries**, **zero `sorry`**, **zero `native_decide`**, **standard axioms only**). Every `theorem` inside `formal/lean/` is **machine-verified** for its exact formal statement — **never** a claim that the associated open conjecture itself has been proved.
2. **Active Open Conjectures (`conjectures/01..04/`)**: All **15 curated, non-superseded Zone-B (`SERIOUS_CONJECTURE`) entries** are **unproved open mathematical conjectures** (`machine_verified = False`, `release_eligible = False`). Every entry passed scoped literature screening (Gate C), high-precision computational stress-testing, Lakatos self-refutation filtering, and isolated adversarial Red/Blue debate with zero open blocking objections.
3. **Externally Resolved Conjectures (`conjectures/resolved-externally/`)**: **`CONJ-941-r1`** (Prime-Width Constant-Row $k$-Friezes & Real-Cyclotomic Norm-1 Thue Non-Existence) was independently discovered on 2026-12-24 18:17 and **resolved externally later the same day** (2026-12-24 22:35) via Lehmer sequences ($R_{2N} = R_N S_N$) and the Bilu–Hanrot–Voutier (2001) primitive prime divisor theorem. In strict accordance with anti-inflation discipline, it has been **moved out of Active Open Conjectures** while retaining its dossier and our kernel-verified Lean 4.29.1 obstruction theorems (`THM-X1`–`THM-X4`).
4. **Proved Structural Theorems & Self-Refutations (`CATALOG.md`, `bundles/`)**: Newly proved structural theorems discovered during probing or Red/Blue debate — notably **`THM-M70-6`** (a 10-line unconditional Herglotz–Pick proof of hyperbolicity for $\Psi_{4,\nu}$ when $\nu > -1$, which killed `CONJ-701`), **`THM-P3U-1`–`THM-P3U-4`** (exact 3D lattice zonotope constant $C_3^{\mathrm{zon,seg}} = 9 > 8$ and hypercube scaling $C_d^{\mathrm{cube,seg}} = \Theta(4^d/d^3)$), **`THM-X1`–`THM-X4`**, **`PROP-65-1`**, **`CLM-024/027/031/033`**, and **`CLM-002`–`CLM-006`** — are strictly separated from open conjectures and documented alongside all Lakatos self-refutations.

---

## 1. Active Curated Open Conjectures (15 Zero-Blocker Zone-B Entries)

### 1.1 Flagship Multi-Domain Open Conjectures (11 Entries Across 4 Disciplines)

| ID | Domain | Conjecture (EN / 中文) | Rubric & Status | Dossier | Backing Lean 4 Module(s) |
|---|---|---|---|---|---|
| **`CONJ-702`** | Combinatorics & Matroids | Rank-2 Matroid Ehrhart $h^*$-Polynomial Excess-Mass Classification & $s=5$ Isolated Real-Rooted Island<br>秩 2 拟阵 Ehrhart $h^*$ 多项式余质量分类与 $s=5$ 孤立实根岛猜想 | `10/12` Zone B (`0` blockers, Condorcet #1; post-Fu Sep 2026) | [TeX](conjectures/04-combinatorics-matroid-theory/CONJ-702_rank2_matroid_ehrhart_hstar_excess_mass_island.tex) | [`ThmM70_1`](formal/lean/AletheiaConjectures/MatroidEhrhart/ThmM70_1_Rank2ExcessMass.lean), [`ThmM70_6`](formal/lean/AletheiaConjectures/MatroidEhrhart/ThmM70_6_BesselHerglotzPick.lean), [`Spec`](formal/lean/AletheiaConjectures/OpenConjectureStatements.lean) |
| **`CONJ-703`** | Combinatorics & Special Functions | Rank-2 Matroid $h^*$-Polynomial Bessel Extremal Complex-Root Cone ($\theta_2^* = 1.9920467178^\circ$) & Hurwitz Stability<br>秩 2 拟阵 $h^*$ 多项式 Bessel 极值复根张角锥与 Hurwitz 稳定性猜想 | `9/12` Zone B (`0` blockers, Condorcet #2; $\kappa_1 < 0$ verified to $b=10^6$) | [TeX](conjectures/04-combinatorics-matroid-theory/CONJ-703_rank2_matroid_hstar_bessel_root_cone_hurwitz.tex) | [`ThmM70_1`](formal/lean/AletheiaConjectures/MatroidEhrhart/ThmM70_1_Rank2ExcessMass.lean), [`ThmM70_6`](formal/lean/AletheiaConjectures/MatroidEhrhart/ThmM70_6_BesselHerglotzPick.lean) |
| **`CONJ-303-r1`** | Combinatorics & Graph Theory | Non-Equilibrium Cross-ULC & Unicyclic Fiber Bijection for Directed Spanning-Tree Polynomials<br>有向生成树多项式的非平衡交叉超对数凹性与单圈纤维双射猜想 | Zone B (`0` blockers; reduction bridge Theorem 13 kernel-verified) | [PDF](conjectures/04-combinatorics-matroid-theory/CONJ-303-r1_directed_spanning_tree_cross_ulc_bijection.pdf) · [TeX](conjectures/04-combinatorics-matroid-theory/CONJ-303-r1_directed_spanning_tree_cross_ulc_bijection.tex) | [`CLM006`](formal/lean/AletheiaConjectures/BiophysicsHopfield/CLM006_Theorem13_CrossULCBridge.lean) |
| **`CONJ-403-r1`** | Number Theory & Special Functions | Zero Irrationality-Measure Barrier for All Finite-Order Non-Fuchsian Confluent Meijer-$G$ & CMF Approximations to $\gamma$<br>全有限阶非 Fuchsian 汇合 Meijer-$G$ 与 CMF 逼近欧拉常数零无理率障碍猜想 | `10/12` Zone B (`0` blockers, **Cross-Provider** Condorcet #1) | [TeX](conjectures/03-number-theory/CONJ-403-r1_non_fuchsian_meijerG_cmf_euler_gamma_barrier.tex) | [`CLM024`](formal/lean/AletheiaConjectures/EulerMotive/CLM024_BirkhoffNewtonSlopeAndPrimeBands.lean) |
| **`CONJ-932`** | Number Theory & Arakelov Geometry | Uniform Adelic Decoupling of the Euler Irregular Motive $(\delta, g(1))$ on Congruence Lattices $\Gamma_m$<br>欧拉不规则动机 $(\delta, g(1))$ 在同余格 $\Gamma_m$ 上的一致阿代尔解耦猜想 | `9/12` Zone B (`0` blockers, Wave 66 Condorcet #1; $m=1 \iff \delta\notin\mathbb{Q}, \mu(\delta)=2$) | [TeX](conjectures/03-number-theory/CONJ-932_euler_irregular_motive_adelic_decoupling.tex) | [`Prop65_1`](formal/lean/AletheiaConjectures/EulerMotive/Prop65_1_CongruenceLattice.lean) |
| **`CONJ-930`** | Number Theory & $p$-Adic Lattices | Sharp Borel–Cantelli Profinite Spectral Flatness of Euler $p$-Adic Congruence Lattices $\Gamma_m$<br>欧拉 $p$-进同余格 $\Gamma_m$ 的尖锐 Borel–Cantelli 射影有限谱平坦性猜想 | `8/12` Zone B (`0` blockers, Wave 66 Condorcet #2; 995 exact lattices verified) | [TeX](conjectures/03-number-theory/CONJ-930_euler_padic_congruence_lattice_spectral_flatness.tex) | [`Prop65_1`](formal/lean/AletheiaConjectures/EulerMotive/Prop65_1_CongruenceLattice.lean), [`Spec`](formal/lean/AletheiaConjectures/OpenConjectureStatements.lean) |
| **`CONJ-911`** | Number Theory & Diophantine Approx. | 1D Positive Hyperbolic-Fiber Real-$S$ Decoupling & Unconstrained Integer-$D$ Conjecture for $\gamma$<br>第 10 领域一维正双曲纤维实 $S$ 解耦与无约束整数 $D$ 猜想 | `9/12` Zone B (`0` blockers, **Cross-Provider** Sprint #45–#52 Condorcet #1; subsumes `CONJ-910`) | [TeX](conjectures/03-number-theory/CONJ-911_hyperbolic_fiber_real_S_decoupling_unconstrained_D.tex) | [`CLM031`](formal/lean/AletheiaConjectures/EulerMotive/CLM031_HyperbolicFiberDecouplingAndFarkas.lean), [`CLM033`](formal/lean/AletheiaConjectures/EulerMotive/CLM033_FareyExclusionAndPeelingCascade.lean) |
| **`CONJ-502-r3`** | Number Theory & Convex Analysis | Doubly-Balanced Shifted Log-Free Markov–Lukács Single-Crossing Cone Exact $L^1$ Capacity Preservation<br>双重平衡移位无对数 Markov–Lukács 单穿越锥精确 $L^1$ 容量保持猜想 | `9/12` Zone B (`0` blockers, **Cross-Provider**; 105-digit SDP verified) | [TeX](conjectures/03-number-theory/CONJ-502-r3_doubly_balanced_markov_lukacs_cone_capacity.tex) | [`CLM027`](formal/lean/AletheiaConjectures/EulerMotive/CLM027_FiveSixthsCancellationAndVandermonde.lean) |
| **`CONJ-201`** | Convex Geometry | Sublinear Exponential Separation Between Zonoid Codimension Projection-Volume Monotonicity and DCT Collapse<br>环面体余维投影体积单调性与 DCT 崩塌的次线性指数分离 | `10/12` Zone B (`0` blockers, Condorcet #1) | [PDF](conjectures/01-convex-geometry/CONJ-201_zonoid_projection_volume_vs_dct.pdf) · [TeX](conjectures/01-convex-geometry/CONJ-201_zonoid_projection_volume_vs_dct.tex) | [`ZonoidCore`](formal/lean/AletheiaConjectures/ConvexGeometry/ZonoidSubmodularityCore.lean) |
| **`CONJ-101`** | Convex & Discrete Geometry | Dimension-Independent Sub-Bézout Separation for Zonoid Segment Log-Submodularity Constants<br>环面体线段对数次模常数的次 Bézout 维数无关分离 | `9/12` Zone B (`0` blockers; re-validated 2026-12-24 with $K_{2,4}$ $16/15$ & `THM-P3U-1..3`) | [PDF](conjectures/01-convex-geometry/CONJ-101_zonoid_segment_log_submodularity.pdf) · [TeX](conjectures/01-convex-geometry/CONJ-101_zonoid_segment_log_submodularity.tex) | [`ZonoidCore`](formal/lean/AletheiaConjectures/ConvexGeometry/ZonoidSubmodularityCore.lean), [`ThmP3U`](formal/lean/AletheiaConjectures/ConvexGeometry/ThmP3U_DiscreteZonotopeLogSub.lean) |
| **`CONJ-302-r1`** | Molecular Biology & Biophysics | Thermodynamic–Topological Interpolating Hopfield Barrier for Non-Equilibrium Gene Regulation<br>非平衡基因调控的热力学-拓扑插值 Hopfield 势垒猜想 | `10/12` Zone B (`0` blockers; 5 Gate-K Lean proofs, 2,338 lines) | [PDF](conjectures/02-molecular-biology-biophysics/CONJ-302-r1_noneq_gene_regulation_hopfield_barrier.pdf) · [TeX](conjectures/02-molecular-biology-biophysics/CONJ-302-r1_noneq_gene_regulation_hopfield_barrier.tex) | [`CLM002`](formal/lean/AletheiaConjectures/BiophysicsHopfield/CLM002_Theorem1_Span1NecklaceSurgery.lean)–[`CLM006`](formal/lean/AletheiaConjectures/BiophysicsHopfield/CLM006_Theorem13_CrossULCBridge.lean) |

### 1.2 Companion Euler-$\gamma$ Active Zone-B Open Conjectures (4 Entries from Sprints #39–#52)

| ID | Conjecture (EN / 中文) | Rubric & Status | Dossier | Backing Lean 4 |
|---|---|---|---|---|
| **`CONJ-501-r1`** | Abel–Plana $L^2$ RKHS Full-Prime-Elimination Spectral Collapse Exact $\Theta(\pi(M)/M)$ Rate (sharpens `CONJ-401-r1`)<br>Abel–Plana $L^2$ RKHS 全素数消去谱塌缩精确 $\Theta(\pi(M)/M)$ 速率猜想 | `9/12` Zone B (`0` blockers, **Cross-Provider** Sprint #39 #2) | [TeX](conjectures/03-number-theory/CONJ-501-r1_abel_plana_rkhs_prime_elimination_spectral_collapse.tex) | [`CLM024`](formal/lean/AletheiaConjectures/EulerMotive/CLM024_BirkhoffNewtonSlopeAndPrimeBands.lean) |
| **`CONJ-601-r2`** | Doubly-Balanced Shifted-Support Vaaler-Immune Cone-Cover Bi-Width Non-Flatness & $\gamma \notin \mathbb{Q}$ (upgrades refuted `CONJ-601-r1`)<br>双重平衡移位支撑 Vaaler 免疫锥盖双宽度非平坦性与欧拉常数无理性猜想 | `9/12` Zone B (`0` blockers, **Cross-Provider** Sprint #42–#52) | [TeX](conjectures/03-number-theory/CONJ-601-r2_doubly_balanced_shifted_vaaler_cone_nonflatness.tex) | [`CLM027`](formal/lean/AletheiaConjectures/EulerMotive/CLM027_FiveSixthsCancellationAndVandermonde.lean) |
| **`CONJ-602`** | Log-Free $\mathfrak{m}^2$-Slice Vaaler-Immune Cone-Cover Quadratic-Exponential Volume Preservation<br>无对数 $\mathfrak{m}^2$ 切片 Vaaler 免疫锥盖二次指数体积保持猜想 | `9/12` Zone B (`0` blockers, **Cross-Provider** Sprint #40 #3) | [TeX](conjectures/03-number-theory/CONJ-602_logfree_m2_slice_vaaler_cone_quadratic_volume.tex) | [`CLM027`](formal/lean/AletheiaConjectures/EulerMotive/CLM027_FiveSixthsCancellationAndVandermonde.lean) |
| **`CONJ-603-r2`** | $\gamma$-Free Residual-Fiber Non-LLL Wavelet-Monoid Cover & Transverse Non-Flatness (upgrades `CONJ-603-r1`)<br>无 $\gamma$ 残差纤维非 LLL 小波幺半群覆盖与横截非平坦性猜想 | `8/12` Zone B (`0` blockers, **Cross-Provider** Sprint #43–#52) | [TeX](conjectures/03-number-theory/CONJ-603-r2_gamma_free_residual_fiber_wavelet_monoid_cover.tex) | [`CLM031`](formal/lean/AletheiaConjectures/EulerMotive/CLM031_HyperbolicFiberDecouplingAndFarkas.lean) |

### 1.3 Externally Resolved Conjecture (Moved Out of Open List)

| ID | Conjecture | Resolution & Preserved Assets | Dossier | Backing Lean 4 |
|---|---|---|---|---|
| **`CONJ-941-r1`** | Prime-Width Constant-Row $k$-Friezes & Real-Cyclotomic Norm-1 Thue Non-Existence ($\ell \ge 11$)<br>素数宽度常行 $k$-行列式装饰带数阵与实分圆范数-$1$ Thue 一致无解猜想 | **`PROVED_EXTERNALLY` (2026-12-24 22:35)**: Proved via Lehmer sequence identity $R_{2N}=R_N S_N$ and Bilu–Hanrot–Voutier (2001) primitive prime divisor theorem (forcing $2N \le 30$, small-index table eliminating $N=7,13$). Moved out of Active Open Conjectures; our independently proved obstruction theorems `THM-X1`–`THM-X4` remain kernel-verified in Lean 4. | [TeX](conjectures/resolved-externally/CONJ-941-r1_prime_width_kfrieze_cyclotomic_thue.tex) | [`ThmX1_X4`](formal/lean/AletheiaConjectures/CyclotomicFriezes/ThmX1_X4_KFriezeObstruction.lean), [`Spec`](formal/lean/AletheiaConjectures/OpenConjectureStatements.lean) |

See [CATALOG.md](CATALOG.md) for full mathematical statements, newly proved structural theorems, and transparently recorded Lakatos self-refutations.

---

## 2. Kernel-Verified Core Lean 4.29.1 Formalizations (`formal/lean/`)

All **16 modules** compile cleanly via `lake build` with **Core Lean 4.29.1 only** (no Mathlib or Batteries download required; builds in seconds), **zero `sorry`**, **zero custom `axiom`**, **zero `native_decide`**, and **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound` — or empty axiom set):

| Module | Proved Core Theorems / Formal Specs | Supports |
|---|---|---|
| `MatroidEhrhart/ThmM70_6_BesselHerglotzPick.lean` | `thm_m70_6_algebraic_reduction`, `thm_m70_6_boundary_nu_neg1`, `thm_m70_6_pole_simplicity`, `thm_m70_6_herglotz_pick_sign_opposition` | `THM-M70-6`, `CONJ-702`, `CONJ-703` |
| `MatroidEhrhart/ThmM70_1_Rank2ExcessMass.lean` | `hstarCut_eq_zero_of_gt`, `thm_m70_1_excess_mass_tail_invariance`, `thm_m70_1_s4_all_five_partitions_identical_tail`, `thm_m70_1_s5_all_seven_partitions_identical_tail` | `THM-M70-1`, `CONJ-702`, `CONJ-703` |
| `CyclotomicFriezes/ThmX1_X4_KFriezeObstruction.lean` | `thm_x1_lyness_invariant`, `thm_x1_period5_exclusion`, `thm_x2_width3_pell_family`, `thm_x2_width4_fibonacci_pell_family`, `thm_x3_V_odd_multiple_dvd`, `thm_x3_W_composite_composition`, `conj941_no_local_obstruction_prime_gt3` | `THM-X1..X4`, resolved `CONJ-941-r1` |
| `EulerMotive/Prop65_1_CongruenceLattice.lean` | `gm_profinite_stability`, `gm_mod_p_stability`, `gamma_lattice_basis_and_det`, `gamma_lattice_nesting`, `gamma_lattice_refinement_index`, `prop_65_1_mutual_exclusion` | `PROP-65-1`, `CONJ-930`, `CONJ-932` |
| `EulerMotive/CLM024_BirkhoffNewtonSlopeAndPrimeBands.lean` | `s38_logfree_prime_bands_lcm_clearing_and_slope` (Core-only port; Birkhoff–Newton slope & prime-band LCM clearing) | `CONJ-403-r1`, `CONJ-501-r1` |
| `EulerMotive/CLM027_FiveSixthsCancellationAndVandermonde.lean` | `claim_027_five_sixths_cancellation_and_vandermonde` (5/6 cancellation & Vandermonde divisibility core) | `CONJ-502-r3`, `CONJ-601-r2`, `CONJ-602` |
| `EulerMotive/CLM031_HyperbolicFiberDecouplingAndFarkas.lean` | `claim_031_hyperbolic_syzygy_positive_closure_farkas_and_rayleigh` (hyperbolic fiber syzygy, Farkas & Rayleigh bounds) | `CONJ-911`, `CONJ-603-r2` |
| `EulerMotive/CLM033_FareyExclusionAndPeelingCascade.lean` | `claim_033_farey_exclusion_tridiagonal_kernel_and_peeling_cascade` (Farey exclusion & peeling cascade) | `CONJ-911` |
| `ConvexGeometry/ZonoidSubmodularityCore.lean` | `cauchy_binet_2x2`, `cauchy_schwarz_int`, `sl2_shear_preserves_det`, `sl3_shear_preserves_det`, `zonotope_2d_log_submodularity_sharp`, `zonotope_2d_box_attains_equality`, `zonotope_3d_rhombic_dodecahedron_ratio` | `THM-U1..U2`, `CONJ-101`, `CONJ-201` |
| `ConvexGeometry/ThmP3U_DiscreteZonotopeLogSub.lean` | `thm_p3u_2_min_cross_minus_dot_le_eighth`, `thm_p3u_2_cube_cross_bound` ($C_3^{\mathrm{cube,seg}}\le 9$), `thm_p3u_2_cube_witness_beats_8` ($9 > 8$), `thm_p3u_3_d4_checkerboard_limit_24` ($24 > 16$) | `THM-P3U-2..3`, `CONJ-101`, `CONJ-945-r1` |
| `BiophysicsHopfield/CLM002_Theorem1_Span1NecklaceSurgery.lean` | `theorem1_span1_matroid_surgery_and_tanh_bound` (299 lines, Gate-K verified) | `CONJ-302-r1` |
| `BiophysicsHopfield/CLM003_Theorem8_WalkTLeafCollapse.lean` | `theorem8_walkt_leaf_collapse_and_2tanh_bound` (768 lines, Gate-K verified) | `CONJ-302-r1` |
| `BiophysicsHopfield/CLM004_BenchmarkNetworksExactBounds.lean` | `conj302_benchmark_networks_exact_atomic_bounds` (323 lines, Gate-K verified) | `CONJ-302-r1` |
| `BiophysicsHopfield/CLM005_Theorem9_ThomsonDirichletQn.lean` | `clm005_theorem9_thomson_dirichlet_qn` (527 lines, Gate-K verified) | `CONJ-302-r1` |
| `BiophysicsHopfield/CLM006_Theorem13_CrossULCBridge.lean` | `clm006_theorem13_cross_ulc_bridge` (421 lines, Gate-K verified) | `CONJ-302-r1`, `CONJ-303-r1` |
| `OpenConjectureStatements.lean` | Type-checked `Prop` specs (`CONJ_702_ExcessMass5Island_Statement`, `CONJ_930_EulerCongruenceLatticeFlatness_Statement`, `CONJ_941_r1_PrimeWidthKFrieze_Statement`) + `spec_sanity_check` | Formal Specs (0 `sorry`, 0 `axiom`) |

---

## 3. Quick Start: Verify Everything Locally / 一键本地复现与验证

### 3.1 Build & Kernel-Verify All 16 Lean 4.29.1 Modules
```bash
cd formal/lean
lake build
```
*(No Mathlib cache needed; builds from scratch in ~15–60 seconds with `leanprover/lean4:v4.29.1`.)*

### 3.2 Run Full Cryptographic, Axiom & Hygiene Audit
```bash
python verification/verify_repo_integrity.py
```
This checks:
- 100% of `.sha256` sidecars across `conjectures/` and `bundles/`
- Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `Mathlib`, or `Batteries` imports across `formal/lean/`
- `lake build` + Lean kernel `#print axioms` audit on all **23 flagship formalized theorems**
- Privacy/credential hygiene scan across all text files

### 3.3 Run Reproducible Mathematical Witnesses (Python)
```bash
python verification/verify_cyclotomic_kfrieze_conj941.py
python verification/verify_euler_congruence_lattice_conj930_932.py
python verification/verify_matroid_bessel_frontier.py   # requires sympy, mpmath
python verification/verify_discrete_zonotope_p3u.py
```

---

## 4. Repository Layout

```text
.
├── README.md                                  # Bilingual overview & master verification tables
├── CATALOG.md                                 # Full catalog: 15 open conjectures, 1 resolved, proved theorems & self-refutations
├── GOVERNANCE.md                              # Aletheia epistemic boundaries & anti-inflation audit contract
├── CITATION.cff                               # Machine-readable citation metadata
├── LICENSE                                    # MIT (code/Lean) + CC-BY-4.0 (conjecture dossiers & docs)
├── docs/
│   └── ALETHEIA_DISCOVERY_PROCESS.zh-CN.md    # Deep Chinese walkthrough of how Aletheia discovered these conjectures
├── formal/lean/                               # Unified Core Lean 4.29.1 project (16 modules, 23 audited theorems, 0 sorry)
├── conjectures/                               # 15 active Zone-B dossiers + 1 externally resolved dossier (.tex/.pdf + .sha256)
├── bundles/                                   # 7 cryptographically audited JSON discovery portfolios + CLI audits
├── verification/                              # 4 standalone Python witness scripts + repository integrity auditor
└── .github/workflows/                         # Automated CI for Lean 4.29.1 build, checksums & witnesses
```
