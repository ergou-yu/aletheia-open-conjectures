# Aletheia Open Conjectures & Core Lean 4 Formalizations

> **Curated Open Mathematical Conjectures, Kernel-Checked Core Lean 4.29.1 Structural Theorems, and Cryptographically Audited Discovery Evidence**
>
> **精选开放数学猜想、Core Lean 4.29.1 机器验证结构定理与可复现审计档案库**

[![Lean 4.29.1](https://img.shields.io/badge/Lean-v4.29.1%20Core--Only-blue)](formal/lean/lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-Zero%20Dependencies-brightgreen)](formal/lean/lakefile.toml)
[![Sorry Count](https://img.shields.io/badge/sorry%20%2F%20custom%20axioms-0-brightgreen)](verification/verify_repo_integrity.py)
[![Epistemic Status](https://img.shields.io/badge/Open%20Conjectures-Unproved%20(Honest%20Boundary)-orange)](GOVERNANCE.md)

---

## Epistemic & Verification Boundary / 认识论与核验边界声明

This repository strictly separates **machine-verified theorems** from **open mathematical conjectures**:

1. **Lean 4.29.1 Formalizations (`formal/lean/`)**: All **10 Lean modules** (5 newly formalized multi-domain core modules + 5 Gate-K verified non-equilibrium biophysics/combinatorics proofs) compile under **Core Lean 4.29.1 only** (`Init` / `Lean` tactics, **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, **standard axioms only**). Every theorem inside `formal/lean/` is **machine-verified** for its exact formal statement — **never** a claim that the associated open conjecture itself has been proved.
2. **Open Conjectures (`conjectures/`)**: All **11 curated Zone-B (`SERIOUS_CONJECTURE`) entries** are **unproved open mathematical conjectures** (`machine_verified = False`, `release_eligible = False`). They passed literature screening (Gate C), high-precision computational stress-testing, Lakatos self-refutation filtering, and isolated adversarial Red/Blue debate with zero blocking objections.
3. **Proved Structural Theorems & Self-Refutations (`CATALOG.md`, `bundles/`)**: Newly proved structural theorems discovered during stress-testing or debate — notably **`THM-M70-6`** (a 10-line unconditional Herglotz–Pick proof of hyperbolicity for the alternating Bessel sum $\Psi_{4,\nu}$ when $\nu > -1$, which killed `CONJ-701` as an open conjecture) and **`THM-X1`–`THM-X4`** — are **strictly separated** from open conjectures and documented alongside all Lakatos self-refutations.

---

## 1. Curated Flagship Open Conjectures (11 Active Zone-B Entries)

| ID | Domain | Conjecture (EN / 中文) | Rubric & Status | Dossier | Backing Lean 4 Module(s) |
|---|---|---|---|---|---|
| **`CONJ-702`** | Combinatorics & Matroids | Rank-2 Matroid Ehrhart $h^*$-Polynomial Excess-Mass Classification & $s=5$ Isolated Real-Rooted Island<br>秩 2 拟阵 Ehrhart $h^*$ 多项式余质量分类与 $s=5$ 孤立实根岛猜想 | `10/12` Zone B (`0` blockers, Condorcet #1; post-Fu Sept 2026) | [TeX](conjectures/04-combinatorics-matroid-theory/CONJ-702_rank2_matroid_ehrhart_hstar_excess_mass_island.tex) | [`ThmM70_1`](formal/lean/AletheiaConjectures/MatroidEhrhart/ThmM70_1_Rank2ExcessMass.lean), [`ThmM70_6`](formal/lean/AletheiaConjectures/MatroidEhrhart/ThmM70_6_BesselHerglotzPick.lean) |
| **`CONJ-703`** | Combinatorics & Special Functions | Rank-2 Matroid $h^*$-Polynomial Bessel Extremal Complex-Root Cone ($\theta_2^* = 1.9920467178^\circ$) & Hurwitz Stability<br>秩 2 拟阵 $h^*$ 多项式 Bessel 极值复根张角锥与 Hurwitz 稳定性猜想 | `9/12` Zone B (`0` blockers, Condorcet #2; $\kappa_1 < 0$ verified to $b=10^6$) | [TeX](conjectures/04-combinatorics-matroid-theory/CONJ-703_rank2_matroid_hstar_bessel_root_cone_hurwitz.tex) | [`ThmM70_1`](formal/lean/AletheiaConjectures/MatroidEhrhart/ThmM70_1_Rank2ExcessMass.lean), [`ThmM70_6`](formal/lean/AletheiaConjectures/MatroidEhrhart/ThmM70_6_BesselHerglotzPick.lean) |
| **`CONJ-303-r1`** | Combinatorics & Graph Theory | Non-Equilibrium Cross-ULC & Unicyclic Fiber Bijection for Directed Spanning-Tree Polynomials<br>有向生成树多项式的非平衡交叉超对数凹性与单圈纤维双射猜想 | Zone B (`0` blockers; reduction bridge Theorem 13 kernel-verified) | [PDF](conjectures/04-combinatorics-matroid-theory/CONJ-303-r1_directed_spanning_tree_cross_ulc_bijection.pdf) · [TeX](conjectures/04-combinatorics-matroid-theory/CONJ-303-r1_directed_spanning_tree_cross_ulc_bijection.tex) | [`CLM006`](formal/lean/AletheiaConjectures/BiophysicsHopfield/CLM006_Theorem13_CrossULCBridge.lean) |
| **`CONJ-941-r1`** | Number Theory & Combinatorics | Prime-Width Constant-Row $k$-Friezes & Real-Cyclotomic Norm-1 Thue Non-Existence ($\ell \ge 11$)<br>素数宽度常行 $k$-行列式装饰带数阵与实分圆范数-$1$ Thue 一致无解猜想 | `10/12` Zone B (`0` blockers; all odd $w\ge 5$ & composite $w+1$ proved) | [TeX](conjectures/03-number-theory/CONJ-941-r1_prime_width_kfrieze_cyclotomic_thue.tex) | [`ThmX1_X4`](formal/lean/AletheiaConjectures/CyclotomicFriezes/ThmX1_X4_KFriezeObstruction.lean) |
| **`CONJ-932`** | Number Theory & Arakelov Geometry | Uniform Adelic Decoupling of the Euler Irregular Motive $(\delta, g(1))$ on Congruence Lattices $\Gamma_m$<br>欧拉不规则动机 $(\delta, g(1))$ 在同余格 $\Gamma_m$ 上的一致阿代尔解耦猜想 | `9/12` Zone B (`0` blockers, Condorcet #1; $m=1 \iff \delta\notin\mathbb{Q}, \mu(\delta)=2$) | [TeX](conjectures/03-number-theory/CONJ-932_euler_irregular_motive_adelic_decoupling.tex) | [`Prop65_1`](formal/lean/AletheiaConjectures/EulerMotive/Prop65_1_CongruenceLattice.lean) |
| **`CONJ-930`** | Number Theory & $p$-Adic Lattices | Sharp Borel–Cantelli Profinite Spectral Flatness of Euler $p$-Adic Congruence Lattices $\Gamma_m$<br>欧拉 $p$-进同余格 $\Gamma_m$ 的尖锐 Borel–Cantelli 射影有限谱平坦性猜想 | `8/12` Zone B (`0` blockers, Condorcet #2; 995 lattices verified) | [TeX](conjectures/03-number-theory/CONJ-930_euler_padic_congruence_lattice_spectral_flatness.tex) | [`Prop65_1`](formal/lean/AletheiaConjectures/EulerMotive/Prop65_1_CongruenceLattice.lean) |
| **`CONJ-403-r1`** | Number Theory & Special Functions | Zero Irrationality-Measure Barrier for All Finite-Order Non-Fuchsian Confluent Meijer-$G$ & CMF Approximations to $\gamma$<br>全有限阶非 Fuchsian 汇合 Meijer-$G$ 与 CMF 逼近欧拉常数零无理率障碍猜想 | `10/12` Zone B (`0` blockers, Cross-Provider Condorcet #1) | [TeX](conjectures/03-number-theory/CONJ-403-r1_non_fuchsian_meijerG_cmf_euler_gamma_barrier.tex) | — (analytic Meijer-$G$ frontier) |
| **`CONJ-502-r3`** | Number Theory & Convex Analysis | Doubly-Balanced Shifted Log-Free Markov–Lukács Single-Crossing Cone Exact $L^1$ Capacity Preservation<br>双重平衡移位无对数 Markov–Lukács 单穿越锥精确 $L^1$ 容量保持猜想 | `9/12` Zone B (`0` blockers; 105-digit SDP verified) | [TeX](conjectures/03-number-theory/CONJ-502-r3_doubly_balanced_markov_lukacs_cone_capacity.tex) | — (convex SDP frontier) |
| **`CONJ-201`** | Convex Geometry | Sublinear Exponential Separation Between Zonoid Codimension Projection-Volume Monotonicity and DCT Collapse<br>环面体余维投影体积单调性与 DCT 崩塌的次线性指数分离 | `10/12` Zone B (`0` blockers) | [PDF](conjectures/01-convex-geometry/CONJ-201_zonoid_projection_volume_vs_dct.pdf) · [TeX](conjectures/01-convex-geometry/CONJ-201_zonoid_projection_volume_vs_dct.tex) | [`ZonoidCore`](formal/lean/AletheiaConjectures/ConvexGeometry/ZonoidSubmodularityCore.lean) |
| **`CONJ-101`** | Convex Geometry | Dimension-Independent Sub-Bézout Separation for Zonoid Segment Log-Submodularity Constants<br>环面体线段对数次模常数的次 Bézout 维数无关分离 | `9/12` Zone B (`0` blockers) | [PDF](conjectures/01-convex-geometry/CONJ-101_zonoid_segment_log_submodularity.pdf) · [TeX](conjectures/01-convex-geometry/CONJ-101_zonoid_segment_log_submodularity.tex) | [`ZonoidCore`](formal/lean/AletheiaConjectures/ConvexGeometry/ZonoidSubmodularityCore.lean) |
| **`CONJ-302-r1`** | Molecular Biology & Biophysics | Thermodynamic–Topological Interpolating Hopfield Barrier for Non-Equilibrium Gene Regulation<br>非平衡基因调控的热力学-拓扑插值 Hopfield 势垒猜想 | `10/12` Zone B (`0` blockers; 5 supporting Lean 4 theorems verified) | [PDF](conjectures/02-molecular-biology-biophysics/CONJ-302-r1_noneq_gene_regulation_hopfield_barrier.pdf) · [TeX](conjectures/02-molecular-biology-biophysics/CONJ-302-r1_noneq_gene_regulation_hopfield_barrier.tex) | [`CLM002`](formal/lean/AletheiaConjectures/BiophysicsHopfield/CLM002_Theorem1_Span1NecklaceSurgery.lean)–[`CLM006`](formal/lean/AletheiaConjectures/BiophysicsHopfield/CLM006_Theorem13_CrossULCBridge.lean) |

See [CATALOG.md](CATALOG.md) for detailed mathematical summaries, newly proved structural theorems, and transparently recorded Lakatos self-refutations.

---

## 2. Kernel-Verified Core Lean 4.29.1 Formalizations (`formal/lean/`)

Every module below compiles cleanly via `lake build` with **Lean 4.29.1 Core only** (no Mathlib download required; builds in seconds), **zero `sorry`**, and **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` — or empty axiom set):

| Module | Proved Core Theorems | Supports |
|---|---|---|
| `MatroidEhrhart/ThmM70_6_BesselHerglotzPick.lean` | `thm_m70_6_algebraic_reduction`, `thm_m70_6_boundary_nu_neg1`, `thm_m70_6_pole_simplicity`, `thm_m70_6_herglotz_pick_sign_opposition` | `THM-M70-6`, `CONJ-702`, `CONJ-703` |
| `MatroidEhrhart/ThmM70_1_Rank2ExcessMass.lean` | `hstarCut_eq_zero_of_gt`, `thm_m70_1_excess_mass_tail_invariance`, `thm_m70_1_s4_all_five_partitions_identical_tail`, `thm_m70_1_s5_all_seven_partitions_identical_tail` | `THM-M70-1`, `CONJ-702`, `CONJ-703` |
| `CyclotomicFriezes/ThmX1_X4_KFriezeObstruction.lean` | `thm_x1_lyness_invariant`, `thm_x1_period5_exclusion`, `thm_x2_width3_pell_family`, `thm_x2_width3_pell_branch2`, `thm_x2_width4_fibonacci_pell_family`, `thm_x4_width3_period2_triangular`, `thm_x3_V_doubling`, `thm_x3_V_odd_multiple_dvd`, `thm_x3_W_composite_composition`, `conj941_no_local_obstruction_prime_gt3` | `THM-X1..X4`, `CONJ-941-r1` |
| `EulerMotive/Prop65_1_CongruenceLattice.lean` | `gm_profinite_stability`, `gm_mod_p_stability`, `gamma_lattice_basis_and_det`, `gamma_lattice_nesting`, `gamma_lattice_refinement_index`, `prop_65_1_mutual_exclusion` | `PROP-65-1`, `CONJ-930`, `CONJ-932` |
| `ConvexGeometry/ZonoidSubmodularityCore.lean` | `cauchy_binet_2x2`, `cauchy_schwarz_int`, `sl2_shear_preserves_det`, `sl3_shear_preserves_det`, `zonotope_2d_log_submodularity_sharp`, `zonotope_2d_box_attains_equality`, `zonotope_3d_rhombic_dodecahedron_ratio` | `THM-U1..U2`, `CONJ-101`, `CONJ-201` |
| `BiophysicsHopfield/CLM002_Theorem1_Span1NecklaceSurgery.lean` | `theorem1_span1_matroid_surgery_and_tanh_bound` (299 lines, Gate-K verified) | `CONJ-302-r1` |
| `BiophysicsHopfield/CLM003_Theorem8_WalkTLeafCollapse.lean` | `theorem8_walkt_leaf_collapse_and_2tanh_bound` (768 lines, Gate-K verified) | `CONJ-302-r1` |
| `BiophysicsHopfield/CLM004_BenchmarkNetworksExactBounds.lean` | `conj302_benchmark_networks_exact_atomic_bounds` (323 lines, Gate-K verified) | `CONJ-302-r1` |
| `BiophysicsHopfield/CLM005_Theorem9_ThomsonDirichletQn.lean` | `clm005_theorem9_thomson_dirichlet_qn` (527 lines, Gate-K verified) | `CONJ-302-r1` |
| `BiophysicsHopfield/CLM006_Theorem13_CrossULCBridge.lean` | `clm006_theorem13_cross_ulc_bridge` (421 lines, Gate-K verified) | `CONJ-302-r1`, `CONJ-303-r1` |

---

## 3. Quick Start: Verify Everything Locally / 一键本地复现与验证

### 3.1 Build & Kernel-Verify All 10 Lean 4.29.1 Modules
```bash
cd formal/lean
lake build
```
*(No Mathlib cache needed; builds from scratch in ~10–60 seconds with `leanprover/lean4:v4.29.1`.)*

### 3.2 Run Full Cryptographic, Axiom & Hygiene Audit
```bash
python verification/verify_repo_integrity.py
```
This checks:
- 100% of `.sha256` sidecars across `conjectures/` and `bundles/`
- Zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `Mathlib` imports across `formal/lean/`
- `lake build` + Lean kernel `#print axioms` audit on all 14 flagship formalized theorems
- Privacy/credential hygiene scan across all text files

### 3.3 Run Reproducible Mathematical Witnesses (Python)
```bash
python verification/verify_cyclotomic_kfrieze_conj941.py
python verification/verify_euler_congruence_lattice_conj930_932.py
python verification/verify_matroid_bessel_frontier.py   # requires sympy, mpmath
```

---

## 4. Repository Layout

```text
.
├── README.md                 # Bilingual overview & master verification tables
├── CATALOG.md                # Full catalog of conjectures, proved theorems & self-refutations
├── GOVERNANCE.md             # Aletheia epistemic boundaries & anti-inflation audit contract
├── CITATION.cff              # Machine-readable citation metadata
├── LICENSE                   # MIT (code/Lean) + CC-BY-4.0 (conjecture dossiers)
├── formal/lean/              # Unified Core Lean 4.29.1 project (10 modules, 0 sorry)
├── conjectures/              # 11 curated Zone-B conjecture dossiers (.tex/.pdf + .sha256)
├── bundles/                  # 5 cryptographically audited JSON discovery portfolios + CLI audits
├── verification/             # Self-contained Python witness scripts & repo integrity auditor
└── .github/workflows/        # Automated CI for Lean 4.29.1 build & checksum verification
```
