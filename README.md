# `primorial-lean` — Formal Lean 4 Proofs for Arithmetic Unit Tori, Clifford–Hopf Lensing & Open-Core Computational Surfaces

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](./LICENSE)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-v4.37.1-purple.svg)](./lean-toolchain)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.37.1-indigo.svg)](./lakefile.toml)
[![Axioms: Standard Only](https://img.shields.io/badge/Kernel_Axioms-Standard_Only_(0_sorry)-emerald.svg)](./scripts/verify_axioms.lean)

**`primorial-lean`** is the public, machine-checked **Lean 4 + Mathlib4** formalization repository from [**Primorial Systems**](https://primorialsystems.com). Every theorem and proposition in this repository compiles with **zero `sorry`s**, **zero `axiom` declarations**, **zero `native_decide` (`Lean.ofReduceBool`) compiler-trust shortcuts**, and **zero Mathlib linter warnings** (`weak.linter.mathlibStandardSet = true`).

It provides 1-to-1 formal verification across three public open-science tracks:

1. **Schepis & Phillips (2026) (`CRG-01 × CDTN-01`):** *Arithmetic Unit Tori, Clifford–Hopf Lensing, and Physical Wave-Cavity Realizations Across Twin-Prime Conductors* (`ALG-1` through `ALG-6`).
2. **Open-Core Computational Surfaces (*Communications I–IX* & [`surfaceos`](https://github.com/primorial-systems/surfaceos)):** Pairwise-coprime prime-lattice addressing, Diophantine octave comma hierarchies, `PrimorialRingSSM` Chinese Remainder Theorem horizons, 2D Kirchhoff/Dirichlet-to-Neumann (`Λ_σ`) Schur elimination, exact non-asymptotic contrastive reciprocity gradients, curvature-tamed Dark-Trap dynamics, planar `12V-24E` `108°` topological 3-coloring / Miura-ori flat-foldability, and open/closed-box First-Law thermodynamic compliance ($\mathrm{COP}_{\mathrm{total}} < 1$).
3. **Tabula Store-Entailed Conversational Soundness ([`tabula`](https://github.com/primorial-systems/tabula), `Apache-2.0`):** Store-relative epistemic soundness across all spoken assertion layers (`audit_assertion_sound_entails_store`), closed-world negation prohibition and silent-graph countermodel (`no_unearned_no`, `closed_world_negation_countermodel`), epistemic separation of store soundness from external source infallibility (`store_fallibility_separation`), prime-divisor Hasse taxonomic GCD-LCA & zero sibling bleed (`distinct_primes_lca_and_zero_sibling_bleed`), and Dark-Trap absorbing-state drive temperature (`dark_trap_absorbing_zero_vs_linear_floor`).

---

## Quickstart & Reproducible Verification

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.1` from [`lean-toolchain`](./lean-toolchain)):

```bash
# 1. Fetch precompiled Mathlib4 v4.37.1 cache (~9,200 .olean artifacts)
lake exe cache get

# 2. Verify all proof modules and referee certificates in Lean's pure kernel
lake build

# 3. Audit kernel axioms (verifies only [propext, Classical.choice, Quot.sound])
lake env lean scripts/verify_axioms.lean

# 4. Run repository hygiene, zero-sorry, and public IP-boundary checks
python3 -m unittest discover -s tests -v
```

---

## Track 1 — Referee Lookup Table: *Schepis & Phillips (2026)* (`CRG-01 × CDTN-01`)

Entry point: [`PrimorialLean/Papers/SchepisPhillips2026.lean`](./PrimorialLean/Papers/SchepisPhillips2026.lean) (`schepis_phillips_2026_complete_certificate`).

| Manuscript Item | Mathematical Statement Formalized | Lean 4 Module & Declaration(s) |
| :--- | :--- | :--- |
| **Theorem 2.1**<br/>(`ALG-2`) | CRT unit torus $U_{pq} \simeq^\times U_p \times U_q$; Kronecker–Ramanujan Gram factorization $G_{pq} = (pI - J)\otimes(qI - J)$; exact tensor divisor spectrum $\{1, p, q, pq\}$; trace $((p-1)(q-1))^2 = 14{,}400$ at $h=143$ & linear-order null falsification | `PrimorialLean.UnitTori`:<br/>`unitTorusCRTEquiv`, `ramanujan_kronecker_factorization`, `kronecker_ramanujan_divisor_eigenvalues`, `kronecker_ramanujan_trace`, `crg01_trace_and_linear_null_falsification` |
| **Proposition 2.2**<br/>(`ALG-2`) | Semiprime modular zero-divisor folding in $\mathbb{Z}/pq\mathbb{Z}$: unit disjointness, $(p-1)+(q-1)$ non-zero non-units, and $2(p-1)(q-1)$ ordered zero-divisor pairs ($44$ at $h=143$) | `PrimorialLean.UnitTori`:<br/>`zero_divisor_disjoint_units`, `semiprime_zero_divisor_folding_counts` |
| **Proposition 2.3**<br/>(`ALG-2`) | `108-Lattice` 5-layer score $S_{108}(n)$ universal mod-$24$ periodicity, exact $9$-shell prime confinement ($p \ge 2$), dynamic phase-gear period $\operatorname{lcm}(24,108,13)=2808$, and conductor-$143$ lift $30{,}888$ | `PrimorialLean.PrimeLattice`:<br/>`S108_periodic_24`, `S108_prime_mem_nine_shells`, `lattice108_fiber_lcm_laws`, `lattice108_dynamic_and_crg01_periodicity` |
| **Theorem 3.1**<br/>(`ALG-3`) | Twin-prime midpoint $f = p+1 \in U_{p(p+2)}$ nontrivial unit involution ($f^2 \equiv 1$, $f \not\equiv \pm 1$) and universal unit-quantum Airy–Talbot diagonal barrier $\mathcal{B}_{\mathrm{diag}} = 480/203$ across all twin-prime conductors | `PrimorialLean.PrimeLattice`:<br/>`twin_midpoint_sq_mod`, `twin_midpoint_nontrivial_involution`, `universal_twin_unit_quantum_barrier` |
| **Theorem 4.1**<br/>(`ALG-4`) | Complete $16$-subgroup lattice of $U_{35} \cong C_4 \times C_6$; $C_4$-wall surjectivity criterion ($4 \mid |H|$, $6$ surjective subgroups); 24-port `CDTN-01` perimeter subset masks `0xFFFFFF`, `0xA95A95`, `0x909264`, `0x801060` vs. single-wall collapse $\ker\pi_5 \mapsto$ `0x03F000` | `PrimorialLean.UnitTori`:<br/>`u35_boundary_port_bijection`, `u35_subgroup_and_boundary_mask_theorem` |
| **Proposition 4.2**<br/>(`ALG-4`) | $U_{143}/K \cong C_5$ sector quotient ($\ker = 24$, $5$ fibres of size $24$) and $108^\circ$ $\mathbb{F}_{11}$ golden clock orbit $[1,3,2,5,4,1]$ under $g = 8$ | `PrimorialLean.UnitTori`:<br/>`golden_clock_mod11_and_c5_quotient` |
| **Theorem 5.1**<br/>(`ALG-1`) | Hurwitz–icosian ring tower $Q_8 \subset 2T \subset 2I$ ($8 \subset 24 \subset 120$) and exact $6$-to-$1$ division-free $\mathbb{Z}[\varphi]$ Hopf projection onto Euclid's $20$-vertex, $30$-edge, $3$-regular $108^\circ$ pentagonal dodecahedron ($\cos 108^\circ = (1-\varphi)/2$) | `PrimorialLean.CliffordHopf`:<br/>`hopf_108deg_pentagonal_dodecahedron` |
| **Theorem 5.2**<br/>(`ALG-1`) | Universal ($\forall n \ge 1$) $24/96$ figure-eight $\mathcal{B}_3$ worldline Fibonacci dilatation ($F_{8n+1}$ on all $24$ vertices of $2T$ vs. $F_{8n-1}$ on all $96$ vertices of $2I \setminus 2T$) and Thurston trichotomy (parabolic $1$ vs. $1-n+2n^2$; elliptic period $6$) | `PrimorialLean.CliffordHopf`:<br/>`universal_600cell_fibonacci_dilatation`, `thurston_trichotomy_parabolic_and_elliptic_foils` |
| **Theorem 5.3**<br/>(`ALG-1`) | Riley figure-eight knot Wirtinger representation in $\mathrm{SL}(2,\mathbb{Z}[\omega])$, closed transitive $12$-coset action of $[\mathrm{PSL}(2,\mathbb{Z}[\omega]) : \Gamma_{4_1}] = 12$, and chiral Hurwitz $\mathrm{SO}(4)$ order $|(2T\times 2T)/\{\pm(1,1)\}| = 24 \times 12 = 288 = T(P_3)\varphi(P_3)/3$ | `PrimorialLean.CliffordHopf`:<br/>`riley_figure_eight_wirtinger`, `bianchi_index12_and_hurwitz_order288` |
| **Theorem 6.1**<br/>(`ALG-5`, `ALG-6`) | Gauss quadratic-reciprocity skew-symmetry of $Q_3$ ($p \equiv 3 \pmod 4$) Legendre couplings ($L_{Q_3}^\mathsf{T} = -L_{Q_3}$ vs. symmetric $Q_1$), unconditional Cayley scattering passivity $\|S u\|_2 \le \|u\|_2$, and closed-box First-Law $\mathrm{COP}_{\mathrm{total}} < 1$ | `PrimorialLean.ComputationalSurfaces`:<br/>`legendre_q3_skew_symmetry`, `legendre_q1_symmetry_foil`, `skew_gyrator_cayley_passivity`, `closed_box_first_law_and_subunity_cop` |

---

## Track 2 — Referee & SDK Lookup Table: *Communications I–IX* & `surfaceos` (`Apache-2.0`)

Entry point: [`PrimorialLean/Papers/CommunicationsI_IX.lean`](./PrimorialLean/Papers/CommunicationsI_IX.lean) (`communications_I_IX_open_core_certificate`).

| Open-Core Area / `surfaceos` Layer | Theorem Formalized | Lean 4 Module & Declaration(s) |
| :--- | :--- | :--- |
| **Prime-Lattice Addressing & `PrimorialRingSSM`**<br/>(*Comms. I, V*) | Subharmonic overtone freedom ($mq \ne np$ for $0 < m < p$); unique two-prime log addressability; Diophantine comma chain $1 < \frac{225}{224} < \frac{81}{80} < \frac{64}{63} < \frac{256}{243}$; $41$-float state $\to 30{,}030$ CRT horizon | `PrimorialLean.PrimeLattice`:<br/>`coprime_subharmonic_freedom`, `prime_pow_mul_injective`, `diophantine_comma_hierarchy`, `twist_and_totient_invariants` |
| **`DtNSchurLayer2D`**<br/>(*Comm. VIII*) | Kirchhoff Laplacian symmetry, zero-row-sum conservation, Dirichlet bond-energy identity, bond-disorder PSD invariance, strict SPD under positive nodal shunts, exact interior Schur elimination $\Lambda_\sigma = L_{BB} - L_{BI} L_{II}^{-1} L_{BI}^\mathsf{T}$, and Tellegen boundary-to-bulk power identity | `PrimorialLean.ComputationalSurfaces`:<br/>`kirchhoff_symmetric`, `kirchhoff_zero_row_sum`, `kirchhoff_dirichlet_energy_identity`, `kirchhoff_bond_disorder_psd`, `kirchhoff_strict_spd_of_pos_shunt`, `schur_dtn_elimination`, `tellegen_dtn_bulk_energy_identity` |
| **`ReciprocalWaveLayer2D`**<br/>(*Comm. VIII*) | Exact non-asymptotic finite-$\beta$ contrastive polarization gradient $\frac{|\bar{\psi}_{\mathrm{free}}+\beta\psi_{\mathrm{echo}}|^2 - |\bar{\psi}_{\mathrm{free}}-\beta\psi_{\mathrm{echo}}|^2}{4\beta} = \operatorname{Re}(\psi_{\mathrm{free}}\psi_{\mathrm{echo}})$ (zero $O(\beta^2)$ error) and $U(1)$ phase invariance | `PrimorialLean.ComputationalSurfaces`:<br/>`contrastive_nudge_polarization_exact`, `contrastive_gradient_phase_invariance` |
| **`DarkTrapOptimizer`**<br/>(*Comm. VIII*) | Curvature-tamed funnel contraction $\mathbb{E}[\Delta V] < 0$ vs. untamed degenerate quintic gradient-descent repulsion $\Delta V > 0$ | `PrimorialLean.ComputationalSurfaces`:<br/>`dark_trap_tamed_funnel_negative_drift`, `quintic_counterexample_positive_repulsion`, `cdtn01_funnel_vs_quintic_benchmarks` |
| **`Chiral108GraphLayer` & Miura-ori Kinematics**<br/>(*Comms. III, VIII, IX*) | `12V-24E` planar `CDTN-01` cell $4$-regularity, Euler characteristic $F = 14$, proper $3$-coloring, and degree-$4$ Maekawa $|M - V| = 2$ flat-foldability | `PrimorialLean.ComputationalSurfaces`:<br/>`cdtn01_planar_3coloring_and_maekawa_certificate` |
| **Thermodynamics & Sub-Threshold Active Shunts**<br/>(*Comms. II, VII, VIII*) | Clamped sub-threshold active loss compensation ($\eta \le 0.994 < 1 \implies \gamma_{\mathrm{eff}} > 0$) vs. unclamped $\eta > 1$ instability, and open/closed-box First-Law calorimetry ($\mathrm{COP}_{\mathrm{total}} < 1$) | `PrimorialLean.ComputationalSurfaces`:<br/>`subthreshold_super_q_positive_shunt`, `unclamped_gain_negative_shunt_instability`, `closed_box_first_law_and_subunity_cop` |

---

## Track 3 — Epistemic Soundness & Algebraic Taxonomy: `tabula` (`Apache-2.0`)

Entry point: [`PrimorialLean/TabulaSoundness.lean`](./PrimorialLean/TabulaSoundness.lean) (`tabula_soundness_complete_certificate`).

| `tabula` Module & Paper Section | Theorem Formalized | Lean 4 Module & Declaration(s) |
| :--- | :--- | :--- |
| **Store-Entailed Conversational Soundness**<br/>(`soundness.ts`, `observer-paper.md` §3.7) | Every spoken assertion accepted as sound by `auditAnswer` is semantically entailed by `StoreEntails` across `memorized`, `definition`, `posEdge` (with verified `is-a` inheritance), `hedgedEdge`, `negEdge`, `composed`, Popperian `conjecture`, `rewrite`, `vocabStatus`, and `structural` layers; ungrounded Markov creative assertions are unconditionally `.unbacked`; store-relative soundness is formally separated from external source omniscience | `PrimorialLean.TabulaSoundness`:<br/>`audit_assertion_sound_entails_store`, `ungrounded_creative_always_rejected`, `store_fallibility_separation` |
| **Closed-World Negation Prohibition**<br/>(`soundness.ts`, `relations.ts`) | Speaking a sound `"No"` assertion strictly implies $e \in \mathcal{S}_{\mathrm{neg}}$; countermodel proving positive-graph silence ($e \notin \mathcal{S}_{\mathrm{rel}}$) is rejected as `.unbacked` | `PrimorialLean.TabulaSoundness`:<br/>`no_unearned_no`, `closed_world_negation_countermodel` |
| **`DivisorHasseLattice` Taxonomic Codes**<br/>(`hasseLattice.ts`, `observer-paper.md` §3.10) | Divisibility partial order, diamond DAG multi-parent `lcm` inheritance without reverse bleed, exact $O(1)$ GCD Lowest Common Ancestor $\gcd(p_u c_p, p_v c_p) = c_p$, and zero sibling cross-divisibility | `PrimorialLean.TabulaSoundness`:<br/>`hasse_partial_order_laws`, `hasse_lcm_child_entails_parents`, `distinct_primes_lca_and_zero_sibling_bleed` |
| **`DarkTrap` Absorbing Drive Temperature**<br/>(`drives.ts`, `observer-paper.md` §3.10) | Exact zero-temperature absorbing fixed point $T_{\mathrm{dark}}(u) = 0$ at homeostatic satiation ($u \le 0$) vs. persistent linear noise floor $T_{\min} > 0$, strict positivity & $O(u^2)$ envelope for $u > 0$, and global monotonicity | `PrimorialLean.TabulaSoundness`:<br/>`dark_trap_absorbing_zero_vs_linear_floor`, `dark_trap_pos_and_quadratic_envelope`, `dark_trap_monotone` |

---

## Kernel Soundness & Repository Scope

Running `lake env lean scripts/verify_axioms.lean` prints the complete kernel axiom footprint of all three unified certificates:

```text
'PrimorialLean.Papers.SchepisPhillips2026.schepis_phillips_2026_complete_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimorialLean.Papers.CommunicationsI_IX.communications_I_IX_open_core_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimorialLean.TabulaSoundness.tabula_soundness_complete_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only Lean 4's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) appear—confirming zero unproved assumptions (`sorryAx`) and zero bypassed kernel reductions (`Lean.ofReduceBool`).

**Open-Core Scope & Companion Public Repositories:** `primorial-lean` contains the complete public mathematical formalizations for *Schepis & Phillips (2026)*, *Communications I–IX*, the [`surfaceos`](https://github.com/primorial-systems/surfaceos) (`Apache-2.0`) Write-Once Python SDK, the [`tabula`](https://github.com/primorial-systems/tabula) (`Apache-2.0`) continual epistemic cognitive engine, and the [`uma-hardware-starter`](https://github.com/primorial-systems/uma-hardware-starter) (`Apache-2.0`) Day-1 `5×5` hardware kit. Formal proofs for proprietary commercial/enterprise extensions are maintained in separate private repositories and import `primorial-lean` downstream as a standard Lake dependency.

---

## License, Authorship & Citation

Released under the [Apache License 2.0](./LICENSE). Citation metadata is provided in [`CITATION.cff`](./CITATION.cff).

- **Track 1 (*Schepis & Phillips 2026* — `UnitTori.lean`, `CliffordHopf.lean`, `Papers/SchepisPhillips2026.lean`):** Joint open-science academic work © 2026 Sebastian Schepis and Paul Phillips (independent of Primorial Systems corporate product IP).
- **Track 2 & Track 3 (*Communications I–IX*, `surfaceos` & `tabula` Open-Core — `PrimeLattice.lean`, `ComputationalSurfaces.lean`, `TabulaSoundness.lean`, `Papers/CommunicationsI_IX.lean`):** © 2026 Sebastian Schepis / Primorial Systems.
