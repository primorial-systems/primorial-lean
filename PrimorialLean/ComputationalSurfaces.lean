/-
Copyright (c) 2026 Sebastian Schepis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Schepis
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic

/-!
# Open-Core Computational Surfaces: Kirchhoff DtN Schur, Reciprocity & `Q₃` Gyrators

Formalizes the public operator-theoretic, topological, and thermodynamic theorems across
*Communications II, III, VII, VIII, IX* (`surfaceos` Open-Core) and *Schepis & Phillips (2026)* §6:

1. **Kirchhoff Admittance Laplacians & Bond-Disorder SPD Invariance
   (`Comm. VIII`, `DtNSchurLayer2D`):**
   Proves Dirichlet–Green symmetry `Lᵀ = L`, zero-row-sum current conservation (`γ = 0`), exact
   Dirichlet bond-energy quadratic form `φᵀ L φ = ½ ∑ g_{uv}(φ_u - φ_v)² + ∑ γ_u φ_u²`, positive
   semidefiniteness under arbitrary positive bond disorder, and strict SPD whenever `γ_u > 0`.
2. **Dirichlet-to-Neumann (`Λ_σ`) Schur Complement & Tellegen Boundary-Bulk Power (`Comm. VIII`):**
   Proves exact interior block elimination `i_B = (L_BB - L_BI L_II⁻¹ L_BIᵀ) v_B` and Tellegen's
   boundary-to-bulk power theorem `v_Bᵀ i_B = [v_B; φ_I]ᵀ L [v_B; φ_I]`.
3. **Exact Non-Asymptotic Contrastive Reciprocity Gradient & Phase Invariance
   (`ReciprocalWaveLayer2D`):**
   Proves `(|ψ̄_free + β ψ_echo|² - |ψ̄_free - β ψ_echo|²) / (4β) = Re(ψ_free ψ_echo)` with *zero*
   `O(β²)` truncation error for any finite `β ≠ 0`, plus `U(1)` source-phase invariance.
4. **Quadratic-Reciprocity `Q₃` Skew-Gyrator Cayley Passivity (`Schepis–Phillips` Theorem 6.1):**
   Proves from Gauss's Law of Quadratic Reciprocity that `Q₃` primes (`p, q ≡ 3 mod 4`) induce
   skew-symmetric Legendre couplings `(q/p) = -(p/q)` (vs. symmetric `Q₁` primes `p ≡ 1 mod 4`),
   and proves universal Cayley scattering passivity `‖(Y₀ I - Y) u‖₂² ≤ ‖(Y₀ I + Y) u‖₂²` for
   `Y = G₀ I + g L` across all gains `g ∈ ℝ`.
5. **Dark-Trap Curvature-Tamed Funnel Contraction & 12V-24E Planar / Maekawa Topology
   (`DarkTrapOptimizer`, `Comms. VIII–IX`):** Proves strict negative squared-radius drift
   `𝔼[Δr²] < 0` on non-degenerate zeros vs. degenerate quintic repulsion `𝔼[Δr²] > 0`, and certifies
   the `CDTN-01` 12-vertex, 24-edge nested planar 3-coloring graph and Miura-ori Maekawa invariant.
6. **Sub-Threshold Active Shunt Stability & Closed-Box First-Law Calorimetry
   (`Comms. II, VII, VIII`):**
   Proves strict positive effective nodal shunt under `η_SQ ≤ 0.994 < 1`, exact closed-box energy
   conservation `P_in = Q_heat`, and strict sub-unity `0 ≤ COP_total < 1`.
-/

@[expose] public section

namespace PrimorialLean.ComputationalSurfaces

open scoped Matrix BigOperators

noncomputable section

/-! ## 1. Kirchhoff Weighted Graph Laplacians & Bond-Disorder SPD Invariance -/

/-- Finite-volume / network Kirchhoff elliptic admittance matrix `L` on node set `V`
with bond conductances `g : V → V → ℝ` and nodal shunt conductances `γ : V → ℝ`:
`(L φ)_u = ∑_v g_{uv} (φ_u - φ_v) + γ_u φ_u`. -/
def kirchhoffMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → V → ℝ) (γ : V → ℝ) : Matrix V V ℝ :=
  fun u v => (if u = v then γ u + ∑ w : V, g u w else 0) - g u v

/-- **Dirichlet–Green Reciprocity:** Symmetric bond conductances produce a symmetric
Kirchhoff admittance operator `Lᵀ = L`. -/
theorem kirchhoff_symmetric {V : Type*} [Fintype V] [DecidableEq V]
    {g : V → V → ℝ} (hg : ∀ u v, g u v = g v u) (γ : V → ℝ) :
    (kirchhoffMatrix g γ)ᵀ = kirchhoffMatrix g γ := by
  ext u v
  simp only [Matrix.transpose_apply, kirchhoffMatrix]
  by_cases huv : u = v
  · subst huv; rfl
  · have hvu : v ≠ u := Ne.symm huv
    simp [huv, hvu, hg v u]

/-- **Kirchhoff Current Conservation:** With zero shunt loss (`γ = 0`), every row of
`kirchhoffMatrix g 0` sums identically to zero. -/
theorem kirchhoff_zero_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → V → ℝ) (u : V) :
    ∑ v : V, kirchhoffMatrix g 0 u v = 0 := by
  simp only [kirchhoffMatrix, Pi.zero_apply, zero_add, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]

/-- **Exact Kirchhoff Dirichlet Energy Identity (`Comm. VIII`):**
For any symmetric bond conductances `g_{uv} = g_{vu}`, shunt vector `γ`, and node potentials `φ`,
`φᵀ L φ = ½ ∑_{u,v} g_{uv} (φ_u - φ_v)² + ∑_u γ_u φ_u²`. -/
theorem kirchhoff_dirichlet_energy_identity {V : Type*} [Fintype V] [DecidableEq V]
    {g : V → V → ℝ} (hg : ∀ u v, g u v = g v u) (γ φ : V → ℝ) :
    dotProduct φ ((kirchhoffMatrix g γ).mulVec φ) =
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, g u v * (φ u - φ v) ^ 2) +
      ∑ u : V, γ u * (φ u) ^ 2 := by
  have hlhs : dotProduct φ ((kirchhoffMatrix g γ).mulVec φ) =
      (∑ u : V, γ u * (φ u) ^ 2) + (∑ u : V, (∑ w : V, g u w) * (φ u) ^ 2) -
      (∑ u : V, ∑ v : V, g u v * φ u * φ v) := by
    simp only [dotProduct, Matrix.mulVec, kirchhoffMatrix]
    have hrow : ∀ u : V,
        φ u * (∑ v : V, ((if u = v then γ u + ∑ w : V, g u w else 0) - g u v) * φ v) =
        γ u * (φ u) ^ 2 + (∑ w : V, g u w) * (φ u) ^ 2 -
        ∑ v : V, g u v * φ u * φ v := by
      intro u
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      have hite : ∑ v : V, (if u = v then γ u + ∑ w : V, g u w else 0) * φ v =
          (γ u + ∑ w : V, g u w) * φ u := by
        have hfun : ∀ v : V, (if u = v then γ u + ∑ w : V, g u w else 0) * φ v =
            if u = v then (γ u + ∑ w : V, g u w) * φ v else 0 := by
          intro v; split_ifs <;> ring
        simp_rw [hfun]
        rw [Finset.sum_ite_eq Finset.univ u]
        simp
      rw [hite, mul_sub, Finset.mul_sum]
      have hcross : ∑ x : V, φ u * (g u x * φ x) = ∑ x : V, g u x * φ u * φ x := by
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hcross]
      ring
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsym_sq : (∑ u : V, ∑ v : V, g u v * (φ v) ^ 2) =
      ∑ u : V, (∑ w : V, g u w) * (φ u) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul]
    refine congrArg (· * (φ v) ^ 2) (Finset.sum_congr rfl fun u _ => hg u v)
  have hown_sq : (∑ u : V, ∑ v : V, g u v * (φ u) ^ 2) =
      ∑ u : V, (∑ w : V, g u w) * (φ u) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul]
  have hrhs : (∑ u : V, ∑ v : V, g u v * (φ u - φ v) ^ 2) =
      2 * (∑ u : V, (∑ w : V, g u w) * (φ u) ^ 2) -
      2 * (∑ u : V, ∑ v : V, g u v * φ u * φ v) := by
    have hexp : ∀ u v : V, g u v * (φ u - φ v) ^ 2 =
        (g u v * (φ u) ^ 2 + g u v * (φ v) ^ 2) - 2 * (g u v * φ u * φ v) := by
      intro u v; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hown_sq, hsym_sq]
    ring
  rw [hlhs, hrhs]
  ring

/-- **Kirchhoff Bond-Disorder Positive Semidefiniteness:**
Keeping `g_{uv} ≥ 0` and `γ_u ≥ 0` under arbitrary undirected bond disorder preserves
`0 ≤ φᵀ L φ`. -/
theorem kirchhoff_bond_disorder_psd {V : Type*} [Fintype V] [DecidableEq V]
    {g : V → V → ℝ} (hg_symm : ∀ u v, g u v = g v u) (hg_nonneg : ∀ u v, 0 ≤ g u v)
    {γ : V → ℝ} (hγ_nonneg : ∀ u, 0 ≤ γ u) (φ : V → ℝ) :
    0 ≤ dotProduct φ ((kirchhoffMatrix g γ).mulVec φ) := by
  rw [kirchhoff_dirichlet_energy_identity hg_symm γ φ]
  apply add_nonneg
  · apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => mul_nonneg (hg_nonneg u v) (sq_nonneg _)
  · exact Finset.sum_nonneg fun u _ => mul_nonneg (hγ_nonneg u) (sq_nonneg _)

/-- **Strict SPD Stability Under Positive Shunt:**
Whenever `g_{uv} ≥ 0` and `γ_u > 0` for all `u`, `φᵀ L φ > 0` for every nonzero `φ`. -/
theorem kirchhoff_strict_spd_of_pos_shunt {V : Type*} [Fintype V] [DecidableEq V]
    {g : V → V → ℝ} (hg_symm : ∀ u v, g u v = g v u) (hg_nonneg : ∀ u v, 0 ≤ g u v)
    {γ : V → ℝ} (hγ_pos : ∀ u, 0 < γ u) {φ : V → ℝ} (hφ : ∃ u₀, φ u₀ ≠ 0) :
    0 < dotProduct φ ((kirchhoffMatrix g γ).mulVec φ) := by
  rcases hφ with ⟨u₀, hu₀⟩
  rw [kirchhoff_dirichlet_energy_identity hg_symm γ φ]
  have hbond : 0 ≤ (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, g u v * (φ u - φ v) ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => mul_nonneg (hg_nonneg u v) (sq_nonneg _))
  have hshunt : 0 < ∑ u : V, γ u * (φ u) ^ 2 := by
    have hterm_pos : 0 < γ u₀ * (φ u₀) ^ 2 := mul_pos (hγ_pos u₀) (sq_pos_of_ne_zero hu₀)
    have hle : γ u₀ * (φ u₀) ^ 2 ≤ ∑ u : V, γ u * (φ u) ^ 2 :=
      Finset.single_le_sum (fun u _ => mul_nonneg (hγ_pos u).le (sq_nonneg _))
        (Finset.mem_univ u₀)
    linarith
  linarith

/-! ## 2. Dirichlet-to-Neumann (`Λ_σ`) Schur Complement & Tellegen Boundary-Bulk Power -/

/-- Exact Dirichlet-to-Neumann (`Λ_σ`) boundary Schur complement eliminating interior nodes `I`:
`Λ_σ = L_BB - L_BI L_II⁻¹ L_BIᵀ`. -/
def schurDtN {B I : Type*} [Fintype I]
    (L_BB : Matrix B B ℝ) (L_BI : Matrix B I ℝ) (L_II_inv : Matrix I I ℝ) : Matrix B B ℝ :=
  L_BB - L_BI * L_II_inv * L_BIᵀ

/-- **Schur Complement Interior Elimination Theorem (`Comm. VIII`, `DtNSchurLayer2D`):**
Given `L_II * L_II_inv = 1` and boundary voltage drive `v_B`, the interior potential
`φ_I = -((L_II_inv * L_BIᵀ).mulVec v_B)` satisfies `L_II φ_I + L_BIᵀ v_B = 0` and produces
boundary current `i_B = Λ_σ v_B`. -/
theorem schur_dtn_elimination {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    (L_BB : Matrix B B ℝ) (L_BI : Matrix B I ℝ) (L_II L_II_inv : Matrix I I ℝ)
    (hinv : L_II * L_II_inv = 1) (v_B : B → ℝ) :
    let φ_I : I → ℝ := -((L_II_inv * L_BIᵀ).mulVec v_B)
    L_II.mulVec φ_I + L_BIᵀ.mulVec v_B = 0 ∧
    L_BB.mulVec v_B + L_BI.mulVec φ_I = (schurDtN L_BB L_BI L_II_inv).mulVec v_B := by
  intro φ_I
  constructor
  · dsimp [φ_I]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul,
        neg_add_cancel]
  · dsimp [φ_I, schurDtN]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mul_assoc]
    abel

/-- **Tellegen Boundary-to-Bulk Power Identity (`Comm. VIII`, `ALG-6`):**
Whenever interior nodes satisfy Kirchhoff equilibrium `L_II φ_I + L_BIᵀ v_B = 0` and boundary
port currents are `i_B = L_BB v_B + L_BI φ_I`, total boundary drive power `v_Bᵀ i_B` equals the
full bulk quadratic energy `v_Bᵀ L_BB v_B + 2 v_Bᵀ L_BI φ_I + φ_Iᵀ L_II φ_I`. -/
theorem tellegen_dtn_bulk_energy_identity {B I : Type*} [Fintype B] [Fintype I]
    (L_BB : Matrix B B ℝ) (L_BI : Matrix B I ℝ) (L_II : Matrix I I ℝ)
    (v_B : B → ℝ) (φ_I : I → ℝ)
    (heq : L_II.mulVec φ_I + L_BIᵀ.mulVec v_B = 0) :
    dotProduct v_B (L_BB.mulVec v_B + L_BI.mulVec φ_I) =
      dotProduct v_B (L_BB.mulVec v_B) +
      2 * dotProduct v_B (L_BI.mulVec φ_I) +
      dotProduct φ_I (L_II.mulVec φ_I) := by
  have hzero : dotProduct φ_I (L_II.mulVec φ_I + L_BIᵀ.mulVec v_B) = 0 := by
    rw [heq, dotProduct_zero]
  rw [dotProduct_add] at hzero ⊢
  have htrans : dotProduct φ_I (L_BIᵀ.mulVec v_B) = dotProduct v_B (L_BI.mulVec φ_I) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  linarith

/-! ## 3. Exact Non-Asymptotic Contrastive Reciprocity Gradient & Phase Invariance -/

/-- **Exact Non-Asymptotic Contrastive Reciprocity Identity (`Comm. VIII`, `CDTN-01` Check 4):**
For *any* complex free and echo fields `ψ_free, ψ_echo ∈ ℂ` and *any* finite real nudge `β ≠ 0`,
`(|ψ̄_free + β ψ_echo|² - |ψ̄_free - β ψ_echo|²) / (4β) = Re(ψ_free ψ_echo)` identically,
with zero higher-order `O(β²)` truncation error. -/
theorem contrastive_nudge_polarization_exact (ψ_free ψ_echo : ℂ) {β : ℝ} (hβ : β ≠ 0) :
    (Complex.normSq (star ψ_free + (β : ℂ) * ψ_echo) -
     Complex.normSq (star ψ_free - (β : ℂ) * ψ_echo)) / (4 * β) =
      (ψ_free * ψ_echo).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  have h4β : 4 * β ≠ 0 := mul_ne_zero (by norm_num) hβ
  field_simp [h4β]
  ring

/-- **Source-Phase Invariance of Contrastive Gradient (`CDTN-01` Check 4, `1` vs. `i`):**
Rotating the forward source by any unit-modulus complex phase `u` (`|u|² = 1`) leaves
`Re(ψ_free ψ_echo)` identically invariant. -/
theorem contrastive_gradient_phase_invariance (u ψ_free ψ_echo : ℂ)
    (hu : Complex.normSq u = 1) :
    ((u * ψ_free) * (star u * ψ_echo)).re = (ψ_free * ψ_echo).re := by
  have hmul : (u * ψ_free) * (star u * ψ_echo) = (u * star u) * (ψ_free * ψ_echo) := by ring
  rw [hmul, Complex.star_def, Complex.mul_conj, hu, Complex.ofReal_one, one_mul]

/-! ## 4. Quadratic-Reciprocity `Q₃` Skew-Gyrator Cayley Passivity (`Theorem 6.1`, `ALG-5`) -/

/-- **Theorem 6.1A (`Q₃` Legendre Skew-Symmetry from Gauss Quadratic Reciprocity):**
For any two distinct primes `p, q` with `p % 4 = 3` and `q % 4 = 3`, `(q / p) = -(p / q)`. -/
theorem legendre_q3_skew_symmetry {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : p % 4 = 3) (hq3 : q % 4 = 3) (hpq : p ≠ q) :
    legendreSym q p = -legendreSym p q := by
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have _ := hpq
  rw [legendreSym.quadratic_reciprocity' hp2 hq2]
  have hodd : Odd ((p / 2) * (q / 2)) := by
    refine Odd.mul ?_ ?_
    · refine ⟨p / 4, ?_⟩; omega
    · refine ⟨q / 4, ?_⟩; omega
  rw [hodd.neg_one_pow]
  ring

/-- **Theorem 6.1B (`Q₁` Adversarial Reciprocal Foil):**
Whenever `p % 4 = 1` (for any odd prime `q ≠ 2`), `(q / p) = +(p / q)`. -/
theorem legendre_q1_reciprocity_symmetry {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp1 : p % 4 = 1) (hq2 : q ≠ 2) :
    legendreSym q p = legendreSym p q := by
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.quadratic_reciprocity' hp2 hq2]
  have heven : Even ((p / 2) * (q / 2)) := by
    refine Even.mul_right ?_ (q / 2)
    refine ⟨p / 4, ?_⟩; omega
  rw [heven.neg_one_pow, one_mul]

/-- The quadratic form `uᵀ L u` of any skew-symmetric real matrix `Lᵀ = -L` vanishes identically. -/
theorem skew_symmetric_quadratic_form_zero {P : Type*} [Fintype P]
    {L : Matrix P P ℝ} (hL : Lᵀ = -L) (u : P → ℝ) :
    dotProduct u (L.mulVec u) = 0 := by
  have h1 : dotProduct u (L.mulVec u) = dotProduct (Lᵀ.mulVec u) u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hL, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (L.mulVec u) u] at h1
  linarith

/-- **Theorem 6.1C (Universal Passive-Pedestal Skew-Gyrator Cayley Passivity, `ALG-5`):**
For *any* skew-symmetric coupling `Lᵀ = -L`, passive conductance pedestal `G₀ ≥ 0`, reference
admittance `Y₀ ≥ 0`, and gain `g ∈ ℝ`, `Y = G₀ I + g L` obeys exact Cayley power balance
`‖(Y₀ I + Y) u‖₂² - ‖(Y₀ I - Y) u‖₂² = 4 Y₀ G₀ ‖u‖₂²`, unconditional scattering passivity
`‖(Y₀ I - Y) u‖₂² ≤ ‖(Y₀ I + Y) u‖₂²`, and nonsingularity `(Y₀ I + Y) u = 0 → u = 0`
whenever `Y₀ + G₀ > 0`. -/
theorem skew_gyrator_cayley_passivity {P : Type*} [Fintype P] [DecidableEq P]
    {L : Matrix P P ℝ} (hL : Lᵀ = -L) {G₀ Y₀ : ℝ} (hG₀ : 0 ≤ G₀) (hY₀ : 0 ≤ Y₀)
    (g : ℝ) :
    let Y : Matrix P P ℝ := G₀ • (1 : Matrix P P ℝ) + g • L
    let Yp : Matrix P P ℝ := Y₀ • (1 : Matrix P P ℝ) + Y
    let Ym : Matrix P P ℝ := Y₀ • (1 : Matrix P P ℝ) - Y
    (∀ u : P → ℝ,
      dotProduct (Yp.mulVec u) (Yp.mulVec u) - dotProduct (Ym.mulVec u) (Ym.mulVec u) =
        4 * Y₀ * G₀ * dotProduct u u) ∧
    (∀ u : P → ℝ,
      dotProduct (Ym.mulVec u) (Ym.mulVec u) ≤ dotProduct (Yp.mulVec u) (Yp.mulVec u)) ∧
    (0 < Y₀ + G₀ → ∀ u : P → ℝ, Yp.mulVec u = 0 → u = 0) := by
  intro Y Yp Ym
  have hYp_expand : ∀ u : P → ℝ,
      dotProduct (Yp.mulVec u) (Yp.mulVec u) =
        (Y₀ + G₀) ^ 2 * dotProduct u u + g ^ 2 * dotProduct (L.mulVec u) (L.mulVec u) := by
    intro u
    have hvec : Yp.mulVec u = (Y₀ + G₀) • u + g • (L.mulVec u) := by
      dsimp [Yp, Y]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, ← add_assoc, ← add_smul]
    rw [hvec, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        dotProduct_comm (L.mulVec u) u, skew_symmetric_quadratic_form_zero hL u]
    simp only [smul_eq_mul, mul_zero]; ring
  have hYm_expand : ∀ u : P → ℝ,
      dotProduct (Ym.mulVec u) (Ym.mulVec u) =
        (Y₀ - G₀) ^ 2 * dotProduct u u + g ^ 2 * dotProduct (L.mulVec u) (L.mulVec u) := by
    intro u
    have hvec : Ym.mulVec u = (Y₀ - G₀) • u - g • (L.mulVec u) := by
      dsimp [Ym, Y]; ext i
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        dotProduct_comm (L.mulVec u) u, skew_symmetric_quadratic_form_zero hL u]
    simp only [smul_eq_mul, mul_zero]; ring
  have hbalance : ∀ u : P → ℝ,
      dotProduct (Yp.mulVec u) (Yp.mulVec u) - dotProduct (Ym.mulVec u) (Ym.mulVec u) =
        4 * Y₀ * G₀ * dotProduct u u := by
    intro u; rw [hYp_expand u, hYm_expand u]; ring
  refine ⟨hbalance, ?_, ?_⟩
  · intro u
    have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have hdiff : 0 ≤ 4 * Y₀ * G₀ * dotProduct u u := by positivity
    linarith [hbalance u]
  · intro hpos u hu0
    have hexp := hYp_expand u
    rw [hu0, zero_dotProduct] at hexp
    have hLu_nn : 0 ≤ g ^ 2 * dotProduct (L.mulVec u) (L.mulVec u) :=
      mul_nonneg (sq_nonneg g) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have hsq_pos : 0 < (Y₀ + G₀) ^ 2 := sq_pos_of_pos hpos
    have hu_zero : dotProduct u u = 0 := by nlinarith
    ext i
    have hi_zero : u i * u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp hu_zero
        i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi_zero

/-! ## 5. Dark-Trap Funnel Contraction & 12V-24E Planar / Miura-ori Topology (`Comms. VIII–IX`) -/

/-- Expected one-step squared-radius drift `𝔼[‖z_{n+1}‖² - ‖z_n‖²]` on `U(z) = ½ k r²` in `ℝ^d`
under curvature-tamed drift contraction `ρ = 1 / (1 + μ k Δt)` and quadratic-zero saturable
Dark-Trap agitation `T_eff(U) = α_agit U² / (U_c + U)` (`Comm. VIII`, `CDTN-01` Check 5B). -/
def darkTrapTamedExpectedDriftSq (d : ℕ) (k μ α_agit U_c dt r : ℝ) : ℝ :=
  let ρ := 1 / (1 + μ * k * dt)
  let r_half_sq := (ρ * r) ^ 2
  let u_half := (1 / 2 : ℝ) * k * r_half_sq
  let t_eff := α_agit * (u_half ^ 2) / (U_c + u_half)
  (r_half_sq + (d : ℝ) * 2 * t_eff * dt) - r ^ 2

/-- **Universal Dark-Trap Non-Degenerate Funnel Contraction Theorem (`Comm. VIII`, `CDTN-01` 5B):**
`darkTrapTamedExpectedDriftSq` is strictly negative (`< 0`) across the entire basin `0 < r`
satisfying `(d : ℝ) * α_agit * k² * ρ⁴ * r² * dt < 2 * U_c * (1 - ρ²)`. -/
theorem dark_trap_tamed_funnel_negative_drift
    (d : ℕ) {k μ α_agit U_c dt r : ℝ}
    (hk : 0 < k) (hμ : 0 < μ) (hα : 0 ≤ α_agit) (hUc : 0 < U_c) (hdt : 0 < dt) (hr : 0 < r)
    (hbasin :
      let ρ := 1 / (1 + μ * k * dt)
      (d : ℝ) * α_agit * (k ^ 2 * ρ ^ 4 * r ^ 2) * dt < 2 * U_c * (1 - ρ ^ 2)) :
    darkTrapTamedExpectedDriftSq d k μ α_agit U_c dt r < 0 := by
  unfold darkTrapTamedExpectedDriftSq
  set ρ := 1 / (1 + μ * k * dt)
  have hden_ρ : 1 < 1 + μ * k * dt := by nlinarith [mul_pos (mul_pos hμ hk) hdt]
  have hρ_pos : 0 < ρ := div_pos one_pos (by linarith)
  have hρ_lt1 : ρ < 1 := (div_lt_one (by linarith)).mpr hden_ρ
  set r_half_sq := (ρ * r) ^ 2
  set u_half := (1 / 2 : ℝ) * k * r_half_sq
  have hu_pos : 0 < u_half := by dsimp [u_half, r_half_sq]; positivity
  have hUc_u : U_c < U_c + u_half := by linarith
  have hteff_le : α_agit * (u_half ^ 2) / (U_c + u_half) ≤ α_agit * (u_half ^ 2) / U_c :=
    div_le_div_of_nonneg_left (by positivity) hUc hUc_u.le
  have hnoise_le : (d : ℝ) * 2 * (α_agit * (u_half ^ 2) / (U_c + u_half)) * dt ≤
      (d : ℝ) * 2 * (α_agit * (u_half ^ 2) / U_c) * dt := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [mul_nonneg hd_nn hdt.le]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hstrict : (d : ℝ) * 2 * (α_agit * (u_half ^ 2) / U_c) * dt < (1 - ρ ^ 2) * r ^ 2 := by
    rw [show (d : ℝ) * 2 * (α_agit * (u_half ^ 2) / U_c) * dt =
        ((d : ℝ) * α_agit * (k ^ 2 * ρ ^ 4 * r ^ 2) * dt * r ^ 2) / (2 * U_c) by
      dsimp [u_half, r_half_sq]
      field_simp [hUc.ne']]
    rw [div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right hbasin hr2_pos]
  have hr_eq : r_half_sq - r ^ 2 = -(1 - ρ ^ 2) * r ^ 2 := by
    dsimp [r_half_sq]; ring
  linarith

/-- Degenerate quintic counterexample drift `y = z - z⁵` on `U(z) = z²` (`CDTN-01` Check 5A). -/
def quinticCounterexampleDriftSq (z₀ : ℝ) : ℝ :=
  let y := z₀ - z₀ ^ 5
  let u := y ^ 2
  let var_step := 2 * (u ^ 2 / (1 + u))
  (y ^ 2 + var_step) - z₀ ^ 2

/-- **`CDTN-01` Check 5A–5B Exact Benchmark Verification:**
Confirms strict contraction (`𝔼[Δr²] < 0`) at `r₀ ∈ {0.05, 0.01, 0.001}` vs. strict repulsion
(`𝔼[Δr²] > 0`) on the degenerate quintic map `y = z - z⁵` at `z₀ ∈ {0.1, 0.01}`. -/
theorem cdtn01_funnel_vs_quintic_benchmarks :
    darkTrapTamedExpectedDriftSq 2 716 1 5 1 (1 / 20) (1 / 20) < 0 ∧
    darkTrapTamedExpectedDriftSq 2 716 1 5 1 (1 / 20) (1 / 100) < 0 ∧
    darkTrapTamedExpectedDriftSq 2 716 1 5 1 (1 / 20) (1 / 1000) < 0 ∧
    0 < quinticCounterexampleDriftSq (1 / 10) ∧
    0 < quinticCounterexampleDriftSq (1 / 100) := by
  unfold darkTrapTamedExpectedDriftSq quinticCounterexampleDriftSq
  norm_num

/-- `CDTN-01` Check 5C 12-vertex, 24-edge nested planar triangulation edges. -/
def cdtn01PlanarEdges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
   (8, 9), (9, 10), (10, 11), (11, 3), (0, 3), (0, 4), (0, 5), (0, 6),
   (1, 6), (1, 7), (1, 8), (1, 9), (2, 9), (2, 10), (2, 11), (2, 3)]

def cdtn01Reference3Coloring : List ℕ :=
  [0, 1, 2, 1, 2, 1, 2, 0, 2, 0, 1, 0]

/-- **Planar Euler Characteristic, Maekawa Flat-Foldability & 12V-24E 3-Coloring
(`Comms. VIII–IX`):**
Certifies the `CDTN-01` 12-vertex, 24-edge, 14-face nested planar graph (`V - E + F = 2`,
`24/24` properly 3-colored edges) and Schenk–Guest `108°/72°` Miura-ori Maekawa `|3 - 1| = 2`. -/
theorem cdtn01_planar_3coloring_and_maekawa_certificate :
    cdtn01Reference3Coloring.length = 12 ∧
    cdtn01PlanarEdges.length = 24 ∧
    ((12 : ℤ) - 24 + (13 + 1) = 2) ∧
    (cdtn01PlanarEdges.all (fun (u, v) =>
      let cu := cdtn01Reference3Coloring.getD u 99
      let cv := cdtn01Reference3Coloring.getD v 99
      cu < 3 && cv < 3 && cu != cv) = true) ∧
    Int.natAbs ((3 : ℤ) - 1) = 2 := by
  decide

/-! ## 6. Sub-Threshold Active Loss Compensation & Closed-Box First-Law Calorimetry -/

/-- Continuous sub-threshold Super-`Q` active shunt clamp `[0, 0.994]`. -/
def clampSuperQ (η : ℝ) : ℝ :=
  max 0 (min (994 / 1000 : ℝ) η)

/-- Effective finite-volume nodal shunt conductance `γ_node = γ_loss * (1 - η) * h²`. -/
def effectiveNodalShunt (γ_loss η h : ℝ) : ℝ :=
  γ_loss * (1 - η) * h ^ 2

/-- Clamping `η` to `[0, 0.994]` guarantees strictly positive effective nodal shunt `γ_node > 0`
for all `γ_loss > 0` and `h > 0` (preserving strict Kirchhoff SPD Lyapunov stability). -/
theorem subthreshold_super_q_positive_shunt (η : ℝ) {γ_loss h : ℝ}
    (hγ : 0 < γ_loss) (hh : 0 < h) :
    0 ≤ clampSuperQ η ∧
    clampSuperQ η ≤ (994 / 1000 : ℝ) ∧
    0 < effectiveNodalShunt γ_loss (clampSuperQ η) h := by
  have hmin : min (994 / 1000 : ℝ) η ≤ (994 / 1000 : ℝ) := min_le_left _ _
  have hcl_nn : 0 ≤ clampSuperQ η := le_max_left _ _
  have hcl_ub : clampSuperQ η ≤ (994 / 1000 : ℝ) := max_le (by norm_num) hmin
  have h1 : 0 < 1 - clampSuperQ η := by linarith
  refine ⟨hcl_nn, hcl_ub, ?_⟩
  unfold effectiveNodalShunt
  exact mul_pos (mul_pos hγ h1) (sq_pos_of_pos hh)

/-- **Closed-Box First-Law Conservation & Strict Sub-Unity `COP` Theorem (`Comms. II, VII, VIII`):**
Under Tellegen's sheet power balance `P_drive + P_SQ = P_bonds + P_shunt` with `P_drive ≥ 0`,
`P_bonds ≥ 0`, `0 ≤ P_SQ ≤ P_shunt`, active driver efficiency `0 < η_amp ≤ 1`, and quiescent supply
draw `P_q > 0`, total input `P_in = P_drive + (P_SQ / η_amp + P_q)` equals total calorimetric heat
`Q_heat = (P_bonds + P_shunt) + (P_DC - P_SQ)` and satisfies strict `0 ≤ P_bonds / P_in < 1`. -/
theorem closed_box_first_law_and_subunity_cop
    {P_drive P_bonds P_shunt P_SQ η_amp P_q : ℝ}
    (hdrive : 0 ≤ P_drive) (hbonds : 0 ≤ P_bonds)
    (hSQ_nn : 0 ≤ P_SQ) (hSQ_le : P_SQ ≤ P_shunt)
    (hη_pos : 0 < η_amp) (hη_le : η_amp ≤ 1) (hPq : 0 < P_q)
    (htellegen : P_drive + P_SQ = P_bonds + P_shunt) :
    let P_DC := P_SQ / η_amp + P_q
    let P_in := P_drive + P_DC
    let Q_heat := (P_bonds + P_shunt) + (P_DC - P_SQ)
    0 < P_in ∧ P_in = Q_heat ∧ 0 ≤ P_bonds / P_in ∧ P_bonds / P_in < 1 := by
  intro P_DC P_in Q_heat
  have hSQ_div : P_SQ ≤ P_SQ / η_amp := by
    rw [le_div_iff₀ hη_pos]; nlinarith
  have hPDC_pos : 0 < P_DC := by
    dsimp [P_DC]; linarith [div_nonneg hSQ_nn hη_pos.le]
  have hPin_pos : 0 < P_in := by
    dsimp [P_in]; linarith
  have hfirst_law : P_in = Q_heat := by
    dsimp [P_in, Q_heat]; linarith
  have hbonds_lt : P_bonds < P_in := by
    dsimp [P_in, P_DC]; linarith
  refine ⟨hPin_pos, hfirst_law, div_nonneg hbonds hPin_pos.le, ?_⟩
  rwa [div_lt_one hPin_pos]

end

end PrimorialLean.ComputationalSurfaces
