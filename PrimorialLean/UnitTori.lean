/-
Copyright (c) 2026 Sebastian Schepis and Paul Phillips. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Schepis, Paul Phillips
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic

/-!
# Arithmetic Unit Tori, Kronecker–Ramanujan Operators & `CDTN-01` Boundary Port Thinning

Formalizes §§2 and 4 of *Schepis & Phillips (2026)* (`CRG-01 × CDTN-01`, `ALG-2` and `ALG-4`)
purely in abstract algebraic and 2D boundary-tomography terms:

1. **CRT Unit Torus Equivalence (`U_{pq} ≃* U_p × U_q`):** Exact group isomorphism via
   `ZMod.chineseRemainder`, verifying `|U₃₅| = 24` and `|U₁₄₃| = 120`.
2. **Modular Zero-Divisor Folding (`Proposition 2.2`):** For any distinct primes `p ≠ q`,
   no unit in `ZMod (p * q)` participates in a zero-divisor pair, the non-zero non-units
   have exact cardinality `(p - 1) + (q - 1)`, and the non-zero zero-divisor pairs
   `{(x, y) | x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0}` have exact cardinality `2 * (p - 1) * (q - 1)`.
3. **Kronecker–Ramanujan Cavity Operator & Divisor Spectrum (`Theorem 2.1`, `ALG-2`):**
   For distinct primes `p ≠ q`, the Ramanujan-sum Gram operator on `U_{pq}` factorizes under
   CRT indexing as `(p I - J) ⊗ (q I - J)` with exact tensor eigenspaces for `{1, p, q, pq}`,
   trace `((p - 1)(q - 1))²` (`14,400` at `h = 143`), and linear-order null falsification.
4. **`U₃₅` 16-Subgroup Lattice & `C₄`-Wall Surjectivity on the 24-Port Square Boundary
   (`Theorem 4.1`, `ALG-4`):** Formalizes the 24-port `CDTN-01` square-domain perimeter bijection,
   enumerates all 16 subgroups of `U₃₅`, proves every `C₄`-wall-surjective subgroup has order
   divisible by `4`, and verifies the exact 24-bit perimeter subset masks `0xFFFFFF` (24),
   `0xA95A95` (12), `0x909264` (8), `0x801060` (4), vs. the single-wall `ker π₅` null `0x03F000`.
5. **`C₅` Sector Quotient & `𝔽₁₁` `108°` Golden Clock (`Proposition 4.2`):** Verifies the
   index-5 quotient `|U₁₄₃| / |K| = 120 / 24 = 5`, golden roots `{4, 8}` of `x² - x - 1 = 0`
   in `ZMod 11` (`2³ = 8`), and the 5-sector `108°` cycle `[1, 3, 2, 5, 4, 1]`.
-/

@[expose] public section

namespace PrimorialLean.UnitTori

open scoped Matrix BigOperators

/-! ## 1. CRT Unit Torus Equivalence & Semiprime Zero-Divisor Folding (`Proposition 2.2`) -/

/-- Chinese Remainder Theorem multiplicative isomorphism of unit tori:
`(ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ` for coprime `p, q`. -/
def crtUnitTorusEquiv {p q : ℕ} (h : Nat.Coprime p q) :
    (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

/-- Cardinalities of the `CDTN-01` (`h = 35`) and `CRG-01` (`h = 143`) unit tori. -/
theorem card_U35_and_U143 :
    Fintype.card (ZMod 35)ˣ = 24 ∧ Fintype.card (ZMod 143)ˣ = 120 := by
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
  decide

/-- **Proposition 2.2A (Zero-Divisor Disjointness from `U_{pq}`):**
In any commutative ring (and specifically `ZMod (p * q)`), no unit can appear in a
non-zero zero-divisor pair `x * y = 0` (`x ≠ 0`, `y ≠ 0`). -/
theorem zero_divisor_disjoint_units {R : Type*} [CommRing R] {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x * y = 0) :
    ¬ IsUnit x ∧ ¬ IsUnit y := by
  refine ⟨fun hux => ?_, fun huy => ?_⟩
  · rcases hux with ⟨u, rfl⟩
    exact hy (by simpa using congrArg (fun z => (↑u⁻¹ : R) * z) hxy)
  · rcases huy with ⟨u, rfl⟩
    exact hx (by simpa [mul_assoc] using congrArg (fun z => z * (↑u⁻¹ : R)) hxy)

/-- Equivalence between non-zero non-units of `ZMod p × ZMod q` (for primes `p, q`)
and `{a : ZMod p // a ≠ 0} ⊕ {b : ZMod q // b ≠ 0}`. -/
def prodNonzeroNonunitsEquiv (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    {x : ZMod p × ZMod q // x ≠ 0 ∧ ¬ IsUnit x} ≃
      {a : ZMod p // a ≠ 0} ⊕ {b : ZMod q // b ≠ 0} where
  toFun x :=
    if ha : x.val.1 = 0 then
      Sum.inr ⟨x.val.2, fun hb => x.property.1 (Prod.ext ha hb)⟩
    else
      Sum.inl ⟨x.val.1, ha⟩
  invFun
    | Sum.inl a => ⟨(a.val, 0), ⟨fun h => a.property (congrArg Prod.fst h), fun hu => by
        have h2 : IsUnit (0 : ZMod q) := (Prod.isUnit_iff.mp hu).2
        exact not_isUnit_zero h2⟩⟩
    | Sum.inr b => ⟨(0, b.val), ⟨fun h => b.property (congrArg Prod.snd h), fun hu => by
        have h1 : IsUnit (0 : ZMod p) := (Prod.isUnit_iff.mp hu).1
        exact not_isUnit_zero h1⟩⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, hne, hnu⟩
    by_cases ha : a = 0
    · subst ha; simp
    · have hb : b = 0 := by
        by_contra hb0
        exact hnu (Prod.isUnit_iff.mpr ⟨IsUnit.mk0 a ha, IsUnit.mk0 b hb0⟩)
      subst hb; simp [ha]
  right_inv := by
    rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · simp [ha]
    · simp

/-- Equivalence between non-zero zero-divisor pairs in `ZMod p × ZMod q` (for primes `p, q`)
and two copies of `{a : ZMod p // a ≠ 0} × {b : ZMod q // b ≠ 0}`. -/
def prodZeroDivisorPairsEquiv (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    {xy : (ZMod p × ZMod q) × (ZMod p × ZMod q) //
      xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ xy.1 * xy.2 = 0} ≃
    ({a : ZMod p // a ≠ 0} × {b : ZMod q // b ≠ 0}) ⊕
    ({a : ZMod p // a ≠ 0} × {b : ZMod q // b ≠ 0}) where
  toFun xy :=
    if ha1 : xy.val.1.1 = 0 then
      have hb1 : xy.val.1.2 ≠ 0 := fun hb => xy.property.1 (Prod.ext ha1 hb)
      have hb2 : xy.val.2.2 = 0 :=
        (mul_eq_zero.mp (congrArg Prod.snd xy.property.2.2)).resolve_left hb1
      have ha2 : xy.val.2.1 ≠ 0 := fun ha => xy.property.2.1 (Prod.ext ha hb2)
      Sum.inl (⟨xy.val.2.1, ha2⟩, ⟨xy.val.1.2, hb1⟩)
    else
      have ha2 : xy.val.2.1 = 0 :=
        (mul_eq_zero.mp (congrArg Prod.fst xy.property.2.2)).resolve_left ha1
      have hb2 : xy.val.2.2 ≠ 0 := fun hb => xy.property.2.1 (Prod.ext ha2 hb)
      have hb1 : xy.val.1.2 = 0 :=
        (mul_eq_zero.mp (congrArg Prod.snd xy.property.2.2)).resolve_right hb2
      Sum.inr (⟨xy.val.1.1, ha1⟩, ⟨xy.val.2.2, hb2⟩)
  invFun
    | Sum.inl (a, b) =>
      ⟨((0, b.val), (a.val, 0)),
        ⟨fun h => b.property (congrArg Prod.snd h),
         fun h => a.property (congrArg Prod.fst h),
         Prod.ext (zero_mul _) (mul_zero _)⟩⟩
    | Sum.inr (a, b) =>
      ⟨((a.val, 0), (0, b.val)),
        ⟨fun h => a.property (congrArg Prod.fst h),
         fun h => b.property (congrArg Prod.snd h),
         Prod.ext (mul_zero _) (zero_mul _)⟩⟩
  left_inv := by
    rintro ⟨⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩, h1, h2, hmul⟩
    by_cases ha1 : a1 = 0
    · have hb1 : b1 ≠ 0 := fun hb => h1 (Prod.ext ha1 hb)
      have hb2 : b2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd hmul)).resolve_left hb1
      subst ha1; subst hb2; simp
    · have ha2 : a2 = 0 := (mul_eq_zero.mp (congrArg Prod.fst hmul)).resolve_left ha1
      have hb2 : b2 ≠ 0 := fun hb => h2 (Prod.ext ha2 hb)
      have hb1 : b1 = 0 := (mul_eq_zero.mp (congrArg Prod.snd hmul)).resolve_right hb2
      subst ha2; subst hb1; simp [ha1]
  right_inv := by
    rintro (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩)
    · simp
    · simp [ha]

private lemma card_nonzero_zmod (p : ℕ) [Fact p.Prime] :
    Fintype.card {a : ZMod p // a ≠ 0} = p - 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]

private lemma ringEquiv_isUnit_iff {R S : Type*} [Semiring R] [Semiring S]
    (f : R ≃+* S) (x : R) : IsUnit (f x) ↔ IsUnit x :=
  ⟨fun ⟨u, hu⟩ => ⟨Units.map f.symm.toMonoidHom u, by
    change f.symm u.val = x
    rw [hu, f.symm_apply_apply]⟩,
   fun ⟨u, hu⟩ => ⟨Units.map f.toMonoidHom u, by
    change f u.val = f x
    rw [hu]⟩⟩

/-- **Proposition 2.2B (Euclidean-to-Modular Zero-Divisor Cardinalities in `ZMod (p * q)`):**
For any distinct primes `p ≠ q`, `ZMod (p * q)` has exactly `(p - 1) + (q - 1)` non-zero
non-units and `2 * (p - 1) * (q - 1)` ordered non-zero zero-divisor pairs. -/
theorem semiprime_zero_divisor_folding_counts {p q : ℕ}
    [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q) :
    Fintype.card {x : ZMod (p * q) // x ≠ 0 ∧ ¬ IsUnit x} = (p - 1) + (q - 1) ∧
    Fintype.card {xy : ZMod (p * q) × ZMod (p * q) //
      xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ xy.1 * xy.2 = 0} = 2 * (p - 1) * (q - 1) := by
  have hcop : Nat.Coprime p q := (hp.out.coprime_iff_not_dvd).mpr fun hdvd =>
    hpq (((Nat.dvd_prime hq.out).mp hdvd).resolve_left hp.out.ne_one)
  let e : ZMod (p * q) ≃+* ZMod p × ZMod q := ZMod.chineseRemainder hcop
  have e_nonunit : {x : ZMod (p * q) // x ≠ 0 ∧ ¬ IsUnit x} ≃
      {y : ZMod p × ZMod q // y ≠ 0 ∧ ¬ IsUnit y} :=
    { toFun := fun x => ⟨e x.val, ⟨fun h0 => x.property.1 (e.injective (by simpa using h0)),
        fun hu => x.property.2 ((ringEquiv_isUnit_iff e x.val).mp hu)⟩⟩
      invFun := fun y => ⟨e.symm y.val,
        ⟨fun h0 => y.property.1 (e.symm.injective (by simpa using h0)),
         fun hu => y.property.2 ((ringEquiv_isUnit_iff e.symm y.val).mp hu)⟩⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  have e_pairs : {xy : ZMod (p * q) × ZMod (p * q) //
      xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ xy.1 * xy.2 = 0} ≃
      {uv : (ZMod p × ZMod q) × (ZMod p × ZMod q) //
        uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 * uv.2 = 0} :=
    { toFun := fun xy => ⟨(e xy.val.1, e xy.val.2),
        ⟨fun h => xy.property.1 (e.injective (by simpa using h)),
         fun h => xy.property.2.1 (e.injective (by simpa using h)),
         by rw [← map_mul, xy.property.2.2, map_zero]⟩⟩
      invFun := fun uv => ⟨(e.symm uv.val.1, e.symm uv.val.2),
        ⟨fun h => uv.property.1 (e.symm.injective (by simpa using h)),
         fun h => uv.property.2.1 (e.symm.injective (by simpa using h)),
         by rw [← map_mul, uv.property.2.2, map_zero]⟩⟩
      left_inv := fun xy => Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
      right_inv := fun uv => Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)) }
  constructor
  · rw [Fintype.card_congr e_nonunit, Fintype.card_congr (prodNonzeroNonunitsEquiv p q),
        Fintype.card_sum, card_nonzero_zmod p, card_nonzero_zmod q]
  · rw [Fintype.card_congr e_pairs, Fintype.card_congr (prodZeroDivisorPairsEquiv p q),
        Fintype.card_sum, Fintype.card_prod, card_nonzero_zmod p, card_nonzero_zmod q]
    ring

/-! ## 2. Kronecker–Ramanujan Cavity Operator & Divisor Spectrum (`Theorem 2.1`, `ALG-2`) -/

/-- Prime-comb interference matrix `A_p = p I - J` on index set `ι`:
diagonal entries equal `p - 1` and off-diagonal entries equal `-1`. -/
def primeCombMatrix (p : ℤ) (ι : Type*) [DecidableEq ι] : Matrix ι ι ℤ :=
  fun i j => if i = j then p - 1 else -1

/-- Action of `primeCombMatrix p ι` on the all-ones vector `(1, …, 1)`:
`A_p 1 = (p - |ι|) 1`. -/
theorem primeCombMatrix_mulVec_ones (p : ℤ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (primeCombMatrix p ι).mulVec (fun _ => 1) = fun _ => p - (Fintype.card ι : ℤ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, primeCombMatrix, mul_one]
  rw [← Finset.add_sum_erase Finset.univ (fun x => if i = x then p - 1 else (-1 : ℤ))
    (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have herase : ∑ x ∈ Finset.univ.erase i, (if i = x then p - 1 else (-1 : ℤ)) =
      ∑ _x ∈ Finset.univ.erase i, (-1 : ℤ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    exact ite_eq_right_iff.mpr fun h => absurd h (Ne.symm (Finset.ne_of_mem_erase hx))
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  simp only [nsmul_eq_mul]
  omega

/-- On `ι = (ZMod p)ˣ` for prime `p`, the all-ones vector has exact eigenvalue `1`:
`A_p 1 = 1`. -/
theorem primeCombMatrix_units_eigenvalue_one (p : ℕ) [hp : Fact p.Prime] :
    (primeCombMatrix (p : ℤ) (ZMod p)ˣ).mulVec (fun _ => 1) = fun _ => 1 := by
  rw [primeCombMatrix_mulVec_ones, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  ext _
  have hp1 : 1 ≤ p := hp.out.pos
  omega

/-- On any zero-sum vector `∑ j, v j = 0`, `primeCombMatrix p ι` acts as multiplication
by eigenvalue `p`: `A_p v = p • v`. -/
theorem primeCombMatrix_mulVec_zero_sum (p : ℤ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℤ} (hv : ∑ j : ι, v j = 0) :
    (primeCombMatrix p ι).mulVec v = p • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, primeCombMatrix, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : ι, (if i = j then p - 1 else (-1 : ℤ)) * v j =
      (if i = j then p * v j else 0) - v j := by
    intro j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  simp_rw [hterm, Finset.sum_sub_distrib, hv, sub_zero]
  rw [Finset.sum_ite_eq Finset.univ i (fun j => p * v j)]
  simp

private lemma zmod_ringHom_unique {k : ℕ} {R : Type*} [Ring R] (f g : ZMod k →+* R) :
    f = g := by
  ext x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  simp

/-- Closed-form Hölder evaluation of the Ramanujan sum `c_{pq}(d)` for distinct primes `p, q`
and `d : ZMod (p * q)`, lifted via canonical modular projections `(d₁, d₂) ∈ ZMod p × ZMod q`. -/
def ramanujanSumSemiprime (p q : ℕ) (d : ZMod (p * q)) : ℤ :=
  let d1 : ZMod p := ZMod.castHom (dvd_mul_right p q) (ZMod p) d
  let d2 : ZMod q := ZMod.castHom (dvd_mul_left q p) (ZMod q) d
  (if d1 = 0 then (p : ℤ) - 1 else -1) * (if d2 = 0 then (q : ℤ) - 1 else -1)

/-- **Theorem 2.1A (Kronecker–Ramanujan Cavity Operator Factorization):**
Under the CRT unit-torus bijection `(a, b) ∈ (ZMod p)ˣ × (ZMod q)ˣ ↔ u ∈ (ZMod (p * q))ˣ`,
the Ramanujan Gram matrix `G(u, v) = c_{pq}(u - v)` equals the exact Kronecker product
`(A_p ⊗ₖ A_q)((a₁, b₁), (a₂, b₂))`. -/
theorem ramanujan_kronecker_factorization {p q : ℕ} (hcop : Nat.Coprime p q)
    (u v : (ZMod p)ˣ × (ZMod q)ˣ) :
    let e := (crtUnitTorusEquiv hcop).symm
    ramanujanSumSemiprime p q ((e u : ZMod (p * q)) - (e v : ZMod (p * q))) =
      (Matrix.kroneckerMap (· * ·)
        (primeCombMatrix (p : ℤ) (ZMod p)ˣ)
        (primeCombMatrix (q : ℤ) (ZMod q)ˣ)) u v := by
  intro e
  let cr : ZMod (p * q) ≃+* ZMod p × ZMod q := ZMod.chineseRemainder hcop
  let u_pq : ZMod (p * q) := cr.symm ((u.1 : ZMod p), (u.2 : ZMod q))
  let v_pq : ZMod (p * q) := cr.symm ((v.1 : ZMod p), (v.2 : ZMod q))
  have he_u : (e u : ZMod (p * q)) = u_pq := rfl
  have he_v : (e v : ZMod (p * q)) = v_pq := rfl
  have hfst : (RingHom.fst (ZMod p) (ZMod q)).comp cr.toRingHom =
      ZMod.castHom (dvd_mul_right p q) (ZMod p) := zmod_ringHom_unique _ _
  have hsnd : (RingHom.snd (ZMod p) (ZMod q)).comp cr.toRingHom =
      ZMod.castHom (dvd_mul_left q p) (ZMod q) := zmod_ringHom_unique _ _
  have hp1 : ZMod.castHom (dvd_mul_right p q) (ZMod p) (u_pq - v_pq) =
      (u.1 : ZMod p) - (v.1 : ZMod p) := by
    rw [← hfst]
    simp [u_pq, v_pq, RingHom.comp_apply]
  have hq2 : ZMod.castHom (dvd_mul_left q p) (ZMod q) (u_pq - v_pq) =
      (u.2 : ZMod q) - (v.2 : ZMod q) := by
    rw [← hsnd]
    simp [u_pq, v_pq, RingHom.comp_apply]
  simp only [ramanujanSumSemiprime, Matrix.kroneckerMap_apply, primeCombMatrix, he_u, he_v,
    hp1, hq2, sub_eq_zero, Units.ext_iff]

/-- **Theorem 2.1B (Divisor Eigenvalue Spectrum `{1, p, q, p * q}` of `A_p ⊗ A_q`):**
For any zero-sum eigenvectors `v` on `(ZMod p)ˣ` and `w` on `(ZMod q)ˣ`, the
Kronecker–Ramanujan cavity operator `A_p ⊗ A_q` realizes all four divisor eigenvalues
`{1, p, q, p * q}` across the `1`, `(p - 2)`, `(q - 2)`, and `(p - 2)(q - 2)` sectors. -/
theorem kronecker_ramanujan_divisor_eigenvalues (p q : ℕ)
    [hp : Fact p.Prime] [hq : Fact q.Prime]
    {v : (ZMod p)ˣ → ℤ} {w : (ZMod q)ˣ → ℤ}
    (hv : ∑ a : (ZMod p)ˣ, v a = 0) (hw : ∑ b : (ZMod q)ˣ, w b = 0) :
    let G := Matrix.kroneckerMap (· * ·)
      (primeCombMatrix (p : ℤ) (ZMod p)ˣ)
      (primeCombMatrix (q : ℤ) (ZMod q)ˣ)
    G.mulVec (fun _ => 1) = (1 : ℤ) • (fun _ => 1) ∧
    G.mulVec (fun ab => v ab.1) = (p : ℤ) • (fun ab => v ab.1) ∧
    G.mulVec (fun ab => w ab.2) = (q : ℤ) • (fun ab => w ab.2) ∧
    G.mulVec (fun ab => v ab.1 * w ab.2) = ((p : ℤ) * (q : ℤ)) • (fun ab => v ab.1 * w ab.2) := by
  intro G
  have factor_apply : ∀ (f : (ZMod p)ˣ → ℤ) (g : (ZMod q)ˣ → ℤ) (ab : (ZMod p)ˣ × (ZMod q)ˣ),
      G.mulVec (fun xy => f xy.1 * g xy.2) ab =
        ((primeCombMatrix (p : ℤ) (ZMod p)ˣ).mulVec f ab.1) *
        ((primeCombMatrix (q : ℤ) (ZMod q)ˣ).mulVec g ab.2) := by
    intro f g ⟨a, b⟩
    simp only [G, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [mul_mul_mul_comm, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1p := primeCombMatrix_units_eigenvalue_one p
  have h1q := primeCombMatrix_units_eigenvalue_one q
  have hvp := primeCombMatrix_mulVec_zero_sum (p : ℤ) hv
  have hwq := primeCombMatrix_mulVec_zero_sum (q : ℤ) hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ab
    simpa [one_mul] using factor_apply (fun _ => 1) (fun _ => 1) ab |>.trans (by simp [h1p, h1q])
  · ext ab
    simpa [mul_one] using factor_apply v (fun _ => 1) ab |>.trans (by simp [hvp, h1q])
  · ext ab
    simpa [one_mul] using factor_apply (fun _ => 1) w ab |>.trans (by simp [h1p, hwq])
  · ext ab
    have h := factor_apply v w ab
    rw [hvp, hwq] at h
    simpa [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm] using h

/-- **Theorem 2.1C (Universal Trace Formula & `CRG-01` `Tr(G₁₄₃) = 14,400`):**
For primes `p, q`, `Tr(A_p ⊗ A_q) = ((p - 1)(q - 1))²`, evaluating to `14,400` at `(11, 13)`. -/
theorem kronecker_ramanujan_trace (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] :
    Matrix.trace (Matrix.kroneckerMap (· * ·)
      (primeCombMatrix (p : ℤ) (ZMod p)ˣ)
      (primeCombMatrix (q : ℤ) (ZMod q)ˣ)) = (((p - 1) * (q - 1) : ℕ) : ℤ) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, primeCombMatrix, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient,
    Nat.totient_prime hp.out, Nat.totient_prime hq.out, nsmul_eq_mul]
  have hp1 : 1 ≤ p := hp.out.pos
  have hq1 : 1 ≤ q := hq.out.pos
  push_cast [hp1, hq1]
  ring

/-- **Adversarial Linear-Order Null Falsification at `h = 143` (`ALG-2`):**
Verifies `Tr(G₁₄₃) = 14,400` and proves that replacing CRT `(a, b)` indexing of `U₁₄₃`
by sorted linear integer ordering (`u₀ = 1`, `u₁ = 2`) destroys `A₁₀ ⊗ B₁₂` factorization:
at `(0, 1)`, CRT Kronecker gives `10 * (-1) = -10` (`(1, 1)` vs. `(1, 2)`), whereas sorted
linear ordering gives `c₁₄₃(1 - 2) = (-1) * (-1) = +1 ≠ -10`. -/
theorem crg01_trace_and_linear_null_falsification :
    ((11 - 1) * (13 - 1)) ^ 2 = 14400 ∧
    ramanujanSumSemiprime 11 13 ((1 : ZMod 143) - (2 : ZMod 143)) = 1 ∧
    ramanujanSumSemiprime 11 13 ((1 : ZMod 143) - (67 : ZMod 143)) = -10 ∧
    ramanujanSumSemiprime 11 13 ((1 : ZMod 143) - (2 : ZMod 143)) ≠
      ramanujanSumSemiprime 11 13 ((1 : ZMod 143) - (67 : ZMod 143)) := by
  decide

/-! ## 3. `CDTN-01` `U₃₅` 16-Subgroup Lattice, `C₄` Surjectivity & 24-Port Boundary Masks -/

/-- Discrete logarithm base 2 on `(ℤ/5ℤ)ˣ` (`2^0=1, 2^1=2, 2^2=4, 2^3=3`) giving the 4 square
domain boundary walls `0:N, 1:E, 2:S, 3:W` (`ALG-4`). -/
def log2Mod5 (r : ℕ) : ℕ :=
  match r % 5 with
  | 1 => 0
  | 2 => 1
  | 4 => 2
  | 3 => 3
  | _ => 0

/-- Discrete logarithm base 3 on `(ℤ/7ℤ)ˣ` (`3^0=1, 3^1=3, 3^2=2, 3^3=6, 3^4=4, 3^5=5`)
giving the 6 clockwise per-wall boundary port slots `0..5` (`ALG-4`). -/
def log3Mod7 (r : ℕ) : ℕ :=
  match r % 7 with
  | 1 => 0
  | 3 => 1
  | 2 => 2
  | 6 => 3
  | 4 => 4
  | 5 => 5
  | _ => 0

/-- Canonical `CDTN-01` 24-port square boundary port index (`0..23`) for `(wall, clockwise_slot)`:
`W` (`wall = 3`) is ports `0..5` (`5 - slot`), `E` (`wall = 1`) is `6..11` (`6 + slot`),
`N` (`wall = 0`) is `12..17` (`12 + slot`), and `S` (`wall = 2`) is `18..23` (`23 - slot`). -/
def cdtn01PortOfWallSlot (wall slot : ℕ) : ℕ :=
  match wall with
  | 0 => 12 + slot
  | 1 => 6 + slot
  | 2 => 23 - slot
  | _ => 5 - slot

/-- Maps a unit `u ∈ U₃₅` (`1 ≤ u < 35`, `gcd(u, 35) = 1`) to its `CDTN-01` boundary port
`0..23`. -/
def u35ToBoundaryPort (u : ℕ) : ℕ :=
  cdtn01PortOfWallSlot (log2Mod5 u) (log3Mod7 u)

/-- Computes the 24-bit `CDTN-01` boundary subset bitmask for a subgroup `H ⊆ U₃₅`. -/
def cdtn01BoundaryPortMask (H : List ℕ) : ℕ :=
  (H.map u35ToBoundaryPort).eraseDups.foldl (fun acc idx => acc + (1 <<< idx)) 0

/-- Number of distinct `CDTN-01` square perimeter walls (`N, E, S, W`) covered by `H ⊆ U₃₅`. -/
def wallsCoveredU35 (H : List ℕ) : ℕ :=
  (H.map log2Mod5).eraseDups.length

/-- The 24 sorted elements of `U₃₅ = {u ∈ 1..34 | u % 5 ≠ 0 ∧ u % 7 ≠ 0}`. -/
def u35Elements : List ℕ :=
  (List.range 35).filter (fun u => u > 0 && u % 5 != 0 && u % 7 != 0)

/-- Cyclic subgroup `⟨g⟩ ⊆ U₃₅` in canonical sorted order. -/
def cyclicU35 (g : ℕ) : List ℕ :=
  let powers :=
    (List.range 12).foldl (fun (acc, cur) _ => (cur :: acc, (cur * g) % 35)) ([], 1) |>.1
  u35Elements.filter (fun u => powers.contains u)

/-- Product `H₁ · H₂` of two subsets of `U₃₅` in canonical sorted order. -/
def mulSubsetsU35 (H1 H2 : List ℕ) : List ℕ :=
  let prods := H1.flatMap fun a => H2.map fun b => (a * b) % 35
  u35Elements.filter (fun u => prods.contains u)

/-- Subgroup `⟨g₁, g₂⟩ = ⟨g₁⟩ · ⟨g₂⟩ ⊆ U₃₅` in canonical sorted order. -/
def generateSubgroupU35 (g1 g2 : ℕ) : List ℕ :=
  mulSubsetsU35 (cyclicU35 g1) (cyclicU35 g2)

/-- Distinct cyclic subgroups of `U₃₅`. -/
def cyclicSubgroupsU35 : List (List ℕ) :=
  (u35Elements.map cyclicU35).eraseDups

/-- Complete duplicate-free list of all subgroups of `U₃₅`. -/
def allSubgroupsU35 : List (List ℕ) :=
  (cyclicSubgroupsU35.flatMap fun c1 =>
    cyclicSubgroupsU35.map fun c2 => mulSubsetsU35 c1 c2).eraseDups

/-- Boolean predicate verifying that `H ⊆ U₃₅` is a genuine multiplicative subgroup of `U₃₅`. -/
def isValidSubgroupU35 (H : List ℕ) : Bool :=
  H.contains 1 &&
  H.all (fun x => u35Elements.contains x) &&
  (mulSubsetsU35 H H == H) &&
  H.all (fun x => H.any (fun y => (x * y) % 35 == 1))

/-- Subgroups in the `CDTN-01` `24 → 12 → 8 → 4` `C₄`-wall-surjective thinning chain
plus the single-wall `ker π₅` adversarial null subgroup. -/
def subU35Order24 : List ℕ := u35Elements
def subU35Order12 : List ℕ := cyclicU35 17
def subU35Order8 : List ℕ := generateSubgroupU35 8 6
def subU35Order4 : List ℕ := cyclicU35 8
def subU35KerPi5 : List ℕ := u35Elements.filter (fun u => u % 5 == 1)

/-- **Theorem 4.1 (`U₃₅` 16-Subgroup Classification & `C₄`-Wall Surjectivity on `CDTN-01`):**
Machine-verifies in Lean's kernel (`decide`) that:
1. `U₃₅` has `24` units mapping bijectively onto the `24` perimeter ports of `CDTN-01`.
2. `allSubgroupsU35` enumerates `16` distinct valid multiplicative subgroups closed under
   arbitrary additional cyclic generators (exhausting *all* subgroups of `U₃₅`).
3. Exactly `6` of the `16` subgroups are `C₄`-wall-surjective (`wallsCoveredU35 H = 4`), and
   *every* `C₄`-wall-surjective subgroup has order divisible by `4` (`|H| ∈ {4, 8, 12, 24}`).
4. The `24 → 12 → 8 → 4` `C₄`-surjective chain yields the exact 24-bit perimeter port subset
   masks `0xFFFFFF`, `0xA95A95`, `0x909264`, and `0x801060`.
5. The order-`6` kernel subgroup `ker π₅` (`0x03F000`) covers only `1` wall (`N`). -/
theorem u35_subgroup_and_boundary_mask_theorem :
    u35Elements.length = 24 ∧
    (u35Elements.map u35ToBoundaryPort).eraseDups.length = 24 ∧
    allSubgroupsU35.length = 16 ∧
    (allSubgroupsU35.all isValidSubgroupU35 = true) ∧
    (allSubgroupsU35.all (fun H =>
      cyclicSubgroupsU35.all (fun C => allSubgroupsU35.contains (mulSubsetsU35 H C))) = true) ∧
    ((allSubgroupsU35.filter (fun H => wallsCoveredU35 H == 4)).length = 6) ∧
    ((allSubgroupsU35.filter (fun H => wallsCoveredU35 H == 4)).all
      (fun H => H.length % 4 == 0) = true) ∧
    (subU35Order24.length = 24 ∧ wallsCoveredU35 subU35Order24 = 4 ∧
      cdtn01BoundaryPortMask subU35Order24 = 0xFFFFFF) ∧
    (subU35Order12.length = 12 ∧ wallsCoveredU35 subU35Order12 = 4 ∧
      cdtn01BoundaryPortMask subU35Order12 = 0xA95A95) ∧
    (subU35Order8.length = 8 ∧ wallsCoveredU35 subU35Order8 = 4 ∧
      cdtn01BoundaryPortMask subU35Order8 = 0x909264) ∧
    (subU35Order4.length = 4 ∧ wallsCoveredU35 subU35Order4 = 4 ∧
      cdtn01BoundaryPortMask subU35Order4 = 0x801060) ∧
    (subU35KerPi5.length = 6 ∧ wallsCoveredU35 subU35KerPi5 = 1 ∧
      cdtn01BoundaryPortMask subU35KerPi5 = 0x03F000) := by
  decide

/-! ## 4. `C₅` Sector Quotient & `𝔽₁₁` `108°` Golden Clock (`Proposition 4.2`, `ALG-2`) -/

/-- The `C₅` sector map `s(n) = min(n mod 11, 11 - (n mod 11))` on `1..10` (`0` at `0 mod 11`). -/
def sectorMod11 (n : ℕ) : ℕ :=
  let r := n % 11
  if r == 0 then 0 else min r (11 - r)

/-- **Proposition 4.2 (`C₅` Sector Quotient & `108°` `𝔽₁₁` Golden Clock):**
1. At conductor `L₂ = 143 = 11 * 13`, the kernel fiber `K = {u ∈ U₁₄₃ | s(u) = 1}` has exact
   order `24 = |U₃₅|` (index `120 / 24 = 5`).
2. In `ZMod 11`, the golden polynomial `x² - x - 1 = 0` has exact root set `{4, 8}`, where
   `2³ ≡ 8 (mod 11)` (`3/10` of a full turn = `108°`).
3. Iterating `8^m mod 11` for `m = 0..5` drives the exact 5-sector cycle `[1, 3, 2, 5, 4, 1]`. -/
theorem golden_clock_mod11_and_c5_quotient :
    (((List.range 143).filter
      (fun u => u % 11 != 0 && u % 13 != 0 && sectorMod11 u == 1)).length = 24) ∧
    (((List.range 11).filter (fun x => (x * x + 10 * x + 10) % 11 == 0)) = [4, 8]) ∧
    ((2 ^ 3) % 11 = 8) ∧
    ([0, 1, 2, 3, 4, 5].map (fun m => sectorMod11 (8 ^ m)) = [1, 3, 2, 5, 4, 1]) := by
  decide

end PrimorialLean.UnitTori
