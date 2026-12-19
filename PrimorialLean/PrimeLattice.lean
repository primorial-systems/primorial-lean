/-
Copyright (c) 2026 Sebastian Schepis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Schepis
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Prime-Lattice Addressing, Diophantine Comma Hierarchy & Twin-Prime Barrier Laws

Formalizes the public prime-spectral and modular arithmetic foundations across
*Communications I, V, VII* (`surfaceos` Open-Core) and *Schepis–Phillips (`CRG-01 × CDTN-01`)*
§§2–3 (`ALG-2` and `ALG-3`):

1. **Pairwise-Coprime Subharmonic Freedom (`Comm. I`):** Distinct prime channels have zero
   sub-prime overtone commensurabilities (`m * q ≠ n * p` for `0 < m < p`).
2. **Primorial Twist Units & Diophantine Comma Hierarchy (`Comm. V`):** Exact rational ordering
   `1 < 225/224 < 81/80 < 64/63 < 256/243` governing the Rank-2 `{2,3}`, Rank-3 `{2,3,5}`, and
   Rank-4 `{2,3,5,7}` octave guard-bands, plus `T(P₃) = 108` and `P₆ = 30,030` (`PrimorialRingSSM`
   CRT horizon).
3. **`108-Lattice` 5-Layer Radial Score & Mod-2808 / Mod-30,888 Fiber Laws (Prop. 2.3):**
   Universal mod-24 periodicity of `S₁₀₈`, exact 9-shell prime confinement, dynamic phase-gear
   period `lcm(24, 108, 13) = 2808`, and `CRG-01` conductor-143 fiber lift `30,888`.
4. **Twin-Prime `V₄(h)` Midpoint Involution & Universal `480 / 203` Barrier (Thm. 3.1):**
   For every `h = p(p + 2)` (`p ≥ 2`), `f = p + 1` is a nontrivial unit involution in `ZMod h`
   (`f² = 1`, `f ≠ ±1`), and unit-quantum Airy–Talbot detuning pins the diagonal barrier at the
   universal constant `480 / 203` across all twin-prime conductors.
-/

@[expose] public section

namespace PrimorialLean.PrimeLattice

/-! ## 1. Pairwise-Coprime Subharmonic Freedom & Unique Two-Prime Factorization -/

/-- Distinct primes `p ≠ q` have zero sub-`p` harmonic collisions `m * q = n * p`
for `0 < m < p`. -/
theorem coprime_subharmonic_freedom {p q m n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hm0 : 0 < m) (hmp : m < p) :
    m * q ≠ n * p := by
  intro h
  have hdvd : p ∣ m * q := ⟨n, by linarith⟩
  rcases hp.dvd_mul.mp hdvd with hpm | hpq_dvd
  · exact absurd (Nat.le_of_dvd hm0 hpm) (not_le.mpr hmp)
  · rcases (Nat.dvd_prime hq).mp hpq_dvd with hp1 | hp_eq_q
    · exact hp.ne_one hp1
    · exact hpq hp_eq_q

/-- Unique unordered factorization of a product of two primes:
`pa * pb = pc * pd` iff `{pa, pb} = {pc, pd}`. -/
theorem prime_mul_eq_prime_mul_iff {pa pb pc pd : ℕ}
    (ha : pa.Prime) (_hb : pb.Prime) (hc : pc.Prime) (hd : pd.Prime) :
    pa * pb = pc * pd ↔ (pa = pc ∧ pb = pd) ∨ (pa = pd ∧ pb = pc) := by
  constructor
  · intro h
    have hdvd : pa ∣ pc * pd := ⟨pb, h.symm⟩
    rcases ha.dvd_mul.mp hdvd with hac | had
    · rcases (Nat.dvd_prime hc).mp hac with ha1 | rfl
      · exact absurd ha1 ha.ne_one
      · left
        exact ⟨rfl, Nat.mul_left_cancel ha.pos h⟩
    · rcases (Nat.dvd_prime hd).mp had with ha1 | rfl
      · exact absurd ha1 ha.ne_one
      · right
        refine ⟨rfl, Nat.mul_left_cancel ha.pos ?_⟩
        linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Nat.mul_comm _ _

/-! ## 2. Primorial Twist Units, CRT Horizon & Diophantine Comma Hierarchy (`Comm. V`) -/

/-- Primorial constants `P₂ = 6`, `P₃ = 30`, `P₄ = 210`, `P₅ = 2310`, `P₆ = 30,030`. -/
def primorial2 : ℕ := 2 * 3
def primorial3 : ℕ := 2 * 3 * 5
def primorial4 : ℕ := 2 * 3 * 5 * 7
def primorial5 : ℕ := 2 * 3 * 5 * 7 * 11
def primorial6 : ℕ := 2 * 3 * 5 * 7 * 11 * 13

/-- Binary–ternary dispersion twist quantum `T(P₃) = 2² * 3³ = 108` (`Comm. I`). -/
def twistP3 : ℕ := 2 ^ 2 * 3 ^ 3

/-- Higher primorial twist units `T(P₅) = 6,480` and `T(P₆) = 77,760`. -/
def twistP5 : ℕ := 27 * (5 - 1) * (7 - 1) * (11 - 1)
def twistP6 : ℕ := 27 * (5 - 1) * (7 - 1) * (11 - 1) * (13 - 1)

/-- Exact evaluation of primorials, `PrimorialRingSSM` 6-prime CRT period `lcm = 30,030`
(`41 = 2+3+5+7+11+13` ring states), and `T(P₃) φ(P₃) / 3 = 288`. -/
theorem twist_and_totient_invariants :
    primorial3 = 30 ∧ primorial5 = 2310 ∧ primorial6 = 30030 ∧
    (2 + 3 + 5 + 7 + 11 + 13 = 41) ∧
    ([2, 3, 5, 7, 11, 13].foldl Nat.lcm 1 = 30030) ∧
    twistP3 = 108 ∧ Nat.totient primorial3 = 8 ∧
    twistP5 = 6480 ∧ twistP6 = 77760 ∧
    twistP3 * Nat.totient primorial3 / 3 = 288 := by
  decide

/-- Exact Diophantine commas across Rank-2 `{2,3}`, Rank-3 `{2,3,5}`, and Rank-4 `{2,3,5,7}`:
limma `256/243`, syntonic comma `81/80`, septimal comma `64/63`, and septimal kleisma `225/224`. -/
def limma23 : ℚ := (2 : ℚ) ^ 8 / (3 : ℚ) ^ 5
def syntonicComma235 : ℚ := (3 : ℚ) ^ 4 / ((2 : ℚ) ^ 4 * 5)
def septimalComma2357 : ℚ := (2 : ℚ) ^ 6 / ((3 : ℚ) ^ 2 * 7)
def septimalKleisma2357 : ℚ := ((3 : ℚ) ^ 2 * (5 : ℚ) ^ 2) / ((2 : ℚ) ^ 5 * 7)

/-- **Diophantine Octave Comma Hierarchy (`Comm. V`):**
Strict rational ordering `1 < 225/224 < 81/80 < 64/63 < 256/243`, proving why Rank-2 `{2,3}`
maintains the widest octave guard-band (`256/243`) under room-temperature thermal broadening. -/
theorem diophantine_comma_hierarchy :
    limma23 = 256 / 243 ∧
    syntonicComma235 = 81 / 80 ∧
    septimalComma2357 = 64 / 63 ∧
    septimalKleisma2357 = 225 / 224 ∧
    (1 : ℚ) < septimalKleisma2357 ∧
    septimalKleisma2357 < syntonicComma235 ∧
    syntonicComma235 < septimalComma2357 ∧
    septimalComma2357 < limma23 := by
  unfold limma23 syntonicComma235 septimalComma2357 septimalKleisma2357
  norm_num

/-! ## 3. `108-Lattice` 5-Layer Radial Score & Mod-2808 / Mod-30,888 Fiber Laws (Prop. 2.3) -/

/-- Exact 5-layer `{2,3}` architectural radial score `S₁₀₈(n) ∈ ℚ` (`108-Lattice` / `ALG-2`). -/
def S108 (n : ℕ) : ℚ :=
  (((n % 3 : ℕ) : ℚ) / 3 +
   ((n % 2 : ℕ) : ℚ) / 2 +
   (((n / 2) % 3 : ℕ) : ℚ) / 3 +
   (((n / 4) % 2 : ℕ) : ℚ) / 2 +
   (((n / 8) % 3 : ℕ) : ℚ) / 3) / 5

/-- **Universal Mod-24 Radial Periodicity (Prop. 2.3):**
`S₁₀₈(n + 24) = S₁₀₈(n)` for all natural numbers `n`. -/
theorem S108_periodic_24 (n : ℕ) : S108 (n + 24) = S108 n := by
  have h1 : (n + 24) % 3 = n % 3 := by omega
  have h2 : (n + 24) % 2 = n % 2 := by omega
  have h3 : ((n + 24) / 2) % 3 = (n / 2) % 3 := by omega
  have h4 : ((n + 24) / 4) % 2 = (n / 4) % 2 := by omega
  have h5 : ((n + 24) / 8) % 3 = (n / 8) % 3 := by omega
  unfold S108
  rw [h1, h2, h3, h4, h5]

/-- `S₁₀₈(n)` depends strictly on `n % 24`. -/
theorem S108_eq_mod_24 (n : ℕ) : S108 n = S108 (n % 24) := by
  have hdiv : ∀ k r : ℕ, S108 (r + 24 * k) = S108 r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      have : r + 24 * (k + 1) = (r + 24 * k) + 24 := by omega
      rw [this, S108_periodic_24, ih]
  have hn : n = n % 24 + 24 * (n / 24) := by omega
  conv_lhs => rw [hn]
  exact hdiv (n / 24) (n % 24)

/-- The 9 admissible rational radial shells occupied by all prime numbers under `S₁₀₈`:
`{1/6, 1/5, 4/15, 3/10, 1/3, 13/30, 7/15, 1/2, 3/5}` (`S₁₀₈(3) = S₁₀₈(1) = 1/6`). -/
def primeRadialShells : Finset ℚ :=
  {1 / 6, 1 / 5, 4 / 15, 3 / 10, 1 / 3, 13 / 30, 7 / 15, 1 / 2, 3 / 5}

/-- `primeRadialShells` has exact cardinality `9` (matching `108-Lattice` Table 1). -/
theorem card_primeRadialShells : primeRadialShells.card = 9 := by
  norm_num [primeRadialShells]

private lemma prime_mod24_mem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
    p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
  have h2 : p % 2 ≠ 0 := fun h =>
    hp2 ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) |>.resolve_left (by decide)).symm
  have h3 : p % 3 ≠ 0 := fun h =>
    hp3 ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) |>.resolve_left (by decide)).symm
  omega

/-- **Universal 9-Shell Prime Confinement Theorem (`108-Lattice` Table 1 / Prop. 2.3):**
For every prime number `p`, `S₁₀₈(p)` lies in the 9-element finite set `primeRadialShells`. -/
theorem S108_prime_mem_nine_shells {p : ℕ} (hp : p.Prime) :
    S108 p ∈ primeRadialShells := by
  by_cases hp2 : p = 2
  · subst hp2; norm_num [S108, primeRadialShells]
  by_cases hp3 : p = 3
  · subst hp3; norm_num [S108, primeRadialShells]
  rw [S108_eq_mod_24]
  rcases prime_mod24_mem hp hp2 hp3 with h | h | h | h | h | h | h | h <;>
    · rw [h]; norm_num [S108, primeRadialShells]

/-- **Phase-Gear & `CRG-01` Fiber Period Identities (Prop. 2.3):**
Static period `lcm(24, 108) = 216`, dynamic gear-13 period `lcm(24, 108, 13) = 2808`,
and conductor-143 CRT fiber lift `lcm(2808, 143) = 216 * 143 = 30,888`. -/
theorem lattice108_fiber_lcm_laws :
    Nat.lcm 24 108 = 216 ∧
    Nat.lcm (Nat.lcm 24 108) 13 = 2808 ∧
    Nat.lcm 2808 143 = 30888 ∧
    216 * 143 = 30888 := by
  decide

/-- Universal dynamic `mod-2808` and `CRG-01` `mod-30,888` fiber periodicity for all `n : ℕ`. -/
theorem lattice108_dynamic_and_crg01_periodicity (n : ℕ) :
    (S108 (n + 2808), (n + 2808) % 108, (n + 2808) % 13) =
      (S108 n, n % 108, n % 13) ∧
    (S108 (n + 30888), (n + 30888) % 108, (n + 30888) % 143) =
      (S108 n, n % 108, n % 143) := by
  have hs2808 : S108 (n + 2808) = S108 n := by
    rw [S108_eq_mod_24 (n + 2808), S108_eq_mod_24 n]
    congr 1; omega
  have hs30888 : S108 (n + 30888) = S108 n := by
    rw [S108_eq_mod_24 (n + 30888), S108_eq_mod_24 n]
    congr 1; omega
  refine ⟨?_, ?_⟩
  · have h108 : (n + 2808) % 108 = n % 108 := by omega
    have h13 : (n + 2808) % 13 = n % 13 := by omega
    rw [hs2808, h108, h13]
  · have h108 : (n + 30888) % 108 = n % 108 := by omega
    have h143 : (n + 30888) % 143 = n % 143 := by omega
    rw [hs30888, h108, h143]

/-! ## 4. Twin-Prime `V₄(h)` Midpoint Involution & Universal `480 / 203` Barrier (Thm. 3.1) -/

/-- Exact integer identity `(p + 1)² - p(p + 2) = 1` for every twin-prime midpoint `f = p + 1`. -/
theorem twin_midpoint_sq_sub (p : ℤ) : (p + 1) ^ 2 - p * (p + 2) = 1 := by
  ring

/-- **Twin-Prime `V₄(h)` Nontrivial Involution Theorem (Thm. 3.1):**
For every `p ≥ 2` and `h = p(p + 2)`, the arithmetic midpoint `f = p + 1 ∈ ZMod h`
satisfies `f² = 1` while `f ≠ 1` and `f ≠ -1`. -/
theorem twin_midpoint_nontrivial_involution {p : ℕ} (hp : 2 ≤ p) :
    let h := p * (p + 2)
    let f : ZMod h := (p + 1 : ℕ)
    f ^ 2 = 1 ∧ f ≠ 1 ∧ f ≠ -1 := by
  intro h f
  have : NeZero h := ⟨by dsimp [h]; nlinarith⟩
  have hsq : f ^ 2 = 1 := by
    have hnat : (p + 1) ^ 2 = h + 1 := by dsimp [h]; ring
    have hcast : (((p + 1) ^ 2 : ℕ) : ZMod h) = ((h + 1 : ℕ) : ZMod h) :=
      congrArg Nat.cast hnat
    simpa [f, pow_two, ZMod.natCast_self] using hcast
  have hne1 : f ≠ 1 := by
    intro h1
    have hval : f.val = (1 : ZMod h).val := congrArg ZMod.val h1
    have hlt1 : 1 < h := by dsimp [h]; nlinarith
    have hltf : p + 1 < h := by dsimp [h]; nlinarith
    simp only [f, ZMod.val_natCast_of_lt hltf, ZMod.val_one'' hlt1.ne'] at hval
    omega
  have hnem1 : f ≠ -1 := by
    intro hm1
    have hsum : f + 1 = 0 := eq_neg_iff_add_eq_zero.mp hm1
    have hcast : ((p + 2 : ℕ) : ZMod h) = 0 := by
      dsimp [f] at hsum
      push_cast at hsum ⊢
      linear_combination hsum
    have hdvd : h ∣ p + 2 := (ZMod.natCast_eq_zero_iff (p + 2) h).mp hcast
    have hle : h ≤ p + 2 := Nat.le_of_dvd (by omega) hdvd
    dsimp [h] at hle
    nlinarith
  exact ⟨hsq, hne1, hnem1⟩

/-- 1D Airy comb wave energy `u_Airy(f) = (11/20) * F sin²(π f) / (1 + F sin²(π f))` (`ALG-3`). -/
noncomputable def airyComb1D (f : ℝ) (F : ℝ := 52) : ℝ :=
  let s := Real.sin (Real.pi * f)
  (11 / 20 : ℝ) * (F * s ^ 2) / (1 + F * s ^ 2)

/-- Full 2D unit-quantum Airy–Talbot semiprime potential sheet `U_unit(fx, fy; N)` (`ALG-3`). -/
noncomputable def talbotUnitSheet (fx fy N : ℝ) (F : ℝ := 52) : ℝ :=
  let diff := fx * fy - N
  let d2 := diff ^ 2
  airyComb1D fx F + airyComb1D fy F + ((12 / 5 : ℝ) * d2) / (1 + (3 / 200 : ℝ) * d2)

/-- **Universal Twin-Prime Midpoint Barrier Theorem (Thm. 3.1):**
For *every* integer `p ∈ ℤ` (covering `h ∈ {15, 35, 143, 323, 899, 1763, 3599}` and all
arbitrarily large twin-prime semiprimes `h = p(p + 2)`), evaluating `talbotUnitSheet` at the
`V₄(h)` diagonal trap `(f, f) = (p + 1, p + 1)` yields the exact universal constant `480 / 203`. -/
theorem universal_twin_unit_quantum_barrier (p : ℤ) (F : ℝ) :
    talbotUnitSheet ((p + 1 : ℤ) : ℝ) ((p + 1 : ℤ) : ℝ) ((p * (p + 2) : ℤ) : ℝ) F =
      (480 / 203 : ℝ) := by
  unfold talbotUnitSheet airyComb1D
  have hsin : Real.sin (Real.pi * ((p + 1 : ℤ) : ℝ)) = 0 := by
    rw [mul_comm]
    exact Real.sin_int_mul_pi (p + 1)
  have hdiff : (((p + 1 : ℤ) : ℝ) * ((p + 1 : ℤ) : ℝ) - ((p * (p + 2) : ℤ) : ℝ)) = 1 := by
    push_cast; ring
  rw [hsin, hdiff]
  norm_num

end PrimorialLean.PrimeLattice
