/-
Copyright (c) 2026 Sebastian Schepis and Paul Phillips. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Schepis, Paul Phillips
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic
public import PrimorialLean.PrimeLattice

/-!
# Clifford–Hopf `108°` Dodecahedron, Universal `24/96` `ℬ₃` Dilatation & Order-288 Law

Formalizes §5 of *Schepis & Phillips (2026)* (`CRG-01 × CDTN-01`, `ALG-1`, Theorems 5.1–5.3)
and *Communications IV & IX*:

1. **Hurwitz–Icosian Tower `Q₈ ⊂ 2T ⊂ 2I` & Hopf `108°` Pentagonal Dodecahedron (`Theorem 5.1`):**
   Constructs all `120` doubled icosians `2v ∈ ℤ[φ]⁴` (`|Q₈|=8`, `|2T|=24`, `|2I \ 2T|=96`,
   `|2I|=120`) and proves in exact division-free `ℤ[φ]` arithmetic that the Hopf projection
   `x ↦ x v x̄` (`v = (i + j + k)/2`) maps `2I` (`6`-to-`1`) onto Euclid's `20`-vertex, `30`-edge,
   `3`-regular pentagonal dodecahedron whose adjacent edge pairs meet at `cos 108° = (1 - φ)/2`.
2. **Universal `24/96` Fibonacci `ℬ₃` Worldline Dilatation & Thurston Trichotomy (`Theorem 5.2`):**
   Proves *for every `n ≥ 1`* (`n ∈ ℕ` to `∞`) that under the pseudo-Anosov figure-eight 3-braid
   matrix `M = [[5, 3], [3, 2]]`:
   - all `24` Hurwitz nucleus vertices (`2T`) evaluate identically to `F_{8n+1}`, and
   - all `96` golden boundary vertices (`2I \ 2T`) evaluate identically to `F_{8n-1}`,
   whereas reducible parabolic shear `[[1, 2], [0, 1]]` freezes `2T` at `1` while growing
   `2I \ 2T` quadratically as `1 - n + 2n²` for all `n ∈ ℕ`, and elliptic trefoil
   `[[0, -1], [1, 1]]` is strictly periodic of period `6` (`M⁶ = I₂`).
3. **Riley Figure-Eight Knot Relation, Bianchi Index `12` & Order-`288` Law (`Theorem 5.3`):**
   Proves Riley's figure-eight Wirtinger relation `[x, y⁻¹] x = y [x, y⁻¹]` in `SL(2, ℤ[ω])`,
   verifies the closed transitive 12-coset representation of Swan–Fine's `PSL(2, ℤ[ω])` over
   `Γ_{4₁} = ⟨T, S U S⁻¹⟩`, enumerates the `288`-element chiral Hurwitz `SO(4)` rotation group
   `(2T × 2T)/{±(1,1)}`, and locks `288 = 24 * 12 = T(P₃) φ(P₃) / 3`.
-/

@[expose] public section

namespace PrimorialLean.CliffordHopf

open PrimorialLean.PrimeLattice

/-! ## 1. Exact `ℤ[φ]` (`φ² = φ + 1`) & Doubled Quaternionic Arithmetic for `Q₈ ⊂ 2T ⊂ 2I` -/

/-- Exact integer golden ring `ℤ[φ]` represented as `(r, s)` for `r + s φ` with `φ² = φ + 1`. -/
abbrev ZPhi := ℤ × ℤ

def zphiAdd (u v : ZPhi) : ZPhi := (u.1 + v.1, u.2 + v.2)
def zphiSub (u v : ZPhi) : ZPhi := (u.1 - v.1, u.2 - v.2)
def zphiNeg (u : ZPhi) : ZPhi := (-u.1, -u.2)
def zphiMul (u v : ZPhi) : ZPhi :=
  (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1 + u.2 * v.2)
def zphiScale (c : ℤ) (u : ZPhi) : ZPhi := (c * u.1, c * u.2)

/-- Doubled quaternion `2q ∈ ℤ[φ]⁴` represented by 4 coordinates `(w, x, y, z)`. -/
structure QuatZPhi where
  w : ZPhi
  x : ZPhi
  y : ZPhi
  z : ZPhi
  deriving DecidableEq, Repr, Inhabited

/-- Standard unscaled quaternion product on `ℤ[φ]⁴` (so `(2q₁) * (2q₂) = 4(q₁ q₂)`). -/
def quatMulRaw (a b : QuatZPhi) : QuatZPhi where
  w := zphiSub (zphiSub (zphiSub (zphiMul a.w b.w) (zphiMul a.x b.x))
        (zphiMul a.y b.y)) (zphiMul a.z b.z)
  x := zphiSub (zphiAdd (zphiAdd (zphiMul a.w b.x) (zphiMul a.x b.w))
        (zphiMul a.y b.z)) (zphiMul a.z b.y)
  y := zphiAdd (zphiAdd (zphiSub (zphiMul a.w b.y) (zphiMul a.x b.z))
        (zphiMul a.y b.w)) (zphiMul a.z b.x)
  z := zphiAdd (zphiSub (zphiAdd (zphiMul a.w b.z) (zphiMul a.x b.y))
        (zphiMul a.y b.x)) (zphiMul a.z b.w)

def quatConj (a : QuatZPhi) : QuatZPhi :=
  ⟨a.w, zphiNeg a.x, zphiNeg a.y, zphiNeg a.z⟩

def quatSub (a b : QuatZPhi) : QuatZPhi :=
  ⟨zphiSub a.w b.w, zphiSub a.x b.x, zphiSub a.y b.y, zphiSub a.z b.z⟩

/-- `ℤ[φ]`-valued Euclidean dot product matching `Quat.dot`. -/
def quatDot (a b : QuatZPhi) : ZPhi :=
  zphiAdd (zphiAdd (zphiAdd (zphiMul a.w b.w) (zphiMul a.x b.x))
    (zphiMul a.y b.y)) (zphiMul a.z b.z)

def quatNormSq (a : QuatZPhi) : ZPhi := quatDot a a

def quatCoords (a : QuatZPhi) : List ZPhi := [a.w, a.x, a.y, a.z]

/-- Quadratic coordinate invariant `(∑ a_i², ∑ a_i b_i, ∑ b_i²)` of a doubled quaternion. -/
def quadProfile (q : QuatZPhi) : ℤ × ℤ × ℤ :=
  (quatCoords q).foldl (fun (sa, sab, sb) (a, b) =>
    (sa + a ^ 2, sab + a * b, sb + b ^ 2)) (0, 0, 0)

/-- The `8` doubled axial `Q₈` units `(±2, 0, 0, 0)` and permutations. -/
def doubledQ8 : List QuatZPhi :=
  let z : ZPhi := (0, 0)
  [⟨(-2, 0), z, z, z⟩, ⟨(2, 0), z, z, z⟩,
   ⟨z, (-2, 0), z, z⟩, ⟨z, (2, 0), z, z⟩,
   ⟨z, z, (-2, 0), z⟩, ⟨z, z, (2, 0), z⟩,
   ⟨z, z, z, (-2, 0)⟩, ⟨z, z, z, (2, 0)⟩]

/-- The `16` doubled odd-half Hurwitz units `(±1, ±1, ±1, ±1)`. -/
def doubledHurwitzHalf : List QuatZPhi :=
  let signs : List ℤ := [-1, 1]
  signs.flatMap fun s0 =>
    signs.flatMap fun s1 =>
      signs.flatMap fun s2 =>
        signs.map fun s3 =>
          ⟨(s0, 0), (s1, 0), (s2, 0), (s3, 0)⟩

/-- All `24` doubled binary tetrahedral Hurwitz nucleus elements `2T = Q₈ ∪ S_sh`. -/
def doubled2T : List QuatZPhi :=
  doubledQ8 ++ doubledHurwitzHalf

/-- The `12` even permutations of `{0, 1, 2, 3}` (`A₄`). -/
def evenPerms4 : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2], [1, 0, 3, 2],
   [1, 2, 0, 3], [1, 3, 2, 0], [2, 0, 1, 3], [2, 3, 0, 1],
   [2, 1, 3, 0], [3, 0, 2, 1], [3, 1, 0, 2], [3, 2, 1, 0]]

/-- The `96` doubled golden H-boundary vertices `2I \ 2T` (even permutations of
`(±φ⁻¹, ±1, ±φ, 0)` where `φ⁻¹ = -1 + φ`). -/
def doubledBoundary96 : List QuatZPhi :=
  let signs : List ℤ := [-1, 1]
  let placePerm (p : List ℕ) (vals : List ZPhi) : QuatZPhi :=
    let getSlot (slot : ℕ) : ZPhi :=
      match p.zip vals |>.find? (fun pv => pv.1 == slot) with
      | some (_, v) => v
      | none => (0, 0)
    ⟨getSlot 0, getSlot 1, getSlot 2, getSlot 3⟩
  (evenPerms4.flatMap fun p =>
    signs.flatMap fun s0 =>
      signs.flatMap fun s1 =>
        signs.map fun s2 =>
          placePerm p [zphiScale s0 (-1, 1), zphiScale s1 (1, 0), zphiScale s2 (0, 1), (0, 0)])

/-- All `120` doubled 600-cell icosians `2I = 2T ⊔ (2I \ 2T)`. -/
def doubled2I : List QuatZPhi :=
  doubled2T ++ doubledBoundary96

/-! ## 2. Theorem 5.1: Hopf `108°` Pentagonal Dodecahedral Closure -/

/-- Scaled Hopf map `X ↦ X (2 v) X̄ = 8 (x v x̄)` for `2v = (0, 1, 1, 1)`. -/
def hopfMapScaled8 (x : QuatZPhi) : QuatZPhi :=
  let im2 : QuatZPhi := ⟨(0, 0), (1, 0), (1, 0), (1, 0)⟩
  quatMulRaw (quatMulRaw x im2) (quatConj x)

/-- Canonical `20` Euclid pentagonal dodecahedron vertices (scaled by `8`):
`8` inscribed cube vertices `(0, ±4, ±4, ±4)` and `12` golden-rectangle vertices given by cyclic
permutations of `(0, 0, ±4φ, ±4φ⁻¹)` (`4φ = (0, 4)`, `4φ⁻¹ = (-4, 4)`). -/
def canonicalHopfDodecahedron20 : List QuatZPhi :=
  [⟨(0, 0), (-4, 0), (-4, 0), (-4, 0)⟩,
   ⟨(0, 0), (-4, 0), (-4, 0), (4, 0)⟩,
   ⟨(0, 0), (-4, 0), (4, 0), (-4, 0)⟩,
   ⟨(0, 0), (-4, 0), (4, 0), (4, 0)⟩,
   ⟨(0, 0), (-4, 4), (0, 0), (0, -4)⟩,
   ⟨(0, 0), (-4, 4), (0, 0), (0, 4)⟩,
   ⟨(0, 0), (0, -4), (-4, 4), (0, 0)⟩,
   ⟨(0, 0), (0, -4), (4, -4), (0, 0)⟩,
   ⟨(0, 0), (0, 0), (0, -4), (-4, 4)⟩,
   ⟨(0, 0), (0, 0), (0, -4), (4, -4)⟩,
   ⟨(0, 0), (0, 0), (0, 4), (-4, 4)⟩,
   ⟨(0, 0), (0, 0), (0, 4), (4, -4)⟩,
   ⟨(0, 0), (0, 4), (-4, 4), (0, 0)⟩,
   ⟨(0, 0), (0, 4), (4, -4), (0, 0)⟩,
   ⟨(0, 0), (4, -4), (0, 0), (0, -4)⟩,
   ⟨(0, 0), (4, -4), (0, 0), (0, 4)⟩,
   ⟨(0, 0), (4, 0), (-4, 0), (-4, 0)⟩,
   ⟨(0, 0), (4, 0), (-4, 0), (4, 0)⟩,
   ⟨(0, 0), (4, 0), (4, 0), (-4, 0)⟩,
   ⟨(0, 0), (4, 0), (4, 0), (4, 0)⟩]

/-- Verifies that `canonicalHopfDodecahedron20` is a `20`-vertex, `30`-edge, `3`-regular graph
whose every adjacent edge pair `e₁, e₂` meets at `cos 108° = (1 - φ)/2`. -/
def verifyDodecahedron108Geometry (pts : List QuatZPhi) : Bool :=
  let maxDot : ZPhi := (-16, 32)
  let ptsDistinct := pts.eraseDups.length == 20 && pts.length == 20
  let checkVertex (p0 : QuatZPhi) : Bool :=
    match pts.filter (fun pj => pj != p0 && quatDot p0 pj == maxDot) with
    | [p1, p2, p3] =>
      let e1 := quatSub p1 p0
      let e2 := quatSub p2 p0
      let e3 := quatSub p3 p0
      let okPair (a b : QuatZPhi) : Bool :=
        let nsq := quatNormSq a
        nsq != (0, 0) && zphiScale 2 (quatDot a b) == zphiMul (1, -1) nsq
      okPair e1 e2 && okPair e1 e3 && okPair e2 e3
    | _ => false
  ptsDistinct && pts.all checkVertex

/-- Verifies in one linear `foldl` pass that `hopfMapScaled8` projects all `120` elements of
`doubled2I` (`6`-to-`1`) onto `canonicalHopfDodecahedron20`. -/
def verifyHopfFibreProjection6To1 : Bool :=
  let addHit (counts : List (QuatZPhi × ℕ)) (p : QuatZPhi) : List (QuatZPhi × ℕ) :=
    counts.map fun (q, c) => if p == q then (q, c + 1) else (q, c)
  let initCounts := canonicalHopfDodecahedron20.map fun p => (p, 0)
  let finalCounts := doubled2I.foldl (fun acc x => addHit acc (hopfMapScaled8 x)) initCounts
  finalCounts.all (fun (_, c) => c == 6)

/-- Distinctness certificate for the `120` elements of `doubled2I` (`24 + 4 × 24`). -/
def verifyBoundary96Buckets (bd : List QuatZPhi) : Bool :=
  (bd.filter fun q => q.w == (0, 0)).eraseDups.length == 24 &&
  (bd.filter fun q => q.x == (0, 0)).eraseDups.length == 24 &&
  (bd.filter fun q => q.y == (0, 0)).eraseDups.length == 24 &&
  (bd.filter fun q => q.z == (0, 0)).eraseDups.length == 24

def verifyDoubled2IDistinct120 : Bool :=
  doubled2T.eraseDups.length == 24 && verifyBoundary96Buckets doubledBoundary96

/-- **Theorem 5.1 (Hopf `108°` Pentagonal Dodecahedral Closure, `ALG-1`):**
`2I` splits into `24` Hurwitz nucleus elements and `96` golden boundary elements (`120` distinct
elements total), and `hopfMapScaled8` projects `2I` (`6`-to-`1`) onto Euclid's `20`-vertex,
`30`-edge, `3`-regular pentagonal dodecahedron (`canonicalHopfDodecahedron20`) with exact `108°`
bond angles (`cos θ = (1 - φ)/2`). -/
theorem hopf_108deg_pentagonal_dodecahedron :
    doubled2T.length = 24 ∧
    doubledBoundary96.length = 96 ∧
    doubled2I.length = 120 ∧
    verifyDoubled2IDistinct120 = true ∧
    verifyDodecahedron108Geometry canonicalHopfDodecahedron20 = true ∧
    verifyHopfFibreProjection6To1 = true := by
  decide

/-! ## 3. Theorem 5.2: Universal (`∀ n ≥ 1`) `24/96` Fibonacci `ℬ₃` Dilatation & Trichotomy -/

/-- Integer-valued Fibonacci sequence `fibZ k = (Nat.fib k : ℤ)`. -/
def fibZ (k : ℕ) : ℤ := (Nat.fib k : ℤ)

private lemma fibZ_add_two (k : ℕ) : fibZ (k + 2) = fibZ (k + 1) + fibZ k := by
  simp only [fibZ, Nat.fib_add_two, Nat.cast_add, add_comm]

/-- Fundamental Fibonacci matrix `F = [[1, 1], [1, 0]]`. -/
def fibMat : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

/-- Pseudo-Anosov figure-eight 3-braid Burau/worldline matrix `M = (σ₁ σ₂⁻¹)² = [[5, 3], [3, 2]]`
(`Tr M = 7 > 2`, `det M = 1`). -/
def fig8Mat : Matrix (Fin 2) (Fin 2) ℤ := !![5, 3; 3, 2]

/-- Reducible parabolic shear 3-braid foil `σ₁² = [[1, 2], [0, 1]]` (`Tr = 2`). -/
def parabShearMat : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 1]

/-- Elliptic trefoil 3-braid foil `σ₁ σ₂ = [[0, -1], [1, 1]]` (`|Tr| = 1 < 2`). -/
def ellipticTrefoilMat : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 1]

/-- `fig8Mat` is the exact fourth power of `fibMat`: `[[5, 3], [3, 2]] = [[1, 1], [1, 0]]⁴`. -/
theorem fig8Mat_eq_fibMat_pow_four : fig8Mat = fibMat ^ 4 := by
  decide

/-- Closed-form matrix powers of `fibMat` for all `m ∈ ℕ`. -/
theorem fibMat_pow_succ (m : ℕ) :
    fibMat ^ (m + 1) = !![fibZ (m + 2), fibZ (m + 1); fibZ (m + 1), fibZ m] := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fibMat, Matrix.mul_apply, Fin.sum_univ_two, fibZ_add_two]

/-- d'Ocagne sum-of-squares identity `F_{m+1}² + F_m² = F_{2m+1}` for all `m ∈ ℕ`. -/
theorem fibZ_sq_add_sq (m : ℕ) :
    fibZ (m + 1) ^ 2 + fibZ m ^ 2 = fibZ (2 * m + 1) := by
  cases m with
  | zero => decide
  | succ k =>
    have hmul : fibMat ^ (k + 1) * fibMat ^ (k + 1) = fibMat ^ ((2 * k + 1) + 1) := by
      rw [← pow_add]; congr 1; omega
    have h00 := congrArg (fun M => M 0 0) hmul
    rw [fibMat_pow_succ k, fibMat_pow_succ (2 * k + 1)] at h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00
    have hidx : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    rw [← hidx]
    linarith

/-- Adjacent-even Fibonacci identity `F_{k+4} + F_{k+2} + F_k = 4 F_{k+2}` for all `k ∈ ℕ`. -/
theorem fibZ_add_four_add_two_add_eq_four_mul (k : ℕ) :
    fibZ (k + 4) + fibZ (k + 2) + fibZ k = 4 * fibZ (k + 2) := by
  have h1 := fibZ_add_two (k + 2)
  have h2 := fibZ_add_two (k + 1)
  have h3 := fibZ_add_two k
  linarith

/-- Apply a `2 × 2` integer matrix `M` coordinate-wise to the `(a, b)` pairs of a doubled
quaternion `q ∈ (ℤ × ℤ)⁴`, returning the unnormalized integer squared Euclidean norm. -/
def braidRawEnergy (M : Matrix (Fin 2) (Fin 2) ℤ) (q : QuatZPhi) : ℤ :=
  (quatCoords q).foldl (fun acc (a, b) =>
    let a' := M 0 0 * a + M 0 1 * b
    let b' := M 1 0 * a + M 1 1 * b
    acc + (a' ^ 2 + b' ^ 2)) 0

/-- Expresses `braidRawEnergy M q` strictly in terms of `M` and `quadProfile q`. -/
theorem braidRawEnergy_eq_of_quadProfile (M : Matrix (Fin 2) (Fin 2) ℤ) (q : QuatZPhi) :
    let (sa, sab, sb) := quadProfile q
    braidRawEnergy M q =
      (M 0 0 ^ 2 + M 1 0 ^ 2) * sa +
      2 * (M 0 0 * M 0 1 + M 1 0 * M 1 1) * sab +
      (M 0 1 ^ 2 + M 1 1 ^ 2) * sb := by
  rcases q with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
  simp only [quadProfile, braidRawEnergy, quatCoords, List.foldl]
  ring

/-- Every vertex in `2T` has `quadProfile = (4, 0, 0)` and every vertex in `2I \ 2T` has
`quadProfile = (2, -1, 2)`. -/
theorem quadProfile_2T_and_boundary96 :
    (∀ q ∈ doubled2T, quadProfile q = (4, 0, 0)) ∧
    (∀ q ∈ doubledBoundary96, quadProfile q = (2, -1, 2)) := by
  decide

/-- **Theorem 5.2A (Universal `24/96` Figure-Eight `ℬ₃` Fibonacci Worldline Dilatation):**
For *every* positive braid iteration `n ≥ 1` (`n ∈ ℕ` to `∞`):
- Every Hurwitz nucleus vertex `q ∈ 2T` (`24` vertices) has exact integer energy
  `braidRawEnergy (fig8Mat ^ n) q = 4 * F_{8n+1}` (normalized `/ 4` equals `F_{8n+1}`).
- Every golden H-boundary vertex `q ∈ 2I \ 2T` (`96` vertices) has exact integer energy
  `braidRawEnergy (fig8Mat ^ n) q = 4 * F_{8n-1}` (normalized `/ 4` equals `F_{8n-1}`). -/
theorem universal_600cell_fibonacci_dilatation {n : ℕ} (hn : 1 ≤ n) :
    (∀ q ∈ doubled2T, braidRawEnergy (fig8Mat ^ n) q = 4 * fibZ (8 * n + 1)) ∧
    (∀ q ∈ doubledBoundary96, braidRawEnergy (fig8Mat ^ n) q = 4 * fibZ (8 * n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_of_le' hn
  have hpow : fig8Mat ^ (k + 1) =
      !![fibZ (4 * k + 5), fibZ (4 * k + 4); fibZ (4 * k + 4), fibZ (4 * k + 3)] := by
    rw [fig8Mat_eq_fibMat_pow_four, ← pow_mul]
    have h4 : 4 * (k + 1) = (4 * k + 3) + 1 := by omega
    rw [h4, fibMat_pow_succ (4 * k + 3)]
  rcases quadProfile_2T_and_boundary96 with ⟨h2T, h96⟩
  constructor
  · intro q hq
    have hE := braidRawEnergy_eq_of_quadProfile (fig8Mat ^ (k + 1)) q
    rw [h2T q hq] at hE
    rw [hpow] at hE ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hE
    have hsq := fibZ_sq_add_sq (4 * k + 4)
    have hidx1 : 4 * k + 4 + 1 = 4 * k + 5 := by omega
    have hidx2 : 2 * (4 * k + 4) + 1 = 8 * (k + 1) + 1 := by omega
    rw [hidx1, hidx2] at hsq
    linarith
  · intro q hq
    have hE := braidRawEnergy_eq_of_quadProfile (fig8Mat ^ (k + 1)) q
    rw [h96 q hq] at hE
    rw [hpow] at hE ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hE
    have hAB : fibZ (4 * k + 5) - fibZ (4 * k + 4) = fibZ (4 * k + 3) := by
      have := fibZ_add_two (4 * k + 3)
      have i1 : 4 * k + 3 + 2 = 4 * k + 5 := by omega
      have i2 : 4 * k + 3 + 1 = 4 * k + 4 := by omega
      rw [i1, i2] at this; linarith
    have hBC : fibZ (4 * k + 4) - fibZ (4 * k + 3) = fibZ (4 * k + 2) := by
      have := fibZ_add_two (4 * k + 2)
      have i1 : 4 * k + 2 + 2 = 4 * k + 4 := by omega
      have i2 : 4 * k + 2 + 1 = 4 * k + 3 := by omega
      rw [i1, i2] at this; linarith
    have halg :
        (fibZ (4 * k + 5) ^ 2 + fibZ (4 * k + 4) ^ 2) * 2 +
        2 * (fibZ (4 * k + 5) * fibZ (4 * k + 4) + fibZ (4 * k + 4) * fibZ (4 * k + 3)) * (-1) +
        (fibZ (4 * k + 4) ^ 2 + fibZ (4 * k + 3) ^ 2) * 2 =
        (fibZ (4 * k + 5) ^ 2 + fibZ (4 * k + 4) ^ 2) +
        (fibZ (4 * k + 4) ^ 2 + fibZ (4 * k + 3) ^ 2) +
        ((fibZ (4 * k + 5) - fibZ (4 * k + 4)) ^ 2 +
         (fibZ (4 * k + 4) - fibZ (4 * k + 3)) ^ 2) := by ring
    rw [halg, hAB, hBC] at hE
    have s1 := fibZ_sq_add_sq (4 * k + 4)
    have s2 := fibZ_sq_add_sq (4 * k + 3)
    have s3 := fibZ_sq_add_sq (4 * k + 2)
    have j1 : 4 * k + 4 + 1 = 4 * k + 5 := by omega
    have j2 : 4 * k + 3 + 1 = 4 * k + 4 := by omega
    have j3 : 4 * k + 2 + 1 = 4 * k + 3 := by omega
    rw [j1] at s1; rw [j2] at s2; rw [j3] at s3
    rw [s1, s2, s3] at hE
    have hfour := fibZ_add_four_add_two_add_eq_four_mul (8 * k + 5)
    have m1 : 8 * k + 5 + 4 = 2 * (4 * k + 4) + 1 := by omega
    have m2 : 8 * k + 5 + 2 = 2 * (4 * k + 3) + 1 := by omega
    have m3 : 8 * k + 5 = 2 * (4 * k + 2) + 1 := by omega
    have m4 : 8 * (k + 1) - 1 = 8 * k + 5 + 2 := by omega
    rw [← m1, ← m2, ← m3] at hE
    rw [m4]
    linarith

/-- **Theorem 5.2B (Thurston 3-Braid Trichotomy Falsification Controls — Universal `∀ n ∈ ℕ`):**
1. **Parabolic Shear Null (`σ₁²`):** For *all* `n ∈ ℕ`, `parabShearMat ^ n = [[1, 2n], [0, 1]]`,
   freezing every `2T` vertex at normalized energy `1` (`raw = 4`) while growing every `2I \ 2T`
   boundary vertex quadratically as `1 - n + 2n²`.
2. **Elliptic Trefoil Null (`σ₁ σ₂`):** `ellipticTrefoilMat ^ 6 = 1`
   (strictly periodic of period `6` for all `n ∈ ℕ`). -/
theorem thurston_trichotomy_parabolic_and_elliptic_foils :
    (∀ n : ℕ, parabShearMat ^ n = !![1, 2 * (n : ℤ); 0, 1]) ∧
    (∀ n : ℕ, ∀ q ∈ doubled2T, braidRawEnergy (parabShearMat ^ n) q = 4 * 1) ∧
    (∀ n : ℕ, ∀ q ∈ doubledBoundary96,
      braidRawEnergy (parabShearMat ^ n) q = 4 * (1 - (n : ℤ) + 2 * (n : ℤ) ^ 2)) ∧
    ellipticTrefoilMat ^ 6 = 1 := by
  have hpar : ∀ n : ℕ, parabShearMat ^ n = !![1, 2 * (n : ℤ); 0, 1] := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [parabShearMat, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  rcases quadProfile_2T_and_boundary96 with ⟨h2T, h96⟩
  refine ⟨hpar, ?_, ?_, by decide⟩
  · intro n q hq
    have hE := braidRawEnergy_eq_of_quadProfile (parabShearMat ^ n) q
    rw [h2T q hq] at hE
    rw [hpar n] at hE ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hE
    linarith
  · intro n q hq
    have hE := braidRawEnergy_eq_of_quadProfile (parabShearMat ^ n) q
    rw [h96 q hq] at hE
    rw [hpar n] at hE ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hE
    linear_combination hE

/-! ## 4. Theorem 5.3: Riley Figure-Eight Wirtinger Relation, Bianchi Index `12` & Order `288` -/

/-- Eisenstein integer ring `ℤ[ω]` (`ω² + ω + 1 = 0`) represented as `(a, b)` for `a + b ω`. -/
abbrev ZOmega := ℤ × ℤ

def zomAdd (u v : ZOmega) : ZOmega := (u.1 + v.1, u.2 + v.2)
def zomNeg (u : ZOmega) : ZOmega := (-u.1, -u.2)
def zomMul (u v : ZOmega) : ZOmega :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 - u.2 * v.2)

abbrev Mat2ZOmega := (ZOmega × ZOmega) × (ZOmega × ZOmega)

def mat2ZomMul (A B : Mat2ZOmega) : Mat2ZOmega :=
  ((zomAdd (zomMul A.1.1 B.1.1) (zomMul A.1.2 B.2.1),
    zomAdd (zomMul A.1.1 B.1.2) (zomMul A.1.2 B.2.2)),
   (zomAdd (zomMul A.2.1 B.1.1) (zomMul A.2.2 B.2.1),
    zomAdd (zomMul A.2.1 B.1.2) (zomMul A.2.2 B.2.2)))

/-- Exact inverse for unimodular (`det = 1`) `2 × 2` matrices over `ℤ[ω]`. -/
def mat2ZomInvSL2 (A : Mat2ZOmega) : Mat2ZOmega :=
  ((A.2.2, zomNeg A.1.2), (zomNeg A.2.1, A.1.1))

def rileyS : Mat2ZOmega := (((0, 0), (-1, 0)), ((1, 0), (0, 0)))
def rileyT : Mat2ZOmega := (((1, 0), (1, 0)), ((0, 0), (1, 0)))
def rileyU : Mat2ZOmega := (((1, 0), (0, 1)), ((0, 0), (1, 0)))

/-- **Theorem 5.3A (Riley Figure-Eight Knot Wirtinger Relation in `SL(2, ℤ[ω])`):**
`x = T` and `y = S U S⁻¹` satisfy `[x, y⁻¹] x = y [x, y⁻¹]`. -/
theorem riley_figure_eight_wirtinger :
    let x := rileyT
    let y := mat2ZomMul (mat2ZomMul rileyS rileyU) (mat2ZomInvSL2 rileyS)
    let w := mat2ZomMul (mat2ZomMul x (mat2ZomInvSL2 y))
              (mat2ZomMul (mat2ZomInvSL2 x) y)
    mat2ZomMul w x = mat2ZomMul y w := by
  decide

/-- Explicit 12-coset permutation representation of Swan–Fine's `PSL(2, ℤ[ω])` generators
`(S, T, U, J)` on `Fin 12` (`0..11`) corresponding to `PSL(2, ℤ[ω]) / Γ_{4₁}`. -/
def bianchiPermS : List ℕ := [1, 0, 8, 11, 5, 4, 7, 6, 2, 10, 9, 3]
def bianchiPermT : List ℕ := [0, 4, 2, 5, 3, 1, 10, 8, 6, 9, 7, 11]
def bianchiPermU : List ℕ := [2, 1, 11, 3, 4, 5, 8, 10, 7, 0, 6, 9]
def bianchiPermJ : List ℕ := [3, 7, 4, 6, 10, 8, 0, 11, 9, 5, 2, 1]

/-- Pure-kernel certificate verifying that `(bianchiPermS..J)` defines a valid, transitive
12-coset permutation action of Swan–Fine's `PSL(2, ℤ[ω])` whose point-0 stabilizer contains
Riley's figure-eight knot group `Γ_{4₁} = ⟨T, S U S⁻¹⟩` (while rejecting `U : 0 ↦ 2 ≠ 0`). -/
def verifyBianchiIndex12CosetAction : Bool :=
  let perms := [bianchiPermS, bianchiPermT, bianchiPermU, bianchiPermJ]
  let isBij12 (p : List ℕ) : Bool :=
    p.length == 12 && (List.range 12).all (fun k => p.contains k)
  let invPerm (p : List ℕ) : List ℕ :=
    (List.range 12).map fun y =>
      match (p.zipIdx).find? (fun (val, _) => val == y) with
      | some (_, idx) => idx
      | none => 0
  let sInv := invPerm bianchiPermS
  let tInv := invPerm bianchiPermT
  let uInv := invPerm bianchiPermU
  let jInv := invPerm bianchiPermJ
  let genPerm : ℕ → List ℕ
    | 0 => bianchiPermS
    | 1 => sInv
    | 2 => bianchiPermT
    | 3 => tInv
    | 4 => bianchiPermU
    | 5 => uInv
    | 6 => bianchiPermJ
    | _ => jInv
  let traceWord (x0 : ℕ) (w : List ℕ) : ℕ :=
    w.foldl (fun c g => (genPerm g).getD c 0) x0
  let rels : List (List ℕ) :=
    [[0, 1], [2, 3], [4, 5], [6, 7],
     [0, 0],
     [0, 2, 0, 2, 0, 2],
     [6, 6, 6],
     [0, 6, 0, 6],
     [0, 4, 6, 0, 4, 6, 0, 4, 6],
     [0, 6, 6, 4, 0, 6, 6, 4, 0, 6, 6, 4],
     [2, 4, 3, 5],
     [6, 2, 7, 4, 2],
     [6, 4, 7, 3]]
  let allBijective := perms.all isBij12
  let allRelatorsHold :=
    (List.range 12).all fun c => rels.all fun w => traceWord c w == c
  let rileyFixesZero :=
    traceWord 0 [2] == 0 && traceWord 0 [0, 4, 1] == 0
  let cuspUFailsZero :=
    traceWord 0 [4] != 0
  let stepOrbit (orb : List ℕ) : List ℕ :=
    (orb ++ orb.flatMap (fun c => (List.range 8).map (fun g => (genPerm g).getD c 0))).eraseDups
  let orbit0 := (List.range 6).foldl (fun acc _ => stepOrbit acc) [0]
  let transitive12 := (List.range 12).all (fun c => orbit0.contains c) && orbit0.length == 12
  allBijective && allRelatorsHold && rileyFixesZero && cuspUFailsZero && transitive12

/-- Enumerates the exact chiral Hurwitz `SO(4)` rotation group `(2T × 2T)/{±(1,1)}` on the 24-cell
via antipode-gauge-fixed `SO(3)` conjugation injectivity (`12`) and first-column bijectivity
(`24`). -/
def chiralHurwitzSO4Order : ℕ :=
  let twoTInt : List (ℤ × ℤ × ℤ × ℤ) :=
    [(-2, 0, 0, 0), (2, 0, 0, 0), (0, -2, 0, 0), (0, 2, 0, 0),
     (0, 0, -2, 0), (0, 0, 2, 0), (0, 0, 0, -2), (0, 0, 0, 2)] ++
    ([-1, 1].flatMap fun s0 =>
      [-1, 1].flatMap fun s1 =>
        [-1, 1].flatMap fun s2 =>
          [-1, 1].map fun s3 => (s0, s1, s2, s3))
  let isPosGauge : (ℤ × ℤ × ℤ × ℤ) → Bool
    | (w, x, y, z) =>
      if w != 0 then w > 0
      else if x != 0 then x > 0
      else if y != 0 then y > 0
      else z > 0
  let right12 := twoTInt.filter isPosGauge
  let qmul2 (a b : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
    let (w1, x1, y1, z1) := a
    let (w2, x2, y2, z2) := b
    ((w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2) / 2,
     (w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2) / 2,
     (w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2) / 2,
     (w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2) / 2)
  let basis3 : List (ℤ × ℤ × ℤ × ℤ) :=
    [(0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)]
  let twoTDistinct := twoTInt.eraseDups.length == 24
  let right12Cover := right12.length == 12 &&
    right12.all fun (w, x, y, z) =>
      twoTInt.contains (w, x, y, z) && twoTInt.contains (-w, -x, -y, -z)
  let antipodeInvariant : Bool :=
    twoTInt.all fun (lw, lx, ly, lz) =>
      let b4 := (2, 0, 0, 0) :: basis3
      let mPos := b4.map fun eq => qmul2 (qmul2 (lw, lx, ly, lz) eq) (2, 0, 0, 0)
      let mNeg := b4.map fun eq => qmul2 (qmul2 (-lw, -lx, -ly, -lz) eq) (-2, 0, 0, 0)
      mPos == mNeg
  let right12SO3Distinct : Bool :=
    let so3Imgs := right12.map fun (rw, rx, ry, rz) =>
      basis3.map fun eq => qmul2 (qmul2 (rw, rx, ry, rz) eq) (rw, -rx, -ry, -rz)
    so3Imgs.eraseDups.length == 12
  let leftColsBijective : Bool :=
    right12.all fun (rw, rx, ry, rz) =>
      let cols0 := twoTInt.map fun lq => qmul2 lq (rw, -rx, -ry, -rz)
      cols0.eraseDups.length == 24
  if twoTDistinct && right12Cover && antipodeInvariant &&
      right12SO3Distinct && leftColsBijective then
    twoTInt.length * right12.length
  else
    0

/-- **Theorem 5.3B (Bianchi Figure-Eight Index `12` & Order-`288` Chiral Hurwitz Law, `ALG-1`):**
1. Swan–Fine's `PSL(2, ℤ[ω])` admits an exact, transitive `12`-coset permutation representation
   whose point-`0` stabilizer contains Riley's figure-eight knot subgroup `Γ_{4₁} = ⟨T, S U S⁻¹⟩`.
2. The chiral Hurwitz `SO(4)` rotation group `(2T × 2T)/{±(1,1)}` on the 24-cell has order `288`.
3. `|(2T × 2T)/{±(1,1)}| = |2T| * 12 = 24 * 12 = T(P₃) φ(P₃) / 3 = 288`. -/
theorem bianchi_index12_and_hurwitz_order288 :
    verifyBianchiIndex12CosetAction = true ∧
    bianchiPermS.length = 12 ∧
    chiralHurwitzSO4Order = 288 ∧
    doubled2T.length * bianchiPermS.length = 288 ∧
    twistP3 * Nat.totient primorial3 / 3 = 288 := by
  decide

end PrimorialLean.CliffordHopf
