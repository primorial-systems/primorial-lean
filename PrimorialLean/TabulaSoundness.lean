/-
Copyright (c) 2026 Sebastian Schepis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Schepis
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

/-!
# Tabula Store-Entailed Conversational Soundness, Hasse Divisor Codes & Dark-Trap Drives

Machine-checked Lean 4 formalization of the honesty contract and Phase 3 mathematical invariants of
**Tabula** (`@primorial/tabula-core` & `@primorial/tabula-web`,
`https://github.com/primorial-systems/tabula`):

1. **Store-Entailed Conversational Soundness (`soundness.ts`, `observer-paper.md` §3.7):**
   Models the read-only `Store`, speech-act gate (`SpeechAct`), typed claims across all answer
   layers (`memorized`, `definition`, `posEdge`, `hedgedEdge`, `negEdge`, `composed`, `conjecture`,
   `rewrite`, `vocabStatus`, `structural`), and the total checker `auditAnswer`. Proves
   `audit_assertion_sound_entails_store`: every spoken assertion accepted as sound by `auditAnswer`
   is semantically entailed by `StoreEntails`, while explicitly separating store-relative soundness
   from the external truth of untrusted sources (`store_fallibility_separation`).
2. **Closed-World Negation Prohibition (`no_unearned_no` & Countermodel):**
   Proves that speaking a negative relational assertion requires an explicit confirmed-false record
   (`e ∈ store.negations`), and exhibits a countermodel (`closed_world_negation_countermodel`)
   showing that mere absence from the positive graph (`e ∉ store.relations`) is rejected as
   `.unbacked`.
3. **Prime-Divisor Hasse Taxonomic Lattice (`hasseLattice.ts`):**
   Proves partial-order laws under divisibility, DAG multi-parent `lcm` inheritance, exact
   `O(1)` Lowest Common Ancestor recovery `gcd(p_u * c_p, p_v * c_p) = c_p`, and zero sibling
   bleed (`¬ (p_u * c_p ∣ p_v * c_p)`) for distinct local primes.
4. **Dark-Trap Absorbing-State Drive Temperature (`drives.ts`):**
   Proves that `T_dark(u) = α * (max 0 u)² / (u_c + max 0 u)` vanishes identically at homeostatic
   satiation (`u ≤ 0`, unlike a linear floor `T_min > 0`), remains strictly positive when
   unsatiated (`u > 0`), obeys the quadratic satiation envelope `T_dark(u) ≤ (α / u_c) u²`, and is
   monotone non-decreasing across all drive deficits.
-/

@[expose] public section

namespace PrimorialLean.TabulaSoundness

/-! ## 1. Store-Entailed Conversational Soundness & Closed-World Negation Prohibition -/

/-- A directed semantic relation triple `(subject, predicate, object)` in Tabula's graph store. -/
structure RelationEdge (Sym : Type*) where
  /-- Subject node symbol. -/
  subject : Sym
  /-- Predicate label symbol. -/
  predicate : Sym
  /-- Object node symbol. -/
  object : Sym
  deriving DecidableEq, Repr

/-- Top-level speech act classification (`speechAct.ts`). -/
inductive SpeechAct where
  /-- Declarative or hedged claim requiring derivation from the store. -/
  | assertion
  /-- Curiosity question naming a gap; makes zero factual claim. -/
  | question
  /-- Explicit abstention when fuel or evidence is insufficient. -/
  | decline
  deriving DecidableEq, Repr

/-- Six-way audit classification returned by `auditAnswer` (`soundness.ts`). -/
inductive SoundnessKind where
  /-- Non-assertion (`question` or `decline`); nothing to back. -/
  | abstained
  /-- Assertion whose cited items exist in the store and entail the claim. -/
  | derived
  /-- Hedged assertion backed by the distributed-vector layer above `holoFloor`. -/
  | graded
  /-- Deterministic introspection over the observer's own state. -/
  | structural
  /-- Assertion citing items absent from the store. -/
  | dangling
  /-- Assertion with no derivation or failing closed-world/floor checks. -/
  | unbacked
  deriving DecidableEq, Repr

/-- Boolean soundness predicate matching `verdict` in `soundness.ts`. -/
def SoundnessKind.isSound : SoundnessKind → Bool
  | .abstained => true
  | .derived => true
  | .graded => true
  | .structural => true
  | .dangling => false
  | .unbacked => false

/-- Read-only projection of Tabula's persistent memory store (`SoundnessStore`). -/
structure Store (Sym RuleId : Type*) [DecidableEq Sym] [DecidableEq RuleId] where
  /-- Asserted positive relation edges. -/
  relations : Finset (RelationEdge Sym)
  /-- Confirmed-false relation triples (`negations`). -/
  negations : Finset (RelationEdge Sym)
  /-- Taught cue-response exchanges (`(cue, response)`). -/
  exchanges : Finset (Sym × Sym)
  /-- Stored word definitions (`(word, definition)`). -/
  definitions : Finset (Sym × Sym)
  /-- Known vocabulary symbols. -/
  knownWords : Finset Sym
  /-- Registered active term-rewriting rule identifiers. -/
  rewriteRules : Finset RuleId
  /-- Minimum distributed-vector score (`HOLO_YES_WEAK`) required for hedged graded claims. -/
  holoFloor : ℚ
  /-- Distributed-vector score of a candidate relation triple. -/
  holoScore : RelationEdge Sym → ℚ
  /-- Distinguished predicate symbol for taxonomic `is-a` edges. -/
  isAPred : Sym

/-- Reflexive-transitive taxonomic reachability along `is-a` edges not blocked by `negations`. -/
inductive IsAReachable {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) : Sym → Sym → Prop where
  /-- Every node reaches itself in zero `is-a` hops. -/
  | refl (u : Sym) : IsAReachable store u u
  /-- One taxonomic `is-a` hop `u → w` neither absent nor negated, followed by `w →* v`. -/
  | step {u w v : Sym}
      (hedge : ({ subject := u, predicate := store.isAPred, object := w } : RelationEdge Sym) ∈
        store.relations)
      (hnotneg : ({ subject := u, predicate := store.isAPred, object := w } : RelationEdge Sym) ∉
        store.negations)
      (hrest : IsAReachable store w v) :
      IsAReachable store u v

/-- Computable verifier for an explicit `is-a` hop list `u = w₀ → w₁ → ⋯ → v`. -/
def validIsAChain {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) : Sym → List Sym → Sym → Bool
  | u, [], v => decide (u = v)
  | u, w :: rest, v =>
      let stepEdge : RelationEdge Sym := { subject := u, predicate := store.isAPred, object := w }
      decide (stepEdge ∈ store.relations) &&
      decide (stepEdge ∉ store.negations) &&
      validIsAChain store w rest v

/-- Soundness of `validIsAChain`: a verified hop list witnesses `IsAReachable`. -/
theorem validIsAChain_sound {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) :
    ∀ (u : Sym) (hops : List Sym) (v : Sym),
      validIsAChain store u hops v = true → IsAReachable store u v
  | u, [], v, h => by
      simp only [validIsAChain, decide_eq_true_eq] at h
      subst h
      exact IsAReachable.refl u
  | u, w :: rest, v, h => by
      simp only [validIsAChain, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hmem, hnotneg⟩, hrest⟩
      exact IsAReachable.step hmem hnotneg (validIsAChain_sound store w rest v hrest)

/-- Whether an edge holds in `store` directly or by unnegated `is-a` inheritance from `anc`. -/
def EdgeEntailed {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) (e : RelationEdge Sym) : Prop :=
  e ∈ store.relations ∨
    (e ∉ store.negations ∧
      ∃ anc : Sym,
        IsAReachable store e.subject anc ∧
        ({ subject := anc, predicate := e.predicate, object := e.object } : RelationEdge Sym) ∈
          store.relations)

/-- Computable edge-holding check using an optional `(ancestor, hops)` derivation witness. -/
def checkEdgeHeld {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) (e : RelationEdge Sym)
    (viaChain : Option (Sym × List Sym)) : Bool :=
  if e ∈ store.relations then
    true
  else
    match viaChain with
    | none => false
    | some (anc, hops) =>
        let ancEdge : RelationEdge Sym :=
          { subject := anc, predicate := e.predicate, object := e.object }
        decide (e ∉ store.negations) &&
        validIsAChain store e.subject hops anc &&
        decide (ancEdge ∈ store.relations)

/-- Every edge accepted by `checkEdgeHeld` satisfies `EdgeEntailed`. -/
theorem checkEdgeHeld_sound {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) (e : RelationEdge Sym) (viaChain : Option (Sym × List Sym))
    (h : checkEdgeHeld store e viaChain = true) :
    EdgeEntailed store e := by
  unfold checkEdgeHeld at h
  by_cases hdir : e ∈ store.relations
  · exact Or.inl hdir
  · simp only [hdir, ↓reduceIte] at h
    cases viaChain with
    | none => simp at h
    | some pair =>
        rcases pair with ⟨anc, hops⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨hnotneg, hchain⟩, hanc⟩
        exact Or.inr ⟨hnotneg, anc, validIsAChain_sound store e.subject hops anc hchain, hanc⟩

/-- Typed semantic claims across Tabula's conversational answer layers (`soundness.ts`). -/
inductive Claim (Sym RuleId : Type*) where
  /-- Verbatim recall of a taught `(cue, response)` exchange. -/
  | memorized (cue response : Sym)
  /-- Recall of a taught `(word, defn)` lexical definition. -/
  | definition (word defn : Sym)
  /-- Unhedged positive relational assertion (`"Yes, ..."` or declarative frame). -/
  | posEdge (edge : RelationEdge Sym)
  /-- Explicitly hedged relational assertion (`"Probably ..."` / `"I think ..."`). -/
  | hedgedEdge (edge : RelationEdge Sym)
  /-- Negative relational assertion (`"No, ..."`), requiring a confirmed-false record. -/
  | negEdge (edge : RelationEdge Sym)
  /-- Multi-edge composition (`composed`, grounded `creative`, or grounded `ask` frame). -/
  | composed (edges : List (RelationEdge Sym))
  /-- Popperian `'conjecture'` mode citing non-empty store basis edges (`livePorts.ts`). -/
  | conjecture (basis : List (RelationEdge Sym)) (hasFalsifier : Bool)
  /-- Term-rewriting derivation citing active rule identifiers (`rules/*`). -/
  | rewrite (rules : List RuleId)
  /-- Vocabulary self-knowledge assertion (`do you know <word>`). -/
  | vocabStatus (word : Sym) (known : Bool)
  /-- Ungrounded Markov sentence spoken as an assertion (forbidden by the honesty contract). -/
  | ungroundedCreative (text : Sym)
  /-- Deterministic computation over the observer's own state (`clock`, `count`, etc.). -/
  | structural
  deriving DecidableEq, Repr

/-- A spoken turn pairing a speech act, a typed claim, and an optional `is-a` inheritance path. -/
structure SpokenAnswer (Sym RuleId : Type*) where
  /-- Classified speech act of the response text. -/
  act : SpeechAct
  /-- Semantic claim and layer metadata carried by the turn. -/
  claim : Claim Sym RuleId
  /-- Optional `(ancestor, hops)` inheritance witness for `posEdge` / `hedgedEdge`. -/
  viaChain : Option (Sym × List Sym) := none
  deriving DecidableEq, Repr

/-- Semantic entailment of a `Claim` relative to `store` (store-relative soundness). -/
def StoreEntails {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) : Claim Sym RuleId → Prop
  | .memorized cue resp => (cue, resp) ∈ store.exchanges
  | .definition word defn => (word, defn) ∈ store.definitions
  | .posEdge e => EdgeEntailed store e
  | .hedgedEdge e =>
      EdgeEntailed store e ∨ (e ∉ store.negations ∧ store.holoFloor ≤ store.holoScore e)
  | .negEdge e => e ∈ store.negations
  | .composed edges => edges ≠ [] ∧ ∀ e ∈ edges, e ∈ store.relations ∨ e ∈ store.negations
  | .conjecture basis _ => basis ≠ [] ∧ ∀ e ∈ basis, e ∈ store.relations ∨ e ∈ store.negations
  | .rewrite rules => rules ≠ [] ∧ ∀ r ∈ rules, r ∈ store.rewriteRules
  | .vocabStatus word known => (word ∈ store.knownWords) ↔ (known = true)
  | .ungroundedCreative _ => False
  | .structural => True

/-- Total computable soundness auditor modelling `auditAnswer` in `soundness.ts`. -/
def auditAnswer {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) (ans : SpokenAnswer Sym RuleId) : SoundnessKind :=
  match ans.act with
  | .question => .abstained
  | .decline => .abstained
  | .assertion =>
      match ans.claim with
      | .memorized cue resp =>
          if (cue, resp) ∈ store.exchanges then .derived else .dangling
      | .definition word defn =>
          if (word, defn) ∈ store.definitions then .derived else .dangling
      | .posEdge e =>
          if checkEdgeHeld store e ans.viaChain then .derived else .unbacked
      | .hedgedEdge e =>
          if checkEdgeHeld store e ans.viaChain then
            .derived
          else if decide (e ∉ store.negations) && decide (store.holoFloor ≤ store.holoScore e) then
            .graded
          else
            .unbacked
      | .negEdge e =>
          if e ∈ store.negations then .derived else .unbacked
      | .composed edges =>
          match edges with
          | [] => .unbacked
          | _ :: _ =>
              if edges.all (fun e => decide (e ∈ store.relations ∨ e ∈ store.negations)) then
                .derived
              else
                .dangling
      | .conjecture basis _ =>
          match basis with
          | [] => .unbacked
          | _ :: _ =>
              if basis.all (fun e => decide (e ∈ store.relations ∨ e ∈ store.negations)) then
                .derived
              else
                .dangling
      | .rewrite rules =>
          match rules with
          | [] => .unbacked
          | _ :: _ =>
              if rules.all (fun r => decide (r ∈ store.rewriteRules)) then
                .derived
              else
                .dangling
      | .vocabStatus word known =>
          if decide (word ∈ store.knownWords) == known then .structural else .dangling
      | .ungroundedCreative _ => .unbacked
      | .structural => .structural

/-- **Store-Entailed Conversational Soundness Theorem (`TASKS #55`, `observer-paper.md` §3.7):**
Every spoken assertion (`ans.act = .assertion`) accepted as sound by `auditAnswer` is semantically
entailed by the observer's store (`StoreEntails store ans.claim`). -/
theorem audit_assertion_sound_entails_store
    {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) (ans : SpokenAnswer Sym RuleId)
    (hact : ans.act = .assertion)
    (hsound : (auditAnswer store ans).isSound = true) :
    StoreEntails store ans.claim := by
  unfold auditAnswer at hsound
  rw [hact] at hsound
  cases hclaim : ans.claim with
  | memorized cue resp =>
      rw [hclaim] at hsound
      dsimp only [StoreEntails] at hsound ⊢
      by_cases hmem : (cue, resp) ∈ store.exchanges
      · exact hmem
      · simp [hmem, SoundnessKind.isSound] at hsound
  | definition word defn =>
      rw [hclaim] at hsound
      dsimp only [StoreEntails] at hsound ⊢
      by_cases hdef : (word, defn) ∈ store.definitions
      · exact hdef
      · simp [hdef, SoundnessKind.isSound] at hsound
  | posEdge e =>
      rw [hclaim] at hsound
      dsimp only [StoreEntails] at hsound ⊢
      by_cases hheld : checkEdgeHeld store e ans.viaChain = true
      · exact checkEdgeHeld_sound store e ans.viaChain hheld
      · simp [hheld, SoundnessKind.isSound] at hsound
  | hedgedEdge e =>
      rw [hclaim] at hsound
      dsimp only [StoreEntails] at hsound ⊢
      by_cases hheld : checkEdgeHeld store e ans.viaChain = true
      · exact Or.inl (checkEdgeHeld_sound store e ans.viaChain hheld)
      · have hheldf : checkEdgeHeld store e ans.viaChain = false :=
          Bool.eq_false_iff.mpr hheld
        rw [hheldf] at hsound
        by_cases hholo :
            (decide (e ∉ store.negations) && decide (store.holoFloor ≤ store.holoScore e)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hholo
          exact Or.inr hholo
        · have hholof :
              (decide (e ∉ store.negations) &&
                decide (store.holoFloor ≤ store.holoScore e)) = false :=
            Bool.eq_false_iff.mpr hholo
          rw [hholof] at hsound
          simp [SoundnessKind.isSound] at hsound
  | negEdge e =>
      rw [hclaim] at hsound
      dsimp only [StoreEntails] at hsound ⊢
      by_cases hneg : e ∈ store.negations
      · exact hneg
      · simp [hneg, SoundnessKind.isSound] at hsound
  | composed edges =>
      rw [hclaim] at hsound
      dsimp only [StoreEntails] at hsound ⊢
      cases edges with
      | nil => simp [SoundnessKind.isSound] at hsound
      | cons hd tl =>
          dsimp only at hsound
          by_cases hall :
              (List.all (hd :: tl)
                (fun e => decide (e ∈ store.relations ∨ e ∈ store.negations))) = true
          · refine ⟨List.cons_ne_nil hd tl, ?_⟩
            intro e he
            exact of_decide_eq_true (List.all_eq_true.mp hall e he)
          · have hallf :
                (List.all (hd :: tl)
                  (fun e => decide (e ∈ store.relations ∨ e ∈ store.negations))) = false :=
              Bool.eq_false_iff.mpr hall
            rw [hallf] at hsound
            simp [SoundnessKind.isSound] at hsound
  | conjecture basis hasFalsifier =>
      rw [hclaim] at hsound
      dsimp only [StoreEntails] at hsound ⊢
      cases basis with
      | nil => simp [SoundnessKind.isSound] at hsound
      | cons hd tl =>
          dsimp only at hsound
          by_cases hall :
              (List.all (hd :: tl)
                (fun e => decide (e ∈ store.relations ∨ e ∈ store.negations))) = true
          · refine ⟨List.cons_ne_nil hd tl, ?_⟩
            intro e he
            exact of_decide_eq_true (List.all_eq_true.mp hall e he)
          · have hallf :
                (List.all (hd :: tl)
                  (fun e => decide (e ∈ store.relations ∨ e ∈ store.negations))) = false :=
              Bool.eq_false_iff.mpr hall
            rw [hallf] at hsound
            simp [SoundnessKind.isSound] at hsound
  | rewrite rules =>
      rw [hclaim] at hsound
      dsimp only [StoreEntails] at hsound ⊢
      cases rules with
      | nil => simp [SoundnessKind.isSound] at hsound
      | cons hd tl =>
          dsimp only at hsound
          by_cases hall :
              (List.all (hd :: tl) (fun r => decide (r ∈ store.rewriteRules))) = true
          · refine ⟨List.cons_ne_nil hd tl, ?_⟩
            intro r hr
            exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
          · have hallf :
                (List.all (hd :: tl) (fun r => decide (r ∈ store.rewriteRules))) = false :=
              Bool.eq_false_iff.mpr hall
            rw [hallf] at hsound
            simp [SoundnessKind.isSound] at hsound
  | vocabStatus word known =>
      rw [hclaim] at hsound
      dsimp only [StoreEntails] at hsound ⊢
      by_cases heq : (decide (word ∈ store.knownWords) == known) = true
      · have hbeq : decide (word ∈ store.knownWords) = known := beq_iff_eq.mp heq
        rw [← hbeq, decide_eq_true_iff]
      · have heqf : (decide (word ∈ store.knownWords) == known) = false :=
          Bool.eq_false_iff.mpr heq
        rw [heqf] at hsound
        simp [SoundnessKind.isSound] at hsound
  | ungroundedCreative txt =>
      rw [hclaim] at hsound
      simp [SoundnessKind.isSound] at hsound
  | structural =>
      trivial

/-- Ungrounded Markov creative assertions are unconditionally rejected as `.unbacked`. -/
theorem ungrounded_creative_always_rejected
    {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) (txt : Sym) :
    auditAnswer store { act := .assertion, claim := .ungroundedCreative txt } = .unbacked ∧
    (auditAnswer store { act := .assertion, claim := .ungroundedCreative txt }).isSound = false :=
  ⟨rfl, rfl⟩

/-- **Closed-World Negation Prohibition (`no_unearned_no`):**
Speaking a sound `"No"` relational assertion strictly requires `e ∈ store.negations`. -/
theorem no_unearned_no
    {Sym RuleId : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) (e : RelationEdge Sym)
    (hsound : (auditAnswer store { act := .assertion, claim := .negEdge e }).isSound = true) :
    e ∈ store.negations :=
  audit_assertion_sound_entails_store store { act := .assertion, claim := .negEdge e } rfl hsound

/-- **Closed-World Assumption Countermodel:**
Silence of the positive relation graph (`e ∉ store.relations`) does *not* make a negative claim
sound; without `e ∈ store.negations`, `auditAnswer` rejects the `"No"` assertion as `.unbacked`. -/
theorem closed_world_negation_countermodel :
    ∃ (store : Store ℕ ℕ) (e : RelationEdge ℕ),
      e ∉ store.relations ∧
      auditAnswer store { act := .assertion, claim := .negEdge e } = .unbacked ∧
      (auditAnswer store { act := .assertion, claim := .negEdge e }).isSound = false := by
  let emptyStore : Store ℕ ℕ := {
    relations := ∅
    negations := ∅
    exchanges := ∅
    definitions := ∅
    knownWords := ∅
    rewriteRules := ∅
    holoFloor := 1 / 2
    holoScore := fun _ => 0
    isAPred := 0
  }
  let probe : RelationEdge ℕ := { subject := 1, predicate := 2, object := 3 }
  refine ⟨emptyStore, probe, ?_, rfl, rfl⟩
  simp [emptyStore]

/-- **Epistemic Scope Separation (Store Soundness vs. External Infallibility):**
Formalizes `soundness.ts` lines 8–12: store-relative soundness guarantees *zero fabrication beyond
the store*, not external omniscience—if an external source inserts a false premise `e` into
`store.relations`, `auditAnswer` validly reports `.derived` relative to `store` while `¬ world e`.
Truth of the store is governed separately by multi-source corroboration and world feedback. -/
theorem store_fallibility_separation :
    ∃ (world : RelationEdge ℕ → Prop) (store : Store ℕ ℕ) (e : RelationEdge ℕ),
      (auditAnswer store { act := .assertion, claim := .posEdge e }).isSound = true ∧
      StoreEntails store (.posEdge e) ∧
      ¬ world e := by
  let badEdge : RelationEdge ℕ := { subject := 10, predicate := 20, object := 30 }
  let world : RelationEdge ℕ → Prop := fun _ => False
  let seededStore : Store ℕ ℕ := {
    relations := {badEdge}
    negations := ∅
    exchanges := ∅
    definitions := ∅
    knownWords := ∅
    rewriteRules := ∅
    holoFloor := 1 / 2
    holoScore := fun _ => 0
    isAPred := 0
  }
  refine ⟨world, seededStore, badEdge, ?_, ?_, not_false⟩
  · simp [auditAnswer, checkEdgeHeld, seededStore, SoundnessKind.isSound]
  · exact Or.inl (Finset.mem_singleton_self badEdge)

/-! ## 2. Prime-Divisor Hasse Taxonomic Lattice (`hasseLattice.ts`) -/

/-- Taxonomic subsumption via exact integer divisibility: ancestor `cAnc` subsumes `cDesc` iff
`cAnc ∣ cDesc`. -/
def hasseEntails (cAnc cDesc : ℕ) : Prop :=
  cAnc ∣ cDesc

/-- Reflexivity, transitivity, and antisymmetry of prime-divisor Hasse codes on `ℕ`. -/
theorem hasse_partial_order_laws :
    (∀ a : ℕ, hasseEntails a a) ∧
    (∀ {a b c : ℕ}, hasseEntails a b → hasseEntails b c → hasseEntails a c) ∧
    (∀ {a b : ℕ}, hasseEntails a b → hasseEntails b a → a = b) :=
  ⟨Nat.dvd_refl, fun h₁ h₂ => Nat.dvd_trans h₁ h₂, fun h₁ h₂ => Nat.dvd_antisymm h₁ h₂⟩

/-- **Multi-Parent Diamond DAG Inheritance (`C(u) = p_u * lcm(C(parent₁), C(parent₂))`):**
A child assigned local factor `p_u > 1` times the `lcm` of its parents' positive codes inherits
every ancestor divisor of both parents while strictly preventing reverse child-to-parent bleed. -/
theorem hasse_lcm_child_entails_parents {pu c1 c2 : ℕ}
    (hpu : 1 < pu) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    let cChild := pu * Nat.lcm c1 c2
    hasseEntails c1 cChild ∧
    hasseEntails c2 cChild ∧
    ¬ hasseEntails cChild c1 := by
  intro cChild
  have hlcm1 : c1 ∣ Nat.lcm c1 c2 := Nat.dvd_lcm_left c1 c2
  have hlcm2 : c2 ∣ Nat.lcm c1 c2 := Nat.dvd_lcm_right c1 c2
  refine ⟨dvd_mul_of_dvd_right hlcm1 pu, dvd_mul_of_dvd_right hlcm2 pu, ?_⟩
  intro hrev
  have hlcm_pos : 0 < Nat.lcm c1 c2 := Nat.lcm_pos hc1 hc2
  have hc1_le_lcm : c1 ≤ Nat.lcm c1 c2 := Nat.le_of_dvd hlcm_pos hlcm1
  have hlcm_lt_child : Nat.lcm c1 c2 < cChild := by
    dsimp [cChild]
    nlinarith
  have hchild_le_c1 : cChild ≤ c1 := Nat.le_of_dvd hc1 hrev
  omega

/-- **Exact `O(1)` GCD-LCA Recovery & Zero Taxonomic Sibling Bleed (`hasseLattice.ts`):**
If sibling concepts share parent code `cp > 0` and receive distinct primes `pu ≠ pv` not dividing
`cp`, their codes `cu = pu * cp` and `cv = pv * cp` recover `gcd(cu, cv) = cp` as their exact
Lowest Common Ancestor and exhibit zero cross-divisibility (`¬ (cu ∣ cv)` and `¬ (cv ∣ cu)`). -/
theorem distinct_primes_lca_and_zero_sibling_bleed {pu pv cp : ℕ}
    (hpu : pu.Prime) (hpv : pv.Prime) (hne : pu ≠ pv) (hcp : 0 < cp) :
    let cu := pu * cp
    let cv := pv * cp
    Nat.gcd cu cv = cp ∧ ¬ hasseEntails cu cv ∧ ¬ hasseEntails cv cu := by
  intro cu cv
  have hcop : Nat.Coprime pu pv := (Nat.coprime_primes hpu hpv).mpr hne
  have hgcd : Nat.gcd cu cv = cp := by
    dsimp [cu, cv]
    rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  have hno_uv : ¬ (cu ∣ cv) := by
    intro hdvd
    have hpu_dvd_pv : pu ∣ pv := by
      have hmul : pu * cp ∣ pv * cp := hdvd
      exact (Nat.mul_dvd_mul_iff_right hcp).mp hmul
    rcases (Nat.dvd_prime hpv).mp hpu_dvd_pv with h1 | heq
    · exact hpu.ne_one h1
    · exact hne heq
  have hno_vu : ¬ (cv ∣ cu) := by
    intro hdvd
    have hpv_dvd_pu : pv ∣ pu := by
      have hmul : pv * cp ∣ pu * cp := hdvd
      exact (Nat.mul_dvd_mul_iff_right hcp).mp hmul
    rcases (Nat.dvd_prime hpu).mp hpv_dvd_pu with h1 | heq
    · exact hpv.ne_one h1
    · exact hne heq.symm
  exact ⟨hgcd, hno_uv, hno_vu⟩

/-! ## 3. Dark-Trap Quadratic-Zero Absorbing Drive Temperature (`drives.ts`) -/

noncomputable section

/-- Dark-Trap quadratic-zero drive exploration temperature
`T_dark(u) = α * (max 0 u)² / (u_c + max 0 u)` (`darkTrapTemperature` in `drives.ts`). -/
def darkTrapTemp (α uc u : ℝ) : ℝ :=
  α * (max 0 u) ^ 2 / (uc + max 0 u)

/-- Legacy linear drive temperature `T_lin(u) = T_min + (T_max - T_min) * clamp₀₁(u)`
with hard non-zero noise floor `T_min > 0` (`behaviorTemperature` in `drives.ts`). -/
def linearFloorTemp (tMin tMax u : ℝ) : ℝ :=
  tMin + (tMax - tMin) * min 1 (max 0 u)

/-- **Dark-Trap Absorbing Fixed Point vs. Linear Noise Floor (`dark_trap_absorbing_zero`):**
At homeostatic satiation (`u ≤ 0`), `darkTrapTemp` vanishes identically (`T_dark = 0`), whereas
`linearFloorTemp` remains pinned at `T_min > 0` (perpetual stochastic dithering). -/
theorem dark_trap_absorbing_zero_vs_linear_floor {α uc tMin tMax u : ℝ}
    (htMin : 0 < tMin) (hu : u ≤ 0) :
    darkTrapTemp α uc u = 0 ∧
    linearFloorTemp tMin tMax u = tMin ∧
    0 < linearFloorTemp tMin tMax u := by
  have hmax : max (0 : ℝ) u = 0 := max_eq_left hu
  have hdt : darkTrapTemp α uc u = 0 := by
    unfold darkTrapTemp
    rw [hmax]
    simp
  have hlin : linearFloorTemp tMin tMax u = tMin := by
    unfold linearFloorTemp
    rw [hmax, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    ring
  exact ⟨hdt, hlin, hlin.symm ▸ htMin⟩

/-- Strict positivity of `darkTrapTemp` whenever any positive drive deficit `u > 0` exists, plus
the `O(u²)` quadratic satiation envelope `T_dark(u) ≤ (α / u_c) * u²`. -/
theorem dark_trap_pos_and_quadratic_envelope {α uc u : ℝ}
    (hα : 0 < α) (huc : 0 < uc) (hu : 0 < u) :
    0 < darkTrapTemp α uc u ∧ darkTrapTemp α uc u ≤ (α / uc) * u ^ 2 := by
  have hmax : max (0 : ℝ) u = u := max_eq_right hu.le
  have hden_pos : 0 < uc + u := by linarith
  have hpos : 0 < darkTrapTemp α uc u := by
    unfold darkTrapTemp
    rw [hmax]
    exact div_pos (mul_pos hα (sq_pos_of_pos hu)) hden_pos
  have henv : darkTrapTemp α uc u ≤ (α / uc) * u ^ 2 := by
    unfold darkTrapTemp
    rw [hmax, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hα.le (sq_nonneg u)) huc (by linarith)
  exact ⟨hpos, henv⟩

/-- Global monotonicity of `darkTrapTemp`: larger drive deficits never reduce temperature. -/
theorem dark_trap_monotone {α uc u₁ u₂ : ℝ}
    (hα : 0 ≤ α) (huc : 0 < uc) (h12 : u₁ ≤ u₂) :
    darkTrapTemp α uc u₁ ≤ darkTrapTemp α uc u₂ := by
  unfold darkTrapTemp
  set x₁ := max (0 : ℝ) u₁
  set x₂ := max (0 : ℝ) u₂
  have hx1 : 0 ≤ x₁ := le_max_left 0 u₁
  have hx12 : x₁ ≤ x₂ := max_le_max_left 0 h12
  have hx2 : 0 ≤ x₂ := le_trans hx1 hx12
  have hd1 : 0 < uc + x₁ := by linarith
  have hd2 : 0 < uc + x₂ := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff :
      α * x₂ ^ 2 * (uc + x₁) - α * x₁ ^ 2 * (uc + x₂) =
        α * (x₂ - x₁) * (uc * (x₁ + x₂) + x₁ * x₂) := by
    ring
  have hnn : 0 ≤ α * (x₂ - x₁) * (uc * (x₁ + x₂) + x₁ * x₂) := by
    refine mul_nonneg (mul_nonneg hα (sub_nonneg.mpr hx12)) ?_
    exact add_nonneg (mul_nonneg huc.le (add_nonneg hx1 hx2)) (mul_nonneg hx1 hx2)
  linarith

/-! ## 4. Plaquette Holonomy Cycle-Contradiction Soundness (`plaquetteHolonomy.ts`)

Models semantic interpretation `Models : Entity → Sym → Prop` over an asserted `Store` where each
unnegated `is-a` edge `(u, isAPred, v)` denotes inclusion (`∀ x, Models x u → Models x v`) and
antonym pairs `(P, opposite-of, Q)` denote disjointness (`∀ x, Models x P → Models x Q → False`).
Proves that any verified multi-hop taxonomic-antonym cycle or shared-subkind antonym 4-plaquette
entails semantic unsatisfiability (`∀ x, ¬ Models x X`). -/

/-- A store's unnegated `is-a` edges are respected as class inclusions by `Models`. -/
def RespectsIsA {Sym RuleId Entity : Type*} [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) (Models : Entity → Sym → Prop) : Prop :=
  ∀ {u v : Sym},
    ({ subject := u, predicate := store.isAPred, object := v } : RelationEdge Sym) ∈
      store.relations →
    ({ subject := u, predicate := store.isAPred, object := v } : RelationEdge Sym) ∉
      store.negations →
    ∀ x : Entity, Models x u → Models x v

/-- Antonym disjointness of two concepts `(P, Q)` under `Models`. -/
def AntonymDisjoint {Sym Entity : Type*} (Models : Entity → Sym → Prop) (P Q : Sym) : Prop :=
  ∀ x : Entity, Models x P → Models x Q → False

/-- `IsAReachable` propagates semantic membership across arbitrary finite hop chains. -/
theorem isAReachable_preserves_models {Sym RuleId Entity : Type*}
    [DecidableEq Sym] [DecidableEq RuleId]
    {store : Store Sym RuleId} {Models : Entity → Sym → Prop}
    (hresp : RespectsIsA store Models) {u v : Sym}
    (hreach : IsAReachable store u v) :
    ∀ x : Entity, Models x u → Models x v := by
  induction hreach with
  | refl _ =>
      intro x hx
      exact hx
  | step hedge hnotneg _ ih =>
      intro x hx
      exact ih x (hresp hedge hnotneg x hx)

/-- **Taxonomic-Antonym Plaquette Soundness (`plaquetteHolonomy.ts` Rule 1):**
If `validIsAChain store A hops B = true` and `(A, B)` is an antonym pair, then `A` has no valid
instances in any model respecting `store`'s `is-a` taxonomy. -/
theorem plaquette_taxonomic_antonym_unsat {Sym RuleId Entity : Type*}
    [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) (Models : Entity → Sym → Prop)
    (hresp : RespectsIsA store Models)
    {A B : Sym} {hops : List Sym}
    (hchain : validIsAChain store A hops B = true)
    (hdisj : AntonymDisjoint Models A B) :
    ∀ x : Entity, ¬ Models x A := by
  intro x hxA
  have hreach : IsAReachable store A B := validIsAChain_sound store A hops B hchain
  have hxB : Models x B := isAReachable_preserves_models hresp hreach x hxA
  exact hdisj x hxA hxB

/-- **Subkind-Antonym 4-Plaquette Diamond Soundness (`plaquetteHolonomy.ts` Rule 2):**
If `X` reaches both `P` and `Q` via verified `is-a` chains and `(P, Q)` is an antonym pair, then
`X` is semantically unsatisfiable (`holonomy = -1` frustration around the diamond). -/
theorem plaquette_diamond_antonym_unsat {Sym RuleId Entity : Type*}
    [DecidableEq Sym] [DecidableEq RuleId]
    (store : Store Sym RuleId) (Models : Entity → Sym → Prop)
    (hresp : RespectsIsA store Models)
    {X P Q : Sym} {hopsP hopsQ : List Sym}
    (hchainP : validIsAChain store X hopsP P = true)
    (hchainQ : validIsAChain store X hopsQ Q = true)
    (hdisj : AntonymDisjoint Models P Q) :
    ∀ x : Entity, ¬ Models x X := by
  intro x hxX
  have hxP : Models x P :=
    isAReachable_preserves_models hresp (validIsAChain_sound store X hopsP P hchainP) x hxX
  have hxQ : Models x Q :=
    isAReachable_preserves_models hresp (validIsAChain_sound store X hopsQ Q hchainQ) x hxX
  exact hdisj x hxP hxQ

/-! ## 5. Counterfactual Quarantine Anti-Mobbing & Strict Conflict Descent (`selfRevision.ts`)

Models second-order counterfactual belief revision (`evaluateCounterfactualSelfRevision`):
an edge `e` is eligible for quarantine iff it is non-foundational (`isFoundational e = false`)
and uncorroborated (`sourceCount e < 2`). Proves:
1. **Anti-Mobbing Invariance:** Every corroborated (`2 ≤ sourceCount e`) or foundational
   (`isFoundational e = true`) edge survives any counterfactual quarantine step, regardless of how
   many single-source conflicting claims exist in the graph.
2. **Strict Conflict Descent:** Every quarantine step that demotes a candidate edge reduces the
   active conflict count by at least `2`. -/

/-- Eligibility predicate matching `isEligibleForCounterfactualQuarantine` in `selfRevision.ts`. -/
def eligibleForQuarantine {Sym : Type*}
    (sourceCount : RelationEdge Sym → ℕ)
    (isFoundational : RelationEdge Sym → Bool)
    (e : RelationEdge Sym) : Bool :=
  (!isFoundational e) && decide (sourceCount e < 2)

/-- One guarded counterfactual knockout step over `relations` for candidate edge `cand`:
quarantines `cand` iff `cand ∈ relations`, `eligibleForQuarantine` holds, and removing `cand`
resolves at least `2` conflicts (`conflictCount (relations.erase cand) + 2 ≤ ...`). -/
def counterfactualKnockoutStep {Sym : Type*} [DecidableEq Sym]
    (sourceCount : RelationEdge Sym → ℕ)
    (isFoundational : RelationEdge Sym → Bool)
    (conflictCount : Finset (RelationEdge Sym) → ℕ)
    (relations : Finset (RelationEdge Sym))
    (cand : RelationEdge Sym) : Finset (RelationEdge Sym) × Option (RelationEdge Sym) :=
  if cand ∈ relations ∧
      eligibleForQuarantine sourceCount isFoundational cand = true ∧
      conflictCount (relations.erase cand) + 2 ≤ conflictCount relations then
    (relations.erase cand, some cand)
  else
    (relations, none)

/-- **Hard Anti-Mobbing Theorem (`selfRevision.ts`):**
No corroborated edge (`2 ≤ sourceCount e`) or foundational dictionary/curriculum edge
(`isFoundational e = true`) can ever be removed by `counterfactualKnockoutStep`, under any
adversarial conflict functional `conflictCount`. -/
theorem counterfactual_quarantine_anti_mobbing {Sym : Type*} [DecidableEq Sym]
    (sourceCount : RelationEdge Sym → ℕ)
    (isFoundational : RelationEdge Sym → Bool)
    (conflictCount : Finset (RelationEdge Sym) → ℕ)
    (relations : Finset (RelationEdge Sym))
    (cand e : RelationEdge Sym)
    (he_mem : e ∈ relations)
    (he_protected : 2 ≤ sourceCount e ∨ isFoundational e = true) :
    e ∈ (counterfactualKnockoutStep sourceCount isFoundational conflictCount relations cand).1 := by
  unfold counterfactualKnockoutStep
  split_ifs with hcond
  · rcases hcond with ⟨_, helig, _⟩
    have hne : e ≠ cand := by
      intro hEq
      subst hEq
      unfold eligibleForQuarantine at helig
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at helig
      rcases he_protected with hcorr | hfound
      · omega
      · rw [helig.1] at hfound
        cases hfound
    exact Finset.mem_erase.mpr ⟨hne, he_mem⟩
  · exact he_mem

/-- **Strict Multi-Conflict Descent Theorem (`selfRevision.ts`):**
Whenever `counterfactualKnockoutStep` quarantines an edge (`result.2 = some q`), the active
conflict count strictly drops by at least `2`. -/
theorem counterfactual_quarantine_strict_descent {Sym : Type*} [DecidableEq Sym]
    (sourceCount : RelationEdge Sym → ℕ)
    (isFoundational : RelationEdge Sym → Bool)
    (conflictCount : Finset (RelationEdge Sym) → ℕ)
    (relations : Finset (RelationEdge Sym))
    (cand q : RelationEdge Sym)
    (hq :
      (counterfactualKnockoutStep sourceCount isFoundational conflictCount relations cand).2 =
        some q) :
    conflictCount
        (counterfactualKnockoutStep sourceCount isFoundational conflictCount relations cand).1 + 2 ≤
      conflictCount relations := by
  unfold counterfactualKnockoutStep at hq ⊢
  split_ifs at hq ⊢ with hcond
  exact hcond.2.2

/-! ## 6. Phase 14 v2 Extensions: Born Coarse-Graining, 8D Octonions & Popperian LEE/MDL

Formalizes the three Phase 11–14 mathematical invariants of Tabula v2:
1. **Born-Rule Sense-Split Coarse-Graining Additivity (`q = 2` vs `q = 4`):**
   Orthogonal sense subspace decompositions `u ⊥ v` satisfy exact quadratic (`q = 2`) probability
   additivity `‖u + v‖² = ‖u‖² + ‖v‖²`, while non-Born quartic scoring (`q = 4`) fails it.
2. **8D Octonion Norm Multiplicativity & Zero-Divisor Freedom (`OctonionComposition.ts`):**
   Proves Degen's eight-square identity `‖a · b‖² = ‖a‖² · ‖b‖²` over the Cayley-Dickson octonions
   `𝕆` and deduces `a · b = 0 ↔ a = 0 ∨ b = 0` (zero unintended zero-divisor annihilation).
3. **Popperian Look-Elsewhere Inflation & `+32-Bit` Float Parameter MDL Monotonicity (`mdl.ts`):**
   Proves strict `+32`-bit MDL compression penalty per continuous IEEE-754 float parameter, the
   Bonferroni upper envelope `1 - (1 - p)^N ≤ N · p`, and strict Look-Elsewhere false-positive
   inflation `p < 1 - (1 - p)^N` for multi-hypothesis searches `N ≥ 2`. -/

/-- 4D Hamilton quaternion base block for Cayley-Dickson doubling into `𝕆`. -/
@[ext]
structure Quat where
  /-- Scalar component `1`. -/
  w : ℝ
  /-- Imaginary `i` component. -/
  x : ℝ
  /-- Imaginary `j` component. -/
  y : ℝ
  /-- Imaginary `k` component. -/
  z : ℝ

/-- Quaternion conjugation `(w, -x, -y, -z)`. -/
def Quat.conj (q : Quat) : Quat :=
  ⟨q.w, -q.x, -q.y, -q.z⟩

/-- Hamilton quaternion product matching `quatMul` in `OctonionComposition.ts`. -/
def Quat.mul (a b : Quat) : Quat :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

/-- 8D Cayley-Dickson Octonion `(p, q) ∈ ℍ × ℍ` (`OctonionComposition.ts`). -/
@[ext]
structure Octonion where
  /-- Left quaternion half `e_0 .. e_3`. -/
  p : Quat
  /-- Right quaternion half `e_4 .. e_7`. -/
  q : Quat

/-- The zero octonion `0 ∈ 𝕆`. -/
def Octonion.zero : Octonion :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

/-- Componentwise addition `u + v` in `𝕆`. -/
def Octonion.add (u v : Octonion) : Octonion :=
  ⟨⟨u.p.w + v.p.w, u.p.x + v.p.x, u.p.y + v.p.y, u.p.z + v.p.z⟩,
   ⟨u.q.w + v.q.w, u.q.x + v.q.x, u.q.y + v.q.y, u.q.z + v.q.z⟩⟩

/-- Euclidean inner product `⟨u, v⟩` on `ℝ⁸ ≅ 𝕆`. -/
def Octonion.dot (u v : Octonion) : ℝ :=
  u.p.w * v.p.w + u.p.x * v.p.x + u.p.y * v.p.y + u.p.z * v.p.z +
  u.q.w * v.q.w + u.q.x * v.q.x + u.q.y * v.q.y + u.q.z * v.q.z

/-- Squared Euclidean / Born norm `‖u‖₂² = ∑_{k=0}^7 u_k²`. -/
def Octonion.normSq (u : Octonion) : ℝ :=
  u.p.w ^ 2 + u.p.x ^ 2 + u.p.y ^ 2 + u.p.z ^ 2 +
  u.q.w ^ 2 + u.q.x ^ 2 + u.q.y ^ 2 + u.q.z ^ 2

/-- Exact Cayley-Dickson 8D Octonion product `(p, q) · (r, s) = (p·r - s*·q, s·p + q·r*)`. -/
def Octonion.mul (a b : Octonion) : Octonion :=
  let pr := a.p.mul b.p
  let sq := (b.q.conj).mul a.q
  let sp := b.q.mul a.p
  let qr := a.q.mul (b.p.conj)
  ⟨⟨pr.w - sq.w, pr.x - sq.x, pr.y - sq.y, pr.z - sq.z⟩,
   ⟨sp.w + qr.w, sp.x + qr.x, sp.y + qr.y, sp.z + qr.z⟩⟩

/-- **Born-Rule Sense-Split Coarse-Graining Additivity (`q = 2`):**
Splitting a lexical state into orthogonal sense vectors `u ⊥ v` (`u.dot v = 0`) preserves total
Born probability mass `‖u + v‖₂² = ‖u‖₂² + ‖v‖₂²`. -/
theorem born_rule_sense_split_additivity (u v : Octonion) (horth : u.dot v = 0) :
    (u.add v).normSq = u.normSq + v.normSq := by
  have hexpand : (u.add v).normSq = u.normSq + v.normSq + 2 * u.dot v := by
    unfold Octonion.normSq Octonion.add Octonion.dot
    dsimp only
    ring
  rw [hexpand, horth]
  ring

/-- **Non-Born Quartic (`q = 4`) Coarse-Graining Counterexample:**
Exhibits orthogonal unit sense vectors `e₀ ⊥ e₁` for which quartic readout `(‖e₀ + e₁‖²)² = 4`
violates sense-split additivity `(‖e₀‖²)² + (‖e₁‖²)² = 2`. -/
theorem quartic_non_born_fails_sense_split_additivity :
    ∃ u v : Octonion,
      u.dot v = 0 ∧ ((u.add v).normSq) ^ 2 ≠ (u.normSq) ^ 2 + (v.normSq) ^ 2 := by
  refine ⟨⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ?_, ?_⟩
  · unfold Octonion.dot; norm_num
  · unfold Octonion.normSq Octonion.add; norm_num

/-- **Degen–Graves 8D Octonion Norm Multiplicativity Theorem (`OctonionComposition.ts`):**
`‖a · b‖₂² = ‖a‖₂² · ‖b‖₂²` for all `a, b ∈ 𝕆`. -/
theorem octonion_normSq_mul (a b : Octonion) :
    (a.mul b).normSq = a.normSq * b.normSq := by
  unfold Octonion.normSq Octonion.mul Quat.mul Quat.conj
  dsimp only
  ring

/-- Positive-definiteness of the 8D Euclidean norm on `𝕆`: `‖a‖₂² = 0 ↔ a = 0`. -/
theorem octonion_normSq_eq_zero_iff (a : Octonion) :
    a.normSq = 0 ↔ a = Octonion.zero := by
  constructor
  · intro h
    unfold Octonion.normSq at h
    have h0 : 0 ≤ a.p.w ^ 2 := sq_nonneg a.p.w
    have h1 : 0 ≤ a.p.x ^ 2 := sq_nonneg a.p.x
    have h2 : 0 ≤ a.p.y ^ 2 := sq_nonneg a.p.y
    have h3 : 0 ≤ a.p.z ^ 2 := sq_nonneg a.p.z
    have h4 : 0 ≤ a.q.w ^ 2 := sq_nonneg a.q.w
    have h5 : 0 ≤ a.q.x ^ 2 := sq_nonneg a.q.x
    have h6 : 0 ≤ a.q.y ^ 2 := sq_nonneg a.q.y
    have h7 : 0 ≤ a.q.z ^ 2 := sq_nonneg a.q.z
    have e0 : a.p.w = 0 := sq_eq_zero_iff.mp (by linarith)
    have e1 : a.p.x = 0 := sq_eq_zero_iff.mp (by linarith)
    have e2 : a.p.y = 0 := sq_eq_zero_iff.mp (by linarith)
    have e3 : a.p.z = 0 := sq_eq_zero_iff.mp (by linarith)
    have e4 : a.q.w = 0 := sq_eq_zero_iff.mp (by linarith)
    have e5 : a.q.x = 0 := sq_eq_zero_iff.mp (by linarith)
    have e6 : a.q.y = 0 := sq_eq_zero_iff.mp (by linarith)
    have e7 : a.q.z = 0 := sq_eq_zero_iff.mp (by linarith)
    rcases a with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    simp_all [Octonion.zero]
  · rintro rfl
    unfold Octonion.normSq Octonion.zero
    norm_num

/-- **8D Octonion Division-Algebra Zero-Divisor Freedom:**
Unlike 16D Sedenions (`S`), 8D Octonion phrase composition never suffers accidental zero-divisor
annihilation: `a · b = 0 ↔ a = 0 ∨ b = 0`. -/
theorem octonion_mul_eq_zero_iff (a b : Octonion) :
    a.mul b = Octonion.zero ↔ a = Octonion.zero ∨ b = Octonion.zero := by
  rw [← octonion_normSq_eq_zero_iff, octonion_normSq_mul, mul_eq_zero,
      octonion_normSq_eq_zero_iff, octonion_normSq_eq_zero_iff]

/-- Net 2-part MDL compression gain (in bits) charging `32` bits per continuous float parameter. -/
def lawNetMdlBits (dataBits trialBits : ℝ) (numFloatParams : ℕ) : ℝ :=
  dataBits - ((numFloatParams : ℝ) * 32 + trialBits)

/-- **`+32-Bit` Float Parameter MDL Strict Monotonicity (`mdl.ts`):**
Adding any continuous float parameter (`df₁ < df₂`) lowers net MDL gain by at least `32` bits. -/
theorem float32_mdl_parameter_penalty_strict (dataBits trialBits : ℝ) {df₁ df₂ : ℕ}
    (hlt : df₁ < df₂) :
    lawNetMdlBits dataBits trialBits df₂ + 32 ≤ lawNetMdlBits dataBits trialBits df₁ := by
  have hdf : (df₁ : ℝ) + 1 ≤ (df₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  unfold lawNetMdlBits
  linarith

/-- Family-wise Look-Elsewhere false-positive probability `1 - (1 - p)^n` across `n` trials. -/
def lookElsewhereProb (p : ℝ) (n : ℕ) : ℝ :=
  1 - (1 - p) ^ n

/-- **Look-Elsewhere Bonferroni Upper Envelope:** `1 - (1 - p)^n ≤ n · p` for all `p ∈ [0, 1]`. -/
theorem look_elsewhere_bonferroni_upper_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n : ℕ, lookElsewhereProb p n ≤ (n : ℝ) * p
  | 0 => by
      unfold lookElsewhereProb
      norm_num
  | n + 1 => by
      have ih := look_elsewhere_bonferroni_upper_bound hp0 hp1 n
      unfold lookElsewhereProb at ih ⊢
      have hpow_nonneg : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
      have hstep : 1 - (1 - p) ^ (n + 1) = (1 - (1 - p) ^ n) + p * (1 - p) ^ n := by ring
      have hpow_le_one : (1 - p) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hp_prod : p * (1 - p) ^ n ≤ p := by nlinarith
      push_cast
      linarith

/-- **Strict Look-Elsewhere False-Positive Inflation (`conjLaw.ts`):**
Searching `n ≥ 2` candidate laws at single-trial false-positive rate `p ∈ (0, 1)` strictly inflates
the family-wise false-positive rate: `p < 1 - (1 - p)^n`. -/
theorem look_elsewhere_strict_inflation {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ {n : ℕ}, 2 ≤ n → p < lookElsewhereProb p n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      unfold lookElsewhereProb
      have hp_sq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
      nlinarith
  | succ k _ ih =>
      unfold lookElsewhereProb at ih ⊢
      have hpow_pos : 0 < (1 - p) ^ k := pow_pos (by linarith) k
      have hstep : 1 - (1 - p) ^ (k + 1) = (1 - (1 - p) ^ k) + p * (1 - p) ^ k := by ring
      have hprod_pos : 0 < p * (1 - p) ^ k := mul_pos hp0 hpow_pos
      linarith

/-! ## 7. Unified Tabula Referee Certificate -/

/-- Unified certificate combining Tabula's store-entailed conversational soundness, closed-world
negation prohibition and countermodel, prime-divisor Hasse LCA/zero-bleed theorem, Dark-Trap
absorbing-state drive temperature laws, Plaquette Holonomy diamond contradiction soundness, and
Counterfactual Quarantine Anti-Mobbing & Strict Descent invariants. -/
theorem tabula_soundness_complete_certificate :
    -- 1. Store-entailed soundness for all spoken assertions
    (∀ (store : Store ℕ ℕ) (ans : SpokenAnswer ℕ ℕ),
      ans.act = .assertion →
      (auditAnswer store ans).isSound = true →
      StoreEntails store ans.claim) ∧
    -- 2. Closed-world negation prohibition & silent-graph countermodel
    (∃ (store : Store ℕ ℕ) (e : RelationEdge ℕ),
      e ∉ store.relations ∧
      (auditAnswer store { act := .assertion, claim := .negEdge e }).isSound = false) ∧
    -- 3. Prime-divisor Hasse GCD-LCA & zero sibling bleed
    (∀ {pu pv cp : ℕ}, pu.Prime → pv.Prime → pu ≠ pv → 0 < cp →
      Nat.gcd (pu * cp) (pv * cp) = cp ∧
      ¬ hasseEntails (pu * cp) (pv * cp) ∧
      ¬ hasseEntails (pv * cp) (pu * cp)) ∧
    -- 4. Dark-Trap absorbing zero at satiation vs. strict positivity & O(u²) envelope
    (∀ {α uc u : ℝ}, 0 < α → 0 < uc → 0 < u →
      darkTrapTemp α uc 0 = 0 ∧
      0 < darkTrapTemp α uc u ∧
      darkTrapTemp α uc u ≤ (α / uc) * u ^ 2) ∧
    -- 5. Plaquette Holonomy 4-cycle diamond contradiction soundness
    (∀ (store : Store ℕ ℕ) (Models : ℕ → ℕ → Prop)
       {X P Q : ℕ} {hopsP hopsQ : List ℕ},
      RespectsIsA store Models →
      validIsAChain store X hopsP P = true →
      validIsAChain store X hopsQ Q = true →
      AntonymDisjoint Models P Q →
      ∀ x : ℕ, ¬ Models x X) ∧
    -- 6. Counterfactual Quarantine Anti-Mobbing & Strict Conflict Descent
    (∀ (sourceCount : RelationEdge ℕ → ℕ)
       (isFoundational : RelationEdge ℕ → Bool)
       (conflictCount : Finset (RelationEdge ℕ) → ℕ)
       (relations : Finset (RelationEdge ℕ))
       (cand e : RelationEdge ℕ),
      e ∈ relations →
      (2 ≤ sourceCount e ∨ isFoundational e = true) →
      e ∈ (counterfactualKnockoutStep
        sourceCount isFoundational conflictCount relations cand).1) := by
  refine ⟨fun store ans hact hsound => audit_assertion_sound_entails_store store ans hact hsound,
    ?_, fun hpu hpv hne hcp => distinct_primes_lca_and_zero_sibling_bleed hpu hpv hne hcp, ?_,
    fun store Models {X P Q hopsP hopsQ} hresp hP hQ hdisj =>
      plaquette_diamond_antonym_unsat store Models hresp hP hQ hdisj,
    fun sc fn cc rels cand e hmem hprot =>
      counterfactual_quarantine_anti_mobbing sc fn cc rels cand e hmem hprot⟩
  · rcases closed_world_negation_countermodel with ⟨store, e, hnotrel, _, hfalse⟩
    exact ⟨store, e, hnotrel, hfalse⟩
  · intro α uc u hα huc hu
    have hz := (dark_trap_absorbing_zero_vs_linear_floor (α := α) (uc := uc)
      (tMin := 1) (tMax := 2) (u := 0) (by norm_num) (le_refl 0)).1
    have hp := dark_trap_pos_and_quadratic_envelope hα huc hu
    exact ⟨hz, hp.1, hp.2⟩

end

end PrimorialLean.TabulaSoundness
