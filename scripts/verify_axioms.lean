/-
Copyright (c) 2026 Sebastian Schepis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Schepis
-/
import PrimorialLean

/-!
# Kernel Axiom Audit for `primorial-lean`

Run via:
```bash
lake env lean scripts/verify_axioms.lean
```
Verifies that both top-level public referee certificates depend strictly on Lean 4's standard
foundational axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorryAx` and zero
`Lean.ofReduceBool` (`native_decide`).
-/

#print axioms PrimorialLean.Papers.SchepisPhillips2026.schepis_phillips_2026_complete_certificate
#print axioms PrimorialLean.Papers.CommunicationsI_IX.communications_I_IX_open_core_certificate
#print axioms PrimorialLean.TabulaSoundness.tabula_soundness_complete_certificate
