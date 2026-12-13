/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# FrameCalc WP Proof for `kitten_max_vars` (`Proofs.Kitten.kitten_max_vars`)

Zero `Proof.*` imports, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private theorem kittenMaxVars_bv64_eq {cap : Nat} (hlt : cap < 2 ^ 64) :
    let cap64 := BitVec.ofNat 64 cap
    let r64 : BitVec 64 :=
      if cap64 < 24576#64 then 0#64
      else if 524288#64 ≤ cap64 then 8192#64
      else
        let raw := ((cap64 - 1312#64) / 45#64) &&& 0xFFFFFFFFFFFFFFC0#64
        if raw < 512#64 then 512#64 else if 8192#64 < raw then 8192#64 else raw
    r64 = BitVec.ofNat 64 (kittenMaxVars cap) := by
  dsimp only; unfold kittenMaxVars kittenMinScr kittenMaxVCap; grind

/-- FrameCalc `Func.wp` proof for `kitten_max_vars`. -/
public theorem kitten_max_vars_wp (Γ : Env) :
    ∀ args m Q X, kittenMaxVarsSpec args m Q X →
      Func.wp Γ kitten_max_vars_body args m Q X := by
  rintro ⟨cap, ⟨⟩⟩ m Q X hQ
  have hbv := kittenMaxVars_bv64_eq cap.isLt
  have hcap : BitVec.ofNat 64 cap.toNat = cap := BitVec.eq_of_toNat_eq (by simp)
  dsimp only at hbv; rw [hcap] at hbv
  rw [show (0#64 : BitVec 64) = 0 from rfl, show (512#64 : BitVec 64) = 512 from rfl,
    show (1312#64 : BitVec 64) = 1312 from rfl, show (45#64 : BitVec 64) = 45 from rfl,
    show (8192#64 : BitVec 64) = 8192 from rfl, show (24576#64 : BitVec 64) = 24576 from rfl,
    show (524288#64 : BitVec 64) = 524288 from rfl,
    show (0xFFFFFFFFFFFFFFC0#64 : BitVec 64) = 18446744073709551552 from rfl] at hbv
  dsimp only [kittenMaxVarsSpec] at hQ; rw [← hbv] at hQ
  unfold Func.wp kitten_max_vars_body
  sym =>
    fsteps
    all_goals ftactic =>
      exact Eq.mp (congrArg (fun v => Q (v, ()) m) (by
        repeat (first | rfl | wnf_omega | split))) hQ

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
