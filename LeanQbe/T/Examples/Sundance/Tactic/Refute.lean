/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.EncodeSound
public import LeanQbe.T.Examples.Sundance.Tactic.DatatypeSound
public import LeanQbe.T.Examples.Sundance.Tactic.Extends
public import LeanQbe.T.Examples.Sundance.Tactic.ExtendsDecode
public import LeanQbe.T.Examples.Sundance.Proofs.CheckCert

/-!
# Final refutation theorem for `by sundance` (`Sundance/Tactic/Refute.lean`)

`sundance_refute` closes a `by sundance` goal: a model `c` of the reified goal `g` (`g.Holds c`)
cannot exist if
* a run of the verified Sundance checker (`sundanceProc`) on inputs `ins` satisfies its
  postcondition `sundancePost` with return code `1`, so `ins[0]` decodes to a problem `q` with
  `SundanceUnsat q`, and
* the kernel-evaluated `checkProb g ins[0]` confirms that `encode g = some p` and that `q`
  extends `p` (`probExtends`), so `SundanceUnsat p` (`probExtends_unsat`), which contradicts
  `encode_sound`.

`sundance_refute_sized` is the form the tactic uses: when `ins[0]` is a `SizedBytes` literal
`⟨len, n⟩`, the kernel check is `checkProbNat g len n`, which decodes `q` directly from `n`
(`decodeProbNat?`, `Tactic/ExtendsDecode.lean`) instead of materializing the byte list.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Native
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Proofs

@[expose] public section

/-- Kernel check of the tactic: `bytes` decodes to a problem that extends `encode g`. -/
def checkProb (g : Goal) (bytes : List UInt8) : Bool :=
  match encode g, decodeProbBytes? bytes with
  | some p, some q => probExtends p q && p.dts.toList.isEmpty
  | _, _ => false

/-- `checkProb g (SizedBytes.toList ⟨len, n⟩)`, decoding from `n` with `decodeProbNat?`. -/
def checkProbNat (g : Goal) (len n : Nat) : Bool :=
  match encode g, decodeProbNat? len n with
  | some p, some q => probExtends p q && p.dts.toList.isEmpty
  | _, _ => false

end -- @[expose] public section

public section

theorem checkProbNat_eq (g : Goal) (len n : Nat) :
    checkProbNat g len n = checkProb g (SizedBytes.toList ⟨len, n⟩) := by
  simp only [checkProbNat, checkProb, decodeProbNat?_eq]

/-- **Refutation soundness of `by sundance`.** -/
theorem sundance_refute (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : sundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (hchk : checkProb g ins[0] = true) (c : Ctx) (hc : g.Holds c)
    (hdt : g.DtOk c) : False := by
  obtain ⟨_, q, hq, hunsat⟩ := hpost.2 hrc
  cases he : encode g with
  | none => simp [checkProb, he] at hchk
  | some p =>
    simp only [checkProb, he, hq, Bool.and_eq_true, List.isEmpty_iff] at hchk
    exact encode_sound he c hc hdt.encDtOk
      (probExtends_unsat hchk.1 (Array.toList_inj.mp (by simpa using hchk.2)) hunsat)

/-- `sundance_refute` with the kernel-fast check for a `SizedBytes` input `ins[0] = ⟨len, n⟩`. -/
theorem sundance_refute_sized (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : sundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size) (len n : Nat)
    (hins : ins[0] = SizedBytes.toList ⟨len, n⟩) (hchk : checkProbNat g len n = true) (c : Ctx)
    (hc : g.Holds c) (hdt : g.DtOk c) : False :=
  sundance_refute g ins obs hpost hrc h0 (by rw [hins, ← checkProbNat_eq]; exact hchk) c hc hdt

end -- public section

end LeanQbe.T.Examples.Sundance.Tactic
