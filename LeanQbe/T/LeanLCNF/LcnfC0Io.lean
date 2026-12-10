/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Io.Program

/-!
# Top-Level `LeanLCNF` Re-Exports for Wave-A3 `rtC0IoMod` (`LcnfC0Io`)

Exposes `rtC0IoMod`, `rtC0IoFns`, `rtC0IoHostExterns`, `linkLcnfWithRtC0Io`, and their `<= std3`
well-formedness, acyclicity, ABI-register-budget, and `rtCalls`/`sh3RtCalls` coverage theorems
directly in namespace `LeanQbe.T.LeanLCNF`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

@[expose] public section

abbrev rtC0IoHostExterns : List Extern := Runtime.Io.rtC0IoHostExterns
abbrev rtC0IoFns : List Fn := Runtime.Io.rtC0IoFns
abbrev rtC0IoMod : Module := Runtime.Io.rtC0IoMod
abbrev linkLcnfWithRtC0Io := Runtime.Io.linkLcnfWithRtC0Io
abbrev rtC0SelfHostFns : List Fn := Runtime.Io.rtC0SelfHostFns
abbrev rtC0SelfHostMod : Module := Runtime.Io.rtC0SelfHostMod
abbrev linkLcnfWithRtC0SelfHost := Runtime.Io.linkLcnfWithRtC0SelfHost

end

public section

theorem rtC0IoMod_fns_wf : ∀ f ∈ rtC0IoMod.fns, f.Wf :=
  Runtime.Io.rtC0IoMod_fns_wf

theorem rtC0IoMod_allFns_wf : AllFns Fn.Wf rtC0IoMod.fns :=
  Runtime.Io.rtC0IoMod_allFns_wf

theorem rtC0IoFns_length : rtC0IoFns.length = 123 :=
  Runtime.Io.rtC0IoFns_length

theorem rtC0IoHostExterns_length : rtC0IoHostExterns.length = 19 :=
  Runtime.Io.rtC0IoHostExterns_length

theorem rtC0IoMod_checkAcyclic : rtC0IoMod.checkAcyclic = true :=
  Runtime.Io.rtC0IoMod_checkAcyclic

theorem rtC0IoMod_namesNodup : rtC0IoMod.namesNodup :=
  Runtime.Io.rtC0IoMod_namesNodup

theorem rtC0IoMod_sysv_args_le_6 : ∀ f ∈ rtC0IoMod.fns, f.as.length ≤ 6 :=
  Runtime.Io.rtC0IoMod_sysv_args_le_6

theorem rtC0IoMod_rtCalls_sigs_match :
    (∀ entry ∈ rtCalls,
      entry.1 ∉ ["lcnf_float_bin", "lcnf_float_un", "lcnf_float_of_sci"] →
      entry ∈ rtC0IoMod.fns.map Fn.sig) ∧
    (∀ entry ∈ sh3RtCalls, entry ∈ rtC0IoMod.fns.map Fn.sig) :=
  Runtime.Io.rtC0IoMod_rtCalls_sigs_match

theorem rtC0SelfHostMod_fns_wf : ∀ f ∈ rtC0SelfHostMod.fns, f.Wf :=
  Runtime.Io.rtC0SelfHostMod_fns_wf

theorem rtC0SelfHostMod_allFns_wf : AllFns Fn.Wf rtC0SelfHostMod.fns :=
  Runtime.Io.rtC0SelfHostMod_allFns_wf

theorem rtC0SelfHostFns_length : rtC0SelfHostFns.length = 152 :=
  Runtime.Io.rtC0SelfHostFns_length

theorem rtC0SelfHostMod_checkAcyclic : rtC0SelfHostMod.checkAcyclic = true :=
  Runtime.Io.rtC0SelfHostMod_checkAcyclic

theorem rtC0SelfHostMod_namesNodup : rtC0SelfHostMod.namesNodup :=
  Runtime.Io.rtC0SelfHostMod_namesNodup

theorem rtC0SelfHostMod_sysv_args_le_6 : ∀ f ∈ rtC0SelfHostMod.fns, f.as.length ≤ 6 :=
  Runtime.Io.rtC0SelfHostMod_sysv_args_le_6

theorem rtC0SelfHostMod_rtCalls_sigs_match :
    (∀ entry ∈ rtCalls, entry ∈ rtC0SelfHostMod.fns.map Fn.sig) ∧
    (∀ entry ∈ sh3RtCalls, entry ∈ rtC0SelfHostMod.fns.map Fn.sig) ∧
    (∀ entry ∈ sh4RtCalls, entry ∈ rtC0SelfHostMod.fns.map Fn.sig) :=
  Runtime.Io.rtC0SelfHostMod_rtCalls_sigs_match

end

end LeanQbe.T.LeanLCNF
