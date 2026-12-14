/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertInlineProof
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
import LeanQbe.T.AbiLemmas

/-!
# Target-Parametric Dual SAT+UNSAT Combinators (`Build.Common.CertParamDual`)

Reusable dual SAT+UNSAT (`r = 20#64 → Unsat`, `r = 10#64 → ∃ cnf α, Sat`) machine-code
lifting combinators parameterized over `KissatCertCommon.ArchKissatAbi` and
`Spec.KissatDualPkg` (`0` `Kissat.Proof.*` imports, `0` `Full*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Build.Common.CertParamDual

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Kissat.Spec
open Kraken

private theorem abiGprHolds_i64 {r v : BitVec 64} (h : r = v) :
    AbiGprHolds r i64 v :=
  ⟨Nat.le_refl _, h.trans (BitVec.setWidth_eq v).symm⟩

/-- Construct `T.ArgsIn` for a 6-arg `i64` entry from `assignArgs` and 6 register equalities. -/
public theorem argsIn6_of_regs {T : Target} {s : T.mach.MData}
    {r0 r1 r2 r3 r4 r5 : T.toIsa.Reg} {a0 a1 a2 a3 a4 a5 : BitVec 64}
    (hassign : T.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr r0, .gpr r1, .gpr r2, .gpr r3, .gpr r4, .gpr r5, ()))
    (h0 : T.mach.getGpr s r0 = a0) (h1 : T.mach.getGpr s r1 = a1)
    (h2 : T.mach.getGpr s r2 = a2) (h3 : T.mach.getGpr s r3 = a3)
    (h4 : T.mach.getGpr s r4 = a4) (h5 : T.mach.getGpr s r5 = a5) :
    T.ArgsIn (as := [i64, i64, i64, i64, i64, i64]) (a0, a1, a2, a3, a4, a5, ()) s :=
  ⟨_, hassign,
    .cons (abiGprHolds_i64 h0) (.cons (abiGprHolds_i64 h1) (.cons (abiGprHolds_i64 h2)
      (.cons (abiGprHolds_i64 h3) (.cons (abiGprHolds_i64 h4)
        (.cons (abiGprHolds_i64 h5) .nil)))))⟩

private theorem solve_bytes_dual_core (A : ArchKissatAbi) (hh : A.T.mach.Host) (entryFn : Sym)
    {as : List Ty} {b : Nat} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec hh entryFn spec b 0) (args : Tup Val as)
    (cnf_ptr work_ptr : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    {P : BitVec 64 → Prop}
    (hintro : ∀ {m : Mem 64} {Q : Post [i64]},
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) m →
      (∀ r m', P r → (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) m' → Q (r, ()) m') →
      spec args m Q (fun _ _ _ _ => False))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn args s) (hsp : A.stackPre s ra)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      A.entryFrame s ra b ⋆ R) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        P (A.retGpr (A.T.mach.data st)) ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          A.exitFrame s b ⋆ R) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh entryFn)) := by
  have hm0 : ((bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) ⋆
      (A.entryFrame s ra b ⋆ R)) (A.T.mach.mem s) := by
    rw [← sep_assoc]; exact hmem
  obtain ⟨m, hm_in, hm_dmem⟩ := KissatCertCommon.sep_exists_eq hm0
  have hm_dmem' : (Eq m ⋆ A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra b ⋆ R)
      (A.T.mach.mem s) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) (by rw [sep_assoc]; exact hm_dmem)
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hspec := hintro hm_in (Q := fun r m' =>
    P r.fst ∧ (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) m')
    (fun _ _ hp hm' => ⟨hp, hm'⟩)
  refine eventually_weaken _ _ _ _ ?_
    (hfn args m _ (fun _ _ _ _ => False) hspec s ra R hargs hra hspE hm_dmem')
  rintro st (⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨hp, hm'⟩, hrets, hrest, hst⟩ | ⟨_, _, _, _, hx, _⟩)
  · have hret : A.retGpr (A.T.mach.data st) = rv := A.retGpr_eq_of_retsIn hrets
    rw [← hret] at hp
    have hst1 := sep_mono_mid (fun _ hex => A.exitFrame_of_exit hex) hst
    rw [sep_assoc] at hst1
    have hst' := sep_mono (fun _ heq => heq ▸ hm') hst1
    rw [← sep_assoc] at hst'
    exact ⟨hpc, hp, A.calleeSpOk_of_restored hrest, hst'⟩
  · exact hx.elim

/-- Lift an arbitrary `A.T.FnSpec` for `P.entryFn` to machine-code dual SAT+UNSAT soundness
with heap and callee-saved register framing. -/
public theorem solve_bytes_dual_of_fnspec (A : ArchKissatAbi) (P : KissatDualPkg)
    (hh : A.T.mach.Host) {b : Nat}
    (hfn : A.T.FnSpec hh P.entryFn (P.env P.entryFn [i64, i64, i64, i64, i64] [i64]) b 0)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : A.stackPre s ra)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      A.entryFrame s ra b ⋆ R) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 0#64 ∨
          A.retGpr (A.T.mach.data st) = 10#64 ∨
          A.retGpr (A.T.mach.data st) = 20#64) ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (A.retGpr (A.T.mach.data st) = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          A.exitFrame s b ⋆ R) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh P.entryFn)) :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, ⟨hdom, hu, hs⟩, hcal, hst⟩ => ⟨hpc, hdom, hu, hs, hcal, hst⟩)
    (solve_bytes_dual_core A hh P.entryFn hfn _ cnf_ptr work_ptr cnfBytes wlen
      (P := fun r =>
        (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
        (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      (fun hm_in hQ =>
        P.solve_dual_intro (R := emp) hcfit hwfit (by rw [sep_emp]; exact hm_in)
          (fun r m' hdom hu hs _ hm' => hQ r m' ⟨hdom, hu, hs⟩ (by rwa [sep_emp] at hm')))
      s ra R (A.argsIn_of_args5 hargs) hsp hmem)

/-- Lift an arbitrary 6-argument `A.T.FnSpec` (such as `"kissat_solve_bytes_cfg"`) to
machine-code dual SAT+UNSAT + `Extra` soundness with heap and callee-saved register framing. -/
public theorem solve_bytes_cfg_dual_of_fnspec (A : ArchKissatAbi)
    (hh : A.T.mach.Host) (entryFn : Sym) {b : Nat}
    {spec : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hfn : A.T.FnSpec hh entryFn spec b 0)
    (cnf_ptr work_ptr fuel cfg_id : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    {Extra : Prop}
    (hintro : ∀ {m : Mem 64} {Q : Post [i64]},
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) m →
      (∀ r m',
        Extra →
        (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
        (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
        (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) →
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) m' →
        Q (r, ()) m') →
      spec (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr,
        BitVec.ofNat 64 wlen, fuel, cfg_id, ()) m Q (fun _ _ _ _ => False))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr,
        BitVec.ofNat 64 wlen, fuel, cfg_id, ()) s)
    (hsp : A.stackPre s ra)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      A.entryFrame s ra b ⋆ R) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        Extra ∧
        (A.retGpr (A.T.mach.data st) = 0#64 ∨
          A.retGpr (A.T.mach.data st) = 10#64 ∨
          A.retGpr (A.T.mach.data st) = 20#64) ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (A.retGpr (A.T.mach.data st) = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          A.exitFrame s b ⋆ R) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh entryFn)) :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, ⟨hex, hdom, hu, hs⟩, hcal, hst⟩ => ⟨hpc, hex, hdom, hu, hs, hcal, hst⟩)
    (solve_bytes_dual_core A hh entryFn hfn _ cnf_ptr work_ptr cnfBytes wlen
      (P := fun r =>
        Extra ∧
        (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
        (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      (fun hm_in hQ => hintro hm_in fun r m' hex hdom hu hs hm' =>
        hQ r m' ⟨hex, hdom, hu, hs⟩ hm')
      s ra R hargs hsp hmem)

/-- Answer-only dual SAT+UNSAT projection of `solve_bytes_dual_of_fnspec`. -/
public theorem dual_correct_of_fnspec (A : ArchKissatAbi) (P : KissatDualPkg)
    (hh : A.T.mach.Host) {b : Nat}
    (hfn : A.T.FnSpec hh P.entryFn (P.env P.entryFn [i64, i64, i64, i64, i64] [i64]) b 0)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : A.stackPre s ra)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      A.entryFrame s ra b ⋆ R) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 0#64 ∨
          A.retGpr (A.T.mach.data st) = 10#64 ∨
          A.retGpr (A.T.mach.data st) = 20#64) ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (A.retGpr (A.T.mach.data st) = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh P.entryFn)) :=
  eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    (solve_bytes_dual_of_fnspec A P hh hfn cnf_ptr work_ptr fuel cnfBytes wlen
      hcfit hwfit s ra R hargs hsp hmem)

/-- Exact-bound dual SAT+UNSAT soundness + framing for ANY `cert : LinkedCert ... M'`. -/
public theorem solve_bytes_dual_entry_of_cert (A : ArchKissatAbi) (P : KissatDualPkg)
    {M' : Module} {maxB : Nat} (cert : LinkedCert A.T A.L A.lt A.hcl M' [] [] 0 maxB)
    (hh : A.T.mach.Host)
    (hfn : A.T.FnSpec hh P.entryFn (P.env P.entryFn [i64, i64, i64, i64, i64] [i64])
      (cert.bound P.entryFn) 0)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : A.stackPre s ra)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      A.entryFrame s ra (cert.bound P.entryFn) ⋆ R) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 0#64 ∨
          A.retGpr (A.T.mach.data st) = 10#64 ∨
          A.retGpr (A.T.mach.data st) = 20#64) ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (A.retGpr (A.T.mach.data st) = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          A.exitFrame s (cert.bound P.entryFn) ⋆ R) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh P.entryFn)) :=
  solve_bytes_dual_of_fnspec A P hh hfn cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hargs hsp hmem

end LeanQbe.T.Examples.Kissat.Build.Common.CertParamDual
