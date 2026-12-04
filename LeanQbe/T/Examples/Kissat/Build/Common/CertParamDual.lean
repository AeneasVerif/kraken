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

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Kissat.Spec
open Kraken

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
      (A.T.mach.mkState s (A.T.mach.labelAddr hh P.entryFn)) := by
  have hm0 : ((bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) ⋆
      (A.entryFrame s ra b ⋆ R)) (A.T.mach.mem s) := by
    rw [← sep_assoc]; exact hmem
  obtain ⟨m, hm_in, hm_dmem⟩ := KissatCertCommon.sep_exists_eq hm0
  have hm_dmem' : (Eq m ⋆ A.entryFrame s ra b ⋆ R) (A.T.mach.mem s) := by
    rw [sep_assoc]; exact hm_dmem
  have hspec : P.env P.entryFn [i64, i64, i64, i64, i64] [i64]
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr,
        BitVec.ofNat 64 wlen, fuel, ()) m
      (fun r m' =>
        (r.fst = 0#64 ∨ r.fst = 10#64 ∨ r.fst = 20#64) ∧
        (r.fst = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (r.fst = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) m')
      (fun _ _ _ _ => False) := by
    refine P.solve_dual_intro (R := emp) hcfit hwfit (by rw [sep_emp]; exact hm_in) ?_
    intro r m' hdom hu hs _ hm'
    rw [sep_emp] at hm'
    exact ⟨hdom, hu, hs, hm'⟩
  refine eventually_weaken _ _ _ _ ?_
    (solve_of_abi_fnspec A hh P.entryFn hfn cnf_ptr _ work_ptr _ fuel hspec s ra R
      hargs hsp hm_dmem')
  rintro st ⟨hpc, hcal, m', ⟨hdom, hu', hs', hm'⟩, hst⟩
  rw [sep_assoc] at hst
  have hst' := sep_mono (fun _ heq => heq ▸ hm') hst
  rw [← sep_assoc] at hst'
  exact ⟨hpc, hdom, hu', hs', hcal, hst'⟩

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

/-- Exact-bound answer-only dual SAT+UNSAT soundness for ANY `cert : LinkedCert ... M'`. -/
public theorem dual_correct_entry_of_cert (A : ArchKissatAbi) (P : KissatDualPkg)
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
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh P.entryFn)) :=
  dual_correct_of_fnspec A P hh hfn cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hargs hsp hmem

/-- Fixed-`tgtB` dual SAT+UNSAT soundness + framing for ANY `cert : LinkedCert ... M'`. -/
public theorem solve_bytes_dual_maxB_of_cert (A : ArchKissatAbi) (P : KissatDualPkg)
    {M' : Module} {maxB : Nat} (tgtB : Nat := 2048)
    (cert : LinkedCert A.T A.L A.lt A.hcl M' [] [] 0 maxB) (hh : A.T.mach.Host)
    (hfn : A.T.FnSpec hh P.entryFn (P.env P.entryFn [i64, i64, i64, i64, i64] [i64])
      (cert.bound P.entryFn) 0)
    (hble : maxB ≤ tgtB := by omega)
    (hmax : tgtB + A.T.frame.raBytes ≤ 2 ^ 64 := by decide)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : A.stackPre s ra)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      A.entryFrame s ra tgtB ⋆ R) (A.T.mach.mem s)) :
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
          A.exitFrame s tgtB ⋆ R) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh P.entryFn)) :=
  solve_bytes_dual_of_fnspec A P hh
    (Target.FnSpec.mono_stack A.T hfn (Nat.le_trans (cert.bound_le_max _) hble) hmax)
    cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R hargs hsp hmem

/-- Fixed-`tgtB` answer-only dual SAT+UNSAT soundness for ANY `cert : LinkedCert ... M'`. -/
public theorem dual_correct_maxB_of_cert (A : ArchKissatAbi) (P : KissatDualPkg)
    {M' : Module} {maxB : Nat} (tgtB : Nat := 2048)
    (cert : LinkedCert A.T A.L A.lt A.hcl M' [] [] 0 maxB) (hh : A.T.mach.Host)
    (hfn : A.T.FnSpec hh P.entryFn (P.env P.entryFn [i64, i64, i64, i64, i64] [i64])
      (cert.bound P.entryFn) 0)
    (hble : maxB ≤ tgtB := by omega)
    (hmax : tgtB + A.T.frame.raBytes ≤ 2 ^ 64 := by decide)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : A.stackPre s ra)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      A.entryFrame s ra tgtB ⋆ R) (A.T.mach.mem s)) :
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
  dual_correct_of_fnspec A P hh
    (Target.FnSpec.mono_stack A.T hfn (Nat.le_trans (cert.bound_le_max _) hble) hmax)
    cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R hargs hsp hmem

end LeanQbe.T.Examples.Kissat.Build.Common.CertParamDual
