module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
public import LeanQbe.T.Examples.Cec.KissatLinkMod
public import LeanQbe.T.Examples.Cec.Build.Arm64.Core
public import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

/-! Kernel-checked linked binary certificate for standalone Arm64 CEC. -/

namespace LeanQbe.T.Examples.Cec.Build.Arm64.Linked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Cec.KissatLink LeanQbe.T.Examples.Cec.Src.Module

public section

@[expose] def cecMod : LeanQbe.T.Module := cecPlanLinkedMod

theorem h_cec_fns :
    (cecMod).fns =
      (Bitblast.Build.Arm64.KLinked.kbCoreMod).fns ++ (cecCoreModule).fns :=
  rfl

private def isCecName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    b0.toBitVec.toNat == 99 && b1.toBitVec.toNat == 101 &&
    b2.toBitVec.toNat == 99 && b3.toBitVec.toNat == 95
  | _ => false

private theorem cecCoreLC_code_lt :
    ((chunksCode Core.cecCoreLC.chunks).map armDirSize).sum < 2 ^ 63 :=
  of_decide_eq_true (by t_kernel_rfl)

theorem h_cec_link :
    LeanQbe.T.checkLinkList armLayout ([] : List (SigEntry × Nat))
        ((Bitblast.Build.Arm64.KLinked.kbCoreCert).chunks ++
          (Core.cecCoreLC).chunks) = true := by
  refine Bitblast.Build.Arm64.KLinked.checkLinkList_append_disj
    Bitblast.Build.Arm64.KLinked.kbCoreCert.chunks Core.cecCoreLC.chunks
    Bitblast.Build.Arm64.KLinked.kbCoreCert.linkCheck Core.cecCoreLC.linkCheck
    (by t_kernel_rfl) ?_ ?_
  · rw [← Bitblast.Build.Arm64.KLinked.kbCoreCert.fns_eq, ← Core.cecCoreLC.fns_eq]
    exact Bitblast.Build.Arm64.KLinked.disj_of_pred isCecName
      (by t_kernel_rfl) (by t_kernel_rfl)
  · exact Bitblast.Build.Arm64.KLinked.progSmall_append_lt63 armDirSize (fun _ => rfl) _ _
      Bitblast.Build.Arm64.KLinked.kbCore_code_lt cecCoreLC_code_lt

@[expose] noncomputable def cecCert :
    LeanQbe.T.LinkedCert armTarget armLayout armLegalTarget armLabelClean
        cecMod ([] : List (SigEntry × Nat)) [] 0 4096 :=
  (Bitblast.Build.Arm64.KLinked.kbCoreCert).append Core.cecCoreLC h_cec_fns h_cec_link

theorem cec_fns_eq : EmitData.fns = LeanQbe.T.chunksFns (cecCert).chunks :=
  (cecCert).fns_eq

theorem cec_bound_le : (cecCert).bound "cec_check_bytes" ≤ 4096 :=
  LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bound_le_maxBound cecCert "cec_check_bytes"

theorem cec_bound_eq : (cecCert).bound "cec_check_bytes" = 1904 := by
  t_kernel_rfl

theorem cec_bound_le_2048 : (cecCert).bound "cec_check_bytes" ≤ 2048 :=
  LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bound_le_of_eq cec_bound_eq (by decide)

theorem cec_bounds_le :
    ((cecCert).bounds.all fun p => Nat.ble p.2 4096) = true :=
  LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bounds_all_ble_maxBound cecCert

theorem cec_hints_eq : EmitData.hints = LeanQbe.T.chunksHints (cecCert).chunks := by
  dsimp only [EmitData.hints, cecCert, LinkedCert.append,
    Bitblast.Build.Arm64.KLinked.kbCoreCert, Bitblast.Build.Arm64.Core.coreLC,
    LinkedCert.ofSegs]
  rw [CertHelpers.chunksHints_append, CertHelpers.chunksHints_append,
    ← Bitblast.Build.Arm64.KLinked.h_kissat_hints,
    ← Bitblast.Build.Arm64.KHints.S15.core_hints_eq]
  kb_hints_unfold LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core

theorem cec_emit_eq :
    LeanQbe.T.compileModule armIsa armLegalTarget (armTarget).frame.raBytes
        ([] : List (SigEntry × Nat)) [] 0 EmitData.fns EmitData.hints =
      Except.ok ((cecCert).code, (cecCert).bounds) :=
  LeanQbe.T.Examples.Bitblast.Build.LinkedElab.compileModule_of_linkedCert
    cecCert cec_fns_eq cec_hints_eq

end

end LeanQbe.T.Examples.Cec.Build.Arm64.Linked
