module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Plain
public import LeanQbe.T.Examples.Kissat.PlainFlat
public import LeanQbe.T.Arm64.KissatPlainBounds
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.KissatPlainBounds
meta import LeanQbe.T.Arm64.KissatPlainOracle

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatPlainCert6

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Plain LeanQbe.T.Arm64.KissatPlainBounds

@[expose] def slice6Mod : Module :=
  { fns := plainFns.drop 52, externs := [], exits := [] }

open scoped LeanQbe.T in
seg_cert! seg6
  armTarget armLayout armLegalTarget armLabelClean
  (plainFlatMod.fns.drop 52)
  (hints := KissatPlainOracle.hints.drop 52)
  (ext := plainExtPrefix 52) (chunkSize := 1) (maxDirs := 450) (pruneExt := false)
  (staged := true)

theorem cert6_fns_eq : slice6Mod.fns = SegChunks.allFns [seg6] := by
  change plainFns.drop 52 = (plainFlatMod.fns.drop 52) ++ []
  rw [List.append_nil, plainFlatMod_fns_eq]

theorem cert6_link :
    checkLinkList armLayout (plainExtPrefix 52) (SegChunks.allChunks [seg6]) = true := by
  t_kernel_rfl

@[expose] noncomputable def cert6 :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      slice6Mod (plainExtPrefix 52) [] 0 2048 :=
  LinkedCert.ofSegs [seg6] cert6_fns_eq cert6_link

end LeanQbe.T.Arm64.KissatPlainCert6
