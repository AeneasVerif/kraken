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

namespace LeanQbe.T.Arm64.KissatPlainCert3

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Plain LeanQbe.T.Arm64.KissatPlainBounds

@[expose] def slice3Mod : Module :=
  { fns := (plainFns.drop 29).take 11, externs := [], exits := [] }

open scoped LeanQbe.T in
seg_cert! seg3
  armTarget armLayout armLegalTarget armLabelClean
  ((plainFlatMod.fns.drop 29).take 11)
  (hints := (KissatPlainOracle.hints.drop 29).take 11)
  (ext := plainExtPrefix 29) (chunkSize := 1) (maxDirs := 450) (pruneExt := false)
  (staged := true)

theorem cert3_fns_eq : slice3Mod.fns = SegChunks.allFns [seg3] := by
  change (plainFns.drop 29).take 11 = ((plainFlatMod.fns.drop 29).take 11) ++ []
  rw [List.append_nil, plainFlatMod_fns_eq]

theorem cert3_link :
    checkLinkList armLayout (plainExtPrefix 29) (SegChunks.allChunks [seg3]) = true := by
  t_kernel_rfl

@[expose] noncomputable def cert3 :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      slice3Mod (plainExtPrefix 29) [] 0 2048 :=
  LinkedCert.ofSegs [seg3] cert3_fns_eq cert3_link

end LeanQbe.T.Arm64.KissatPlainCert3
