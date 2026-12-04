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

namespace LeanQbe.T.Arm64.KissatPlainCert5

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Plain LeanQbe.T.Arm64.KissatPlainBounds

@[expose] def slice5Mod : Module :=
  { fns := (plainFns.drop 47).take 5, externs := [], exits := [] }

open scoped LeanQbe.T in
seg_cert! seg5
  armTarget armLayout armLegalTarget armLabelClean
  ((plainFlatMod.fns.drop 47).take 5)
  (hints := (KissatPlainOracle.hints.drop 47).take 5)
  (ext := plainExtPrefix 47) (chunkSize := 1) (maxDirs := 450) (pruneExt := false)
  (staged := true)

theorem cert5_fns_eq : slice5Mod.fns = SegChunks.allFns [seg5] := by
  change (plainFns.drop 47).take 5 = ((plainFlatMod.fns.drop 47).take 5) ++ []
  rw [List.append_nil, plainFlatMod_fns_eq]

theorem cert5_link :
    checkLinkList armLayout (plainExtPrefix 47) (SegChunks.allChunks [seg5]) = true := by
  t_kernel_rfl

@[expose] noncomputable def cert5 :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      slice5Mod (plainExtPrefix 47) [] 0 2048 :=
  LinkedCert.ofSegs [seg5] cert5_fns_eq cert5_link

end LeanQbe.T.Arm64.KissatPlainCert5
