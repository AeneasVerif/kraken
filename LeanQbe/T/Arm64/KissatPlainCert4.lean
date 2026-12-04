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

namespace LeanQbe.T.Arm64.KissatPlainCert4

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Plain LeanQbe.T.Arm64.KissatPlainBounds

@[expose] def slice4Mod : Module :=
  { fns := (plainFns.drop 40).take 7, externs := [], exits := [] }

open scoped LeanQbe.T in
seg_cert! seg4
  armTarget armLayout armLegalTarget armLabelClean
  ((plainFlatMod.fns.drop 40).take 7)
  (hints := (KissatPlainOracle.hints.drop 40).take 7)
  (ext := plainExtPrefix 40) (chunkSize := 1) (maxDirs := 450) (pruneExt := false)
  (staged := true)

theorem cert4_fns_eq : slice4Mod.fns = SegChunks.allFns [seg4] := by
  change (plainFns.drop 40).take 7 = ((plainFlatMod.fns.drop 40).take 7) ++ []
  rw [List.append_nil, plainFlatMod_fns_eq]

theorem cert4_link :
    checkLinkList armLayout (plainExtPrefix 40) (SegChunks.allChunks [seg4]) = true := by
  t_kernel_rfl

@[expose] noncomputable def cert4 :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      slice4Mod (plainExtPrefix 40) [] 0 2048 :=
  LinkedCert.ofSegs [seg4] cert4_fns_eq cert4_link

end LeanQbe.T.Arm64.KissatPlainCert4
