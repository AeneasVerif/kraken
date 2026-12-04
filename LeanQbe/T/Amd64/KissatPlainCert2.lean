module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Plain
public import LeanQbe.T.Examples.Kissat.PlainFlat
public import LeanQbe.T.Amd64.KissatPlainBounds
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.KissatPlainBounds
meta import LeanQbe.T.Amd64.KissatPlainOracle

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatPlainCert2

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Plain LeanQbe.T.Amd64.KissatPlainBounds

@[expose] def slice2Mod : Module :=
  { fns := (plainFns.drop 15).take 14, externs := [], exits := [] }

open scoped LeanQbe.T in
seg_cert! seg2
  x64Target x64Layout x64LegalTarget x64LabelClean
  ((plainFlatMod.fns.drop 15).take 14)
  (hints := (KissatPlainOracle.hints.drop 15).take 14)
  (ext := plainExtPrefix 15) (chunkSize := 1) (maxDirs := 450) (pruneExt := false)
  (staged := true)

theorem cert2_fns_eq : slice2Mod.fns = SegChunks.allFns [seg2] := by
  change (plainFns.drop 15).take 14 = ((plainFlatMod.fns.drop 15).take 14) ++ []
  rw [List.append_nil, plainFlatMod_fns_eq]

theorem cert2_link :
    checkLinkList x64Layout (plainExtPrefix 15) (SegChunks.allChunks [seg2]) = true := by
  t_kernel_rfl

@[expose] noncomputable def cert2 :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      slice2Mod (plainExtPrefix 15) [] 0 2048 :=
  LinkedCert.ofSegs [seg2] cert2_fns_eq cert2_link

end LeanQbe.T.Amd64.KissatPlainCert2
