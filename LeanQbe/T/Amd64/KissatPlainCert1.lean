module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Plain
public import LeanQbe.T.Examples.Kissat.PlainFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.KissatPlainOracle

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatPlainCert1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Plain

@[expose] def slice1Mod : Module := { fns := plainFns.take 15, externs := [], exits := [] }

open scoped LeanQbe.T in
seg_cert! seg1
  x64Target x64Layout x64LegalTarget x64LabelClean
  (plainFlatMod.fns.take 15)
  (hints := KissatPlainOracle.hints.take 15)
  (chunkSize := 1) (maxDirs := 450) (pruneExt := false) (staged := true)

theorem cert1_fns_eq : slice1Mod.fns = SegChunks.allFns [seg1] := by
  change plainFns.take 15 = plainFlatMod.fns.take 15 ++ []
  rw [List.append_nil, plainFlatMod_fns_eq]

theorem cert1_link :
    checkLinkList x64Layout [] (SegChunks.allChunks [seg1]) = true := by
  t_kernel_rfl

@[expose] noncomputable def cert1 :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean slice1Mod [] [] 0 2048 :=
  LinkedCert.ofSegs [seg1] cert1_fns_eq cert1_link

end LeanQbe.T.Amd64.KissatPlainCert1
