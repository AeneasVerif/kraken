/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Link
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas

/-!
# Front-Door Non-Vacuity Witnesses (`Cec/FrontDoor/Proofs/FullNv.lean`)

Establishes static (`NV-0`) and kernel-reduced `Func.wp` (`NV-1`, via `NvKit.InterpPin.runCall`
over `cecFrontDoorLinkedMod` and `FrontDoor.SharedSpine`) non-vacuity witnesses for
`cec_check_aiger_pair` across combinational accept (`20#64`), combinational CEX (`10#64`), and
sequential `RMAP1` accept (`20#64` + `TraceEquiv`) (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor

/-! ## 1. Concrete Binary AIGER, `RMAP1` & `CEH2` Fixtures -/

/-- `L = 0` gold circuit (`I = 2, L = 0, O = 1, A = 1`): `"aig 3 2 0 1 1\n6\n"` + `[2, 2]`. -/
@[expose] public def combGoldBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x31, 0x0a
  , 0x36, 0x0a, 0x02, 0x02 ]

/-- `L = 0` impl circuit (`I = 2, L = 0, O = 1, A = 2`): `"aig 4 2 0 1 2\n8\n"` + `[2, 2, 2, 0]`. -/
@[expose] public def combImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x34, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x32, 0x0a
  , 0x38, 0x0a, 0x02, 0x02, 0x02, 0x00 ]

/-- `L = 0` non-equiv impl (`I = 2, L = 0, O = 1, A = 0`): `"aig 2 2 0 1 0\n2\n"`. -/
@[expose] public def neImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x32, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x30, 0x0a
  , 0x32, 0x0a ]

/-- `CEH2` counterexample hint (`CEC_OP_CEX_PI = 5`, `op_len = 8`, `n_words = 1`, `x0 = 1`). -/
@[expose] public def neCexHintsBs : List UInt8 :=
  [ 0x43, 0x45, 0x48, 0x32, 1, 0, 0, 0, 5, 0, 0, 0, 8, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0 ]

/-- `L = 1` gold seq (`I = 1, L = 1, O = 1, A = 1`): `"aig 3 1 1 1 1\n6\n6\n"` + `[2, 2]`. -/
@[expose] public def seqGoldBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x0a
  , 0x36, 0x0a, 0x36, 0x0a, 0x02, 0x02 ]

/-- `L = 1` impl seq (`I = 1, L = 1, O = 1, A = 2`): `"aig 4 1 1 1 2\n8\n8\n"` + `[2, 2, 2, 0]`. -/
@[expose] public def seqImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x34, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x32, 0x0a
  , 0x38, 0x0a, 0x38, 0x0a, 0x02, 0x02, 0x02, 0x00 ]

/-- Explicit `RMAP1` mapping `L1 = 1` latch `0` identically to `gold` latch `0` (`0` PI consts). -/
@[expose] public def seqRmapBs : List UInt8 :=
  [ 0x52, 0x4D, 0x50, 0x31, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ]

@[expose] public def combGoldSeq : AigerSeq :=
  { I := 2, L := 0, O := 1, A := 1, latchNext := #[], latchReset := #[],
    outs := #[6], ands := #[(2, 4)] }

@[expose] public def combImplSeq : AigerSeq :=
  { I := 2, L := 0, O := 1, A := 2, latchNext := #[], latchReset := #[],
    outs := #[8], ands := #[(2, 4), (6, 6)] }

@[expose] public def neImplSeq : AigerSeq :=
  { I := 2, L := 0, O := 1, A := 0, latchNext := #[], latchReset := #[],
    outs := #[2], ands := #[] }

@[expose] public def seqGoldSeq : AigerSeq :=
  { I := 1, L := 1, O := 1, A := 1, latchNext := #[6], latchReset := #[.zero],
    outs := #[6], ands := #[(2, 4)] }

@[expose] public def seqImplSeq : AigerSeq :=
  { I := 1, L := 1, O := 1, A := 2, latchNext := #[8], latchReset := #[.zero],
    outs := #[8], ands := #[(2, 4), (6, 6)] }

@[expose] public def seqRmap : RMap := { entries := #[.goldBit 0 false], piConsts := [] }
@[expose] public def emptyRmap : RMap := { entries := #[], piConsts := [] }

public theorem combGold_parse : parseAigerSeq combGoldBs = some combGoldSeq := by t_kernel_rfl
public theorem combImpl_parse : parseAigerSeq combImplBs = some combImplSeq := by t_kernel_rfl
public theorem neImpl_parse : parseAigerSeq neImplBs = some neImplSeq := by t_kernel_rfl
public theorem seqGold_parse : parseAigerSeq seqGoldBs = some seqGoldSeq := by t_kernel_rfl
public theorem seqImpl_parse : parseAigerSeq seqImplBs = some seqImplSeq := by t_kernel_rfl
public theorem seqRmap_parse : parseRMap seqRmapBs 1 1 1 = some seqRmap := by t_kernel_rfl
public theorem emptyRmap_parse : parseRMap [] 2 0 0 = some emptyRmap := by t_kernel_rfl

private theorem combProb_eq :
    buildStepMiterProb combGoldSeq combImplSeq emptyRmap =
      some { orig := { A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] }, outs := [(6, 10)] } := by
  t_kernel_rfl

private theorem neProb_eq :
    buildStepMiterProb combGoldSeq neImplSeq emptyRmap =
      some { orig := { A := 2, nodes := #[(2, 4)] }, outs := [(6, 2)] } := by
  t_kernel_rfl

private theorem seqProb_eq :
    buildStepMiterProb seqGoldSeq seqImplSeq seqRmap =
      some { orig := { A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] }
           , outs := [(6, 10), (6, 10)] } := by
  t_kernel_rfl

/-- Static `NV-0` equivalence certificate for `(combGoldBs, combImplBs)`. -/
public theorem fd_nv_comb_equiv : FdMiterRel combGoldBs combImplBs [] MiterEquiv := by
  refine ⟨combGoldSeq, combImplSeq, emptyRmap, _,
    combGold_parse, combImpl_parse, emptyRmap_parse, combProb_eq, fun ρ q hq => ?_⟩
  simp only [CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq; exact SharedSpine.eval_2pi_3g_6_10 ρ

/-- Static `NV-0` non-equivalence certificate for `(combGoldBs, neImplBs)`. -/
public theorem fd_nv_comb_nonequiv : FdMiterRel combGoldBs neImplBs [] MiterNonEquiv :=
  ⟨combGoldSeq, neImplSeq, emptyRmap, _,
    combGold_parse, neImpl_parse, emptyRmap_parse, neProb_eq,
    ⟨fun i => i == 1, (6, 2), List.mem_cons_self, by decide⟩⟩

/-- Static `NV-0` step-miter equivalence certificate for `(seqGoldBs, seqImplBs, seqRmapBs)`. -/
public theorem fd_nv_seq_equiv : FdMiterRel seqGoldBs seqImplBs seqRmapBs MiterEquiv := by
  refine ⟨seqGoldSeq, seqImplSeq, seqRmap, _,
    seqGold_parse, seqImpl_parse, seqRmap_parse, seqProb_eq, fun ρ q hq => ?_⟩
  simp only [CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact SharedSpine.eval_2pi_3g_6_10 ρ

/-! ## 2. Shared `3072`-Byte Depth-12 `SlabMem` Runner & Kernel-Reduced `NV-1` Witnesses -/

public abbrev fdNvDescPtr : BitVec 64 := SharedSpine.fdNvDescPtr
public abbrev fdNvAig0Ptr : BitVec 64 := SharedSpine.fdNvAig0Ptr
public abbrev fdNvWorkPtr : BitVec 64 := SharedSpine.fdNvWorkPtr
public abbrev fdNvWorkCap : BitVec 64 := SharedSpine.fdNvWorkCap
public abbrev fdNvWorkBs : List UInt8 := SharedSpine.fdNvWorkBs
public abbrev FdNvCase : Type := SharedSpine.FdNvCase

namespace FdNvCase
public abbrev aig1Ptr (c : FdNvCase) : BitVec 64 := SharedSpine.FdNvCase.aig1Ptr c
public abbrev rmapPtr (c : FdNvCase) : BitVec 64 := SharedSpine.FdNvCase.rmapPtr c
public abbrev hintsPtr (c : FdNvCase) : BitVec 64 := SharedSpine.FdNvCase.hintsPtr c
public abbrev desc (c : FdNvCase) : CecPairDescState := SharedSpine.FdNvCase.desc c
public abbrev descBs (c : FdNvCase) : List UInt8 := SharedSpine.FdNvCase.descBs c
public abbrev preBs (c : FdNvCase) : List UInt8 := SharedSpine.FdNvCase.preBs c
public abbrev padPtr (c : FdNvCase) : BitVec 64 := SharedSpine.FdNvCase.padPtr c
public abbrev padBs (c : FdNvCase) : List UInt8 := SharedSpine.FdNvCase.padBs c
public abbrev slabBytes (c : FdNvCase) : List UInt8 := SharedSpine.FdNvCase.slabBytes c
public abbrev mem (c : FdNvCase) : Mem 64 := SharedSpine.FdNvCase.mem c
public abbrev slab (c : FdNvCase) : SlabMem := SharedSpine.FdNvCase.slab c
public theorem slabBytes_len (c : FdNvCase) : c.slabBytes.length = 3072 :=
  SharedSpine.FdNvCase.slabBytes_len c
public theorem slab_rel (c : FdNvCase) : c.slab.Rel c.mem := SharedSpine.FdNvCase.slab_rel c
end FdNvCase

@[expose] public def nvFdFns : List Fn := SharedSpine.nvFdFnsOf cecFrontDoorPairFns
@[expose] public def nvFdTbl : List TFlatFn := SharedSpine.nvFdTblOf cecFrontDoorPairFns

public theorem nvFdTbl_in_linked :
    ∀ e ∈ nvFdTbl, e.toFn ∈ cecFrontDoorLinkedMod.fns :=
  SharedSpine.nvFdTbl_in_linked_of cecFrontDoorLinked_moduleOk rfl

@[expose] public def combNvCase : FdNvCase :=
  { aig0Bs := combGoldBs, aig1Bs := combImplBs, rmapBs := [], hintsBs := [], hPre := by decide }

@[expose] public def neNvCase : FdNvCase :=
  { aig0Bs := combGoldBs, aig1Bs := neImplBs, rmapBs := [], hintsBs := neCexHintsBs,
    hPre := by decide }

@[expose] public def seqNvCase : FdNvCase :=
  { aig0Bs := seqGoldBs, aig1Bs := seqImplBs, rmapBs := seqRmapBs, hintsBs := [],
    hPre := by decide }

public theorem combNvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFdTbl 200000 "cec_check_aiger_pair"
      (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ())
      combNvCase.slab).map Prod.fst = some (fdAccept64, ()) := by
  t_kernel_rfl

public theorem neNvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFdTbl 200000 "cec_check_aiger_pair"
      (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ())
      neNvCase.slab).map Prod.fst = some (fdSat64, ()) := by
  t_kernel_rfl

public theorem seqNvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFdTbl 200000 "cec_check_aiger_pair"
      (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ())
      seqNvCase.slab).map Prod.fst = some (fdAccept64, ()) := by
  t_kernel_rfl

/-- Kernel-verified `L = 0` accept `NV-1` witness (`ret = 20#64` = `fdAccept64`). -/
public theorem cec_fd_comb_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
        cec_check_aiger_pair_body
        (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ())
        combNvCase.mem Q SharedSpine.fdNoXPost →
      ∃ m' : Mem 64, Q (fdAccept64, ()) m' :=
  SharedSpine.fd_nv_pin_of_run cecFrontDoorLinked_moduleOk nvFdTbl_in_linked
    cecFrontDoorLinkedMod_fn_mem combNvCase_run

/-- Kernel-verified `L = 0` CEX `NV-1` witness (`ret = 10#64` = `fdSat64`). -/
public theorem cec_fd_comb_cex_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
        cec_check_aiger_pair_body
        (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ())
        neNvCase.mem Q SharedSpine.fdNoXPost →
      ∃ m' : Mem 64, Q (fdSat64, ()) m' :=
  SharedSpine.fd_nv_pin_of_run cecFrontDoorLinked_moduleOk nvFdTbl_in_linked
    cecFrontDoorLinkedMod_fn_mem neNvCase_run

/-- Kernel-verified `L = 1` sequential accept `NV-1` witness (`ret = 20#64` = `fdAccept64`). -/
public theorem cec_fd_seq_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
        cec_check_aiger_pair_body
        (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ())
        seqNvCase.mem Q SharedSpine.fdNoXPost →
      ∃ m' : Mem 64, Q (fdAccept64, ()) m' :=
  SharedSpine.fd_nv_pin_of_run cecFrontDoorLinked_moduleOk nvFdTbl_in_linked
    cecFrontDoorLinkedMod_fn_mem seqNvCase_run

/-- Shared soundness instantiation helper for concrete `FdNvCase` inputs. -/
public theorem cec_fd_nv_case_sound (c : FdNvCase) :
    Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
      cec_check_aiger_pair_body
      (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.mem
      (SharedSpine.fdCheckPairPost fdNvDescPtr c.hintsPtr c.desc
        c.aig0Bs c.aig1Bs c.rmapBs c.hintsBs (bytesMem c.padPtr c.padBs)
        (SharedSpine.FdAcceptTrace c.aig0Bs c.aig1Bs c.rmapBs)
        (FdMiterRel c.aig0Bs c.aig1Bs c.rmapBs MiterNonEquiv))
      SharedSpine.fdNoXPost :=
  cec_check_aiger_pair_linked_sound fdNvDescPtr c.hintsPtr (BitVec.ofNat 64 c.hintsBs.length)
    c.desc c.aig0Bs c.aig1Bs c.rmapBs c.hintsBs fdNvWorkBs (bytesMem c.padPtr c.padBs) c.mem
    (by decide) (SharedSpine.FdNvCase.a0_len c) (SharedSpine.FdNvCase.a1_len c)
    (SharedSpine.FdNvCase.rm_len c) (SharedSpine.FdNvCase.hints_len c)
    SharedSpine.fdNvWorkBs_len (SharedSpine.FdNvCase.mem_sep c)

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
