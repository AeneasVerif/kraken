/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor19.Link
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas

/-!
# AIGER 1.9 Front-Door Non-Vacuity Witnesses (`FrontDoor19/Proofs/FullNv.lean`)

Establishes static (`NV-0`) and kernel-reduced `Func.wp` (`NV-1`, via `NvKit.InterpPin.runCall`
over `cecFd19LinkedMod` and `FrontDoor.SharedSpine`) non-vacuity witnesses for
`cec_check_aiger19_pair` across `9`-field accept (`20#64`), non-zero `B/J/F` sequential accept
(`20#64`), and latch-reset mismatch reject (`0#64`) (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.FrontDoor
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Link

/-! ## 1. Concrete AIGER 1.9 & `RMAP1` Fixtures -/

/-- `9`-field `L = 0` gold (`aig 3 2 0 1 1 0 0 0 0\n6\n` + `[2, 2]`). -/
@[expose] public def hdr9GoldBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x31
  , 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x0a, 0x36, 0x0a, 0x02, 0x02 ]

/-- `9`-field `L = 0` impl (`aig 4 2 0 1 2 0 0 0 0\n8\n` + `[2, 2, 2, 0]`). -/
@[expose] public def hdr9ImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x34, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x32
  , 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x0a, 0x38, 0x0a, 0x02, 0x02, 0x02, 0x00 ]

/-- `B=1, C=0, J=1, F=1` seq gold with reset `0` (`aig 3 1 1 1 1 1 0 1 1\n6 0\n6\n6\n1\n6\n6\n`). -/
@[expose] public def bjfGoldBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31
  , 0x20, 0x31, 0x20, 0x30, 0x20, 0x31, 0x20, 0x31, 0x0a
  , 0x36, 0x20, 0x30, 0x0a, 0x36, 0x0a, 0x36, 0x0a, 0x31, 0x0a, 0x36, 0x0a, 0x36, 0x0a
  , 0x02, 0x02 ]

/-- `B=1, C=0, J=1, F=1` seq impl with reset `0` (`aig 4 1 1 1 2 1 0 1 1\n8 0\n8\n8\n1\n8\n8\n`). -/
@[expose] public def bjfImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x34, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x32
  , 0x20, 0x31, 0x20, 0x30, 0x20, 0x31, 0x20, 0x31, 0x0a
  , 0x38, 0x20, 0x30, 0x0a, 0x38, 0x0a, 0x38, 0x0a, 0x31, 0x0a, 0x38, 0x0a, 0x38, 0x0a
  , 0x02, 0x02, 0x02, 0x00 ]

/-- `9`-field seq gold with latch reset `0` (`aig 3 1 1 1 1 0 0 0 0\n6 0\n6\n`). -/
@[expose] public def rstGoldBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31
  , 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x0a
  , 0x36, 0x20, 0x30, 0x0a, 0x36, 0x0a, 0x02, 0x02 ]

/-- `9`-field seq impl with mismatching latch reset `1` (`aig 4 1 1 1 2 0 0 0 0\n8 1\n8\n`). -/
@[expose] public def rstImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x34, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x32
  , 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x0a
  , 0x38, 0x20, 0x31, 0x0a, 0x38, 0x0a, 0x02, 0x02, 0x02, 0x00 ]

/-- Explicit `RMAP1` mapping `L1 = 1` latch `0` identically to `gold` latch `0` (`0` PI consts). -/
@[expose] public def seq19RmapBs : List UInt8 :=
  [ 0x52, 0x4D, 0x50, 0x31, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ]

@[expose] public def hdr9Gold19 : Aiger19 :=
  { base := { I := 2, L := 0, O := 1, A := 1, latchNext := #[], latchReset := #[],
              outs := #[6], ands := #[(2, 4)] }
  , bad := #[], cons := #[], justice := #[], fair := #[], nFields := 9 }

@[expose] public def hdr9Impl19 : Aiger19 :=
  { base := { I := 2, L := 0, O := 1, A := 2, latchNext := #[], latchReset := #[],
              outs := #[8], ands := #[(2, 4), (6, 6)] }
  , bad := #[], cons := #[], justice := #[], fair := #[], nFields := 9 }

@[expose] public def bjfGold19 : Aiger19 :=
  { base := { I := 1, L := 1, O := 1, A := 1, latchNext := #[6], latchReset := #[.zero],
              outs := #[6], ands := #[(2, 4)] }
  , bad := #[6], cons := #[], justice := #[#[6]], fair := #[6], nFields := 9 }

@[expose] public def bjfImpl19 : Aiger19 :=
  { base := { I := 1, L := 1, O := 1, A := 2, latchNext := #[8], latchReset := #[.zero],
              outs := #[8], ands := #[(2, 4), (6, 6)] }
  , bad := #[8], cons := #[], justice := #[#[8]], fair := #[8], nFields := 9 }

@[expose] public def rstGold19 : Aiger19 :=
  { base := { I := 1, L := 1, O := 1, A := 1, latchNext := #[6], latchReset := #[.zero],
              outs := #[6], ands := #[(2, 4)] }
  , bad := #[], cons := #[], justice := #[], fair := #[], nFields := 9 }

@[expose] public def rstImpl19 : Aiger19 :=
  { base := { I := 1, L := 1, O := 1, A := 2, latchNext := #[8], latchReset := #[.one],
              outs := #[8], ands := #[(2, 4), (6, 6)] }
  , bad := #[], cons := #[], justice := #[], fair := #[], nFields := 9 }

@[expose] public def seq19Rmap : RMap := { entries := #[.goldBit 0 false], piConsts := [] }
@[expose] public def emptyRmap19 : RMap := { entries := #[], piConsts := [] }

public theorem hdr9Gold_parse : parseAiger19 hdr9GoldBs = some hdr9Gold19 := by t_kernel_rfl
public theorem hdr9Impl_parse : parseAiger19 hdr9ImplBs = some hdr9Impl19 := by t_kernel_rfl
public theorem bjfGold_parse : parseAiger19 bjfGoldBs = some bjfGold19 := by t_kernel_rfl
public theorem bjfImpl_parse : parseAiger19 bjfImplBs = some bjfImpl19 := by t_kernel_rfl
public theorem rstGold_parse : parseAiger19 rstGoldBs = some rstGold19 := by t_kernel_rfl
public theorem rstImpl_parse : parseAiger19 rstImplBs = some rstImpl19 := by t_kernel_rfl
public theorem seq19Rmap_parse : parseRMap seq19RmapBs 1 1 1 = some seq19Rmap := by t_kernel_rfl
public theorem emptyRmap19_parse : parseRMap [] 2 0 0 = some emptyRmap19 := by t_kernel_rfl

private theorem hdr9Prob_eq :
    buildStepMiterProb hdr9Gold19.base hdr9Impl19.base emptyRmap19 =
      some { orig := { A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] }, outs := [(6, 10)] } := by
  t_kernel_rfl

private theorem bjfProb_eq :
    buildStepMiterProb bjfGold19.base bjfImpl19.base seq19Rmap =
      some { orig := { A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] }
           , outs := [(6, 10), (6, 10)] } := by
  t_kernel_rfl

/-- Static `NV-0` equivalence certificate for 9-field `(hdr9GoldBs, hdr9ImplBs)`. -/
public theorem fd19_nv_hdr9_equiv :
    ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
      parseAiger19 hdr9GoldBs = some h0 ∧
      parseAiger19 hdr9ImplBs = some h1 ∧
      h0.nFields = 9 ∧ h1.nFields = 9 ∧
      h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
      parseRMap [] h0.base.I h0.base.L h1.base.L = some rm ∧
      ResetCompat h0.base h1.base rm ∧
      buildStepMiterProb h0.base h1.base rm = some p ∧
      MiterEquiv p.toMiter := by
  have hRst : ResetCompat hdr9Gold19.base hdr9Impl19.base emptyRmap19 :=
    (checkResetCompat_eq_true_iff hdr9Gold19.base hdr9Impl19.base emptyRmap19).mp rfl
  refine ⟨hdr9Gold19, hdr9Impl19, emptyRmap19, _,
    hdr9Gold_parse, hdr9Impl_parse, rfl, rfl, rfl, rfl, emptyRmap19_parse, hRst, hdr9Prob_eq,
    fun ρ q hq => ?_⟩
  simp only [CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq; exact SharedSpine.eval_2pi_3g_6_10 ρ

/-- Static `NV-0` step-miter equivalence certificate for `B/J/F ≠ 0` (`bjfGoldBs, bjfImplBs`). -/
public theorem fd19_nv_bjf_seq_equiv :
    ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
      parseAiger19 bjfGoldBs = some h0 ∧
      parseAiger19 bjfImplBs = some h1 ∧
      h0.bad.size = 1 ∧ h0.justice.size = 1 ∧ h0.fair.size = 1 ∧
      h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
      parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
      ResetCompat h0.base h1.base rm ∧
      buildStepMiterProb h0.base h1.base rm = some p ∧
      MiterEquiv p.toMiter := by
  have hRst : ResetCompat bjfGold19.base bjfImpl19.base seq19Rmap :=
    (checkResetCompat_eq_true_iff bjfGold19.base bjfImpl19.base seq19Rmap).mp rfl
  refine ⟨bjfGold19, bjfImpl19, seq19Rmap, _,
    bjfGold_parse, bjfImpl_parse, rfl, rfl, rfl, rfl, rfl, seq19Rmap_parse, hRst, bjfProb_eq,
    fun ρ q hq => ?_⟩
  simp only [CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact SharedSpine.eval_2pi_3g_6_10 ρ

/-- Static `NV-0` reset-mismatch certificate for `(rstGoldBs, rstImplBs, seq19RmapBs)`. -/
public theorem fd19_nv_rst_mismatch :
    ∃ (h0 h1 : Aiger19) (rm : RMap),
      parseAiger19 rstGoldBs = some h0 ∧
      parseAiger19 rstImplBs = some h1 ∧
      parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
      ¬ ResetCompat h0.base h1.base rm := by
  refine ⟨rstGold19, rstImpl19, seq19Rmap, rstGold_parse, rstImpl_parse, seq19Rmap_parse, ?_⟩
  intro hRst
  have hChk := (checkResetCompat_eq_true_iff rstGold19.base rstImpl19.base seq19Rmap).mpr hRst
  exact Bool.false_ne_true (Eq.trans (rfl : false = _) hChk)

/-! ## 2. Shared `3072`-Byte Depth-12 `SlabMem` Runner & Kernel-Reduced `NV-1` Witnesses -/

public abbrev fd19NvDescPtr : BitVec 64 := SharedSpine.fdNvDescPtr
public abbrev fd19NvAig0Ptr : BitVec 64 := SharedSpine.fdNvAig0Ptr
public abbrev fd19NvWorkPtr : BitVec 64 := SharedSpine.fdNvWorkPtr
public abbrev fd19NvWorkCap : BitVec 64 := SharedSpine.fdNvWorkCap
public abbrev fd19NvWorkBs : List UInt8 := SharedSpine.fdNvWorkBs
public abbrev Fd19NvCase : Type := SharedSpine.FdNvCase

namespace Fd19NvCase
public abbrev aig1Ptr (c : Fd19NvCase) : BitVec 64 := SharedSpine.FdNvCase.aig1Ptr c
public abbrev rmapPtr (c : Fd19NvCase) : BitVec 64 := SharedSpine.FdNvCase.rmapPtr c
public abbrev hintsPtr (c : Fd19NvCase) : BitVec 64 := SharedSpine.FdNvCase.hintsPtr c
public abbrev desc (c : Fd19NvCase) : CecPairDescState := SharedSpine.FdNvCase.desc c
public abbrev descBs (c : Fd19NvCase) : List UInt8 := SharedSpine.FdNvCase.descBs c
public abbrev preBs (c : Fd19NvCase) : List UInt8 := SharedSpine.FdNvCase.preBs c
public abbrev padPtr (c : Fd19NvCase) : BitVec 64 := SharedSpine.FdNvCase.padPtr c
public abbrev padBs (c : Fd19NvCase) : List UInt8 := SharedSpine.FdNvCase.padBs c
public abbrev slabBytes (c : Fd19NvCase) : List UInt8 := SharedSpine.FdNvCase.slabBytes c
public abbrev mem (c : Fd19NvCase) : Mem 64 := SharedSpine.FdNvCase.mem c
public abbrev slab (c : Fd19NvCase) : SlabMem := SharedSpine.FdNvCase.slab c
public theorem slabBytes_len (c : Fd19NvCase) : c.slabBytes.length = 3072 :=
  SharedSpine.FdNvCase.slabBytes_len c
public theorem slab_rel (c : Fd19NvCase) : c.slab.Rel c.mem := SharedSpine.FdNvCase.slab_rel c
end Fd19NvCase

@[expose] public def nvFd19Fns : List Fn := SharedSpine.nvFdFnsOf cecFd19PairFns
@[expose] public def nvFd19Tbl : List TFlatFn := SharedSpine.nvFdTblOf cecFd19PairFns

public theorem nvFd19Tbl_in_linked :
    ∀ e ∈ nvFd19Tbl, e.toFn ∈ cecFd19LinkedMod.fns :=
  SharedSpine.nvFdTbl_in_linked_of cecFd19Linked_moduleOk rfl

@[expose] public def hdr9NvCase : Fd19NvCase :=
  { aig0Bs := hdr9GoldBs, aig1Bs := hdr9ImplBs, rmapBs := [], hintsBs := [], hPre := by decide }

@[expose] public def bjfNvCase : Fd19NvCase :=
  { aig0Bs := bjfGoldBs, aig1Bs := bjfImplBs, rmapBs := seq19RmapBs, hintsBs := [],
    hPre := by decide }

@[expose] public def rstNvCase : Fd19NvCase :=
  { aig0Bs := rstGoldBs, aig1Bs := rstImplBs, rmapBs := seq19RmapBs, hintsBs := [],
    hPre := by decide }

public theorem hdr9NvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFd19Tbl 200000 "cec_check_aiger19_pair"
      (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ())
      hdr9NvCase.slab).map Prod.fst = some (fdAccept64, ()) := by
  t_kernel_rfl

public theorem bjfNvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFd19Tbl 200000 "cec_check_aiger19_pair"
      (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ())
      bjfNvCase.slab).map Prod.fst = some (fdAccept64, ()) := by
  t_kernel_rfl

public theorem rstNvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFd19Tbl 200000 "cec_check_aiger19_pair"
      (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ())
      rstNvCase.slab).map Prod.fst = some (fdReject64, ()) := by
  t_kernel_rfl

/-- Kernel-verified `9`-field accept `NV-1` witness (`ret = 20#64` = `fdAccept64`). -/
public theorem cec_fd19_hdr9_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
        cec_check_aiger19_pair_body
        (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ())
        hdr9NvCase.mem Q SharedSpine.fdNoXPost →
      ∃ m' : Mem 64, Q (fdAccept64, ()) m' :=
  SharedSpine.fd_nv_pin_of_run cecFd19Linked_moduleOk nvFd19Tbl_in_linked
    cecFd19LinkedMod_fn_mem hdr9NvCase_run

/-- Kernel-verified `B/J/F ≠ 0` skipped sequential accept `NV-1` witness (`ret = 20#64`). -/
public theorem cec_fd19_bjf_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
        cec_check_aiger19_pair_body
        (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ())
        bjfNvCase.mem Q SharedSpine.fdNoXPost →
      ∃ m' : Mem 64, Q (fdAccept64, ()) m' :=
  SharedSpine.fd_nv_pin_of_run cecFd19Linked_moduleOk nvFd19Tbl_in_linked
    cecFd19LinkedMod_fn_mem bjfNvCase_run

/-- Kernel-verified reset mismatch (`0` vs `1`) reject `NV-1` witness (`ret = 0#64`). -/
public theorem cec_fd19_rst_mismatch_reject_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
        cec_check_aiger19_pair_body
        (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ())
        rstNvCase.mem Q SharedSpine.fdNoXPost →
      ∃ m' : Mem 64, Q (fdReject64, ()) m' :=
  SharedSpine.fd_nv_pin_of_run cecFd19Linked_moduleOk nvFd19Tbl_in_linked
    cecFd19LinkedMod_fn_mem rstNvCase_run

/-- Shared soundness instantiation helper for concrete `Fd19NvCase` inputs. -/
public theorem cec_fd19_nv_case_sound (c : Fd19NvCase) :
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
      cec_check_aiger19_pair_body
      (fd19NvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.mem
      (SharedSpine.fdCheckPairPost fd19NvDescPtr c.hintsPtr c.desc
        c.aig0Bs c.aig1Bs c.rmapBs c.hintsBs (bytesMem c.padPtr c.padBs)
        (SharedSpine.Fd19AcceptTrace c.aig0Bs c.aig1Bs c.rmapBs)
        (Fd19MiterRel c.aig0Bs c.aig1Bs c.rmapBs MiterNonEquiv))
      SharedSpine.fdNoXPost :=
  cec_check_aiger19_pair_linked_sound fd19NvDescPtr c.hintsPtr (BitVec.ofNat 64 c.hintsBs.length)
    c.desc c.aig0Bs c.aig1Bs c.rmapBs c.hintsBs fd19NvWorkBs (bytesMem c.padPtr c.padBs) c.mem
    (by decide) (SharedSpine.FdNvCase.a0_len c) (SharedSpine.FdNvCase.a1_len c)
    (SharedSpine.FdNvCase.rm_len c) (SharedSpine.FdNvCase.hints_len c)
    SharedSpine.fdNvWorkBs_len (SharedSpine.FdNvCase.mem_sep c)

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv
