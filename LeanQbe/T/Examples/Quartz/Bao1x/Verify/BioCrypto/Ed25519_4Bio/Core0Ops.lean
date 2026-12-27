/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedFifoAddSub
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedMulWrap
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedSgDe
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.RodataCert
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Core 0 Subroutines, `c0_addsub_ct` Timing-CT & `c0_madd`/`pt_dbl` (`Ed25519_4Bio.Core0Ops`)

Zero-Kraken-TCB `CoreIoExec 0` specifications for every Core 0 helper subroutine and compound
elliptic-curve operation in `ed25519_4core_c0.S`:
1. `CommEvent` / `ioTraceCommEvents`: payload-erased FIFO/event/halt communication trace, plus
   data-memory address trace and exact PicoRV32 RTL-cycle model for `c0_addsub_ct`.
2. Leaf subroutines: `c0_zero8`, `c0_pop_x16`, `c0_push_x18_n`, `c0_push_x18`, `c0_mul_0_32`,
   `c0_tbl_a2`, `c0_wait_ev`, `c0_wait_ev2`, and `c0_addsub_ct`.
3. Compound operations: `c0_madd` (`0x656 -> fe_mul_a_fifo -> ret`) and inline `pt_dbl`
   (`0x6c6..0x70e`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_append imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside getSReg setSReg)

@[expose] public section

/-! ## 1. Communication Events, Data-Memory Address Trace & PicoRV32 Cycle Balance -/

/-- Payload-erased externally observable communication event on the BIO interconnect
(FIFO channel IDs, event bitmasks, clock read, halt trap; strips secret data payloads). -/
inductive C0CommEvent where
  | readClk
  | fifoPush (fid : FifoId)
  | fifoPop (fid : FifoId)
  | evSet (mask : BitVec 24)
  | evClr (mask : BitVec 24)
  | evWait (mask : BitVec 32)
  | halt
  deriving DecidableEq, Repr

/-- Project a single `BioIoOp` to an optional `C0CommEvent` (dropping `.pure` local steps). -/
def c0BioIoOpCommEvent : BioIoOp → Option C0CommEvent
  | .pure => none
  | .readClk => some .readClk
  | .fifoPush fid _ => some (.fifoPush fid)
  | .fifoPushAny fid => some (.fifoPush fid)
  | .fifoPop fid _ => some (.fifoPop fid)
  | .evSet mask => some (.evSet mask)
  | .evClr mask => some (.evClr mask)
  | .evWait mask => some (.evWait mask)
  | .halt => some .halt

/-- Extract the secret-independent communication-event sequence of a `CoreIoExec` trace. -/
def c0CommTrace (tr : List (BitVec 32 × BioIoOp)) : List C0CommEvent :=
  tr.filterMap fun p => c0BioIoOpCommEvent p.2

theorem c0CommTrace_append (tr1 tr2 : List (BitVec 32 × BioIoOp)) :
    c0CommTrace (tr1 ++ tr2) = c0CommTrace tr1 ++ c0CommTrace tr2 := by
  simp [c0CommTrace]

theorem c0CommTrace_purePcs (pcs : List (BitVec 32)) :
    c0CommTrace (purePcs pcs) = [] := by
  induction pcs with
  | nil => rfl
  | cons _ _ ih => simp [c0CommTrace, purePcs, c0BioIoOpCommEvent]

private theorem c0CommTrace_map_pure {α : Type} (f : α → BitVec 32) (xs : List α) :
    c0CommTrace (xs.map fun x => (f x, BioIoOp.pure)) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [c0CommTrace, c0BioIoOpCommEvent]

/-- Exact data memory access record (load/store + byte address) for address-CT proofs. -/
inductive C0DataMemAccess where
  | load (addr : BitVec 32)
  | store (addr : BitVec 32)
  deriving DecidableEq, Repr

/-- Exact sequence of data memory accesses performed by `fe_sub_ba_fifo` and `fe_add_fifo`
(identical on both branches of `c0_addsub_ct`!). -/
def c0AddSubDataAddrs (outPtr inPtr : BitVec 32) : List C0DataMemAccess :=
  [ .load (inPtr + 28#32),
    .load inPtr,          .store outPtr,
    .load (inPtr + 4#32), .store (outPtr + 4#32),
    .load (inPtr + 8#32), .store (outPtr + 8#32),
    .load (inPtr + 12#32), .store (outPtr + 12#32),
    .load (inPtr + 16#32), .store (outPtr + 16#32),
    .load (inPtr + 20#32), .store (outPtr + 20#32),
    .load (inPtr + 24#32), .store (outPtr + 24#32),
    .store (outPtr + 28#32) ]

/-- Command word encoding sent from Core 2 to Core 0 over FIFO0 (`x16`):
bits `[10:5]` = `32 * h + idx`, bits `[4:0]` = 0 (32-byte table offset), bit `31` = `neg`. -/
def c0CmdWord (h : Fin 2) (idx : Fin 32) (neg : Bool) : BitVec 32 :=
  BitVec.ofNat 32 (32 * (32 * h.val + idx.val)) ||| (if neg then 0x80000000#32 else 0#32)

theorem c0CmdWord_and_7ff (h : Fin 2) (idx : Fin 32) (neg : Bool) :
    c0CmdWord h idx neg &&& 0x7ff#32 = BitVec.ofNat 32 (32 * (32 * h.val + idx.val)) := by
  revert h idx neg
  decide +kernel

theorem c0CmdWord_slt_zero (h : Fin 2) (idx : Fin 32) (neg : Bool) :
    (c0CmdWord h idx neg).slt 0#32 = neg := by
  revert h idx neg
  decide +kernel

theorem c0CmdWord_and_400_eq_zero (h : Fin 2) (idx : Fin 32) (neg : Bool) :
    ((c0CmdWord h idx neg &&& 0x400#32) == 0#32) = (h.val == 0) := by
  revert h idx neg
  decide +kernel

/-- Core 0 `.rodata` table entry address from `c0_tbl_a2` (`1892 + 32*(32*h + idx)`). -/
def c0TblAddr (h : Fin 2) (idx : Fin 32) : BitVec 32 :=
  BitVec.ofNat 32 (1892 + 32 * (32 * h.val + idx.val))

theorem readWords_c0Tbl {im : Imem} (hload : coreImemLoaded 0 im) (h : Fin 2) (idx : Fin 32) :
    readWords im (c0TblAddr h idx) 8 = coreTblWords 0 h idx := by
  have hlen : coreRodataLen 0 = 512 := rfl
  have hbase : coreRodataBase 0 = 1892 := rfl
  have h1 := readWords_rodata 0 hload (8 * (32 * h.val + idx.val)) 8 (by omega)
  have haddr : BitVec.ofNat 32 (coreRodataBase 0 + 4 * (8 * (32 * h.val + idx.val))) =
      c0TblAddr h idx := by
    rw [hbase]
    dsimp [c0TblAddr]
    congr 1
    omega
  rw [haddr] at h1
  exact h1

/-! ## 2. Core 0 Leaf Subroutine Traces -/

/-- Exact IO trace of `c0_zero8` (`0x6 -> ret`). -/
def c0Zero8Tr : List (BitVec 32 × BioIoOp) :=
  purePcs ((0x6 :: (List.replicate 8 [0x8, 0xc, 0xe, 0x10]).flatten ++ [0x12]).map
    (BitVec.ofNat 32))

/-- Exact IO trace of `c0_pop_x16` (`0x610 -> ret`), popping `ws` (8 words) from FIFO0. -/
def c0PopX16Tr (ws : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x610#32, .pure), (0x612#32, .pure)] ++
  (ws.map fun w => [(0x614#32, .fifoPop 0 w), (0x616#32, .pure), (0x618#32, .pure),
    (0x61a#32, .pure), (0x61c#32, .pure)]).flatten ++
  [(0x61e#32, .pure)]

/-- Exact IO trace of `c0_push_x18_n` (`0x622 -> ret`), pushing `ws` (`n` words) to FIFO2. -/
def c0PushX18NTr (ws : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  (ws.map fun w => [(0x622#32, .pure), (0x624#32, .fifoPush 2 w), (0x626#32, .pure),
    (0x628#32, .pure), (0x62a#32, .pure)]).flatten ++
  [(0x62c#32, .pure)]

/-- Exact IO trace of `c0_push_x18` (`0x620 -> ret`), pushing `ws` (8 words) to FIFO2. -/
def c0PushX18Tr (ws : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  (0x620#32, .pure) :: c0PushX18NTr ws

/-- Exact IO trace of `c0_mul_0_32` (`0x62e -> fe_mul -> ret`). -/
def c0Mul032Tr : List (BitVec 32 × BioIoOp) :=
  purePcs ([0x62e, 0x630, 0x632, 0x634].map (BitVec.ofNat 32)) ++ feMulTr 0

/-- Exact IO trace of `c0_tbl_a2` (`0x638 -> ret`). -/
def c0TblA2Tr : List (BitVec 32 × BioIoOp) :=
  purePcs ([0x638, 0x63c, 0x640].map (BitVec.ofNat 32))

/-- Exact IO trace of `c0_wait_ev` (`0x644 -> ret`) for event mask `mask`. -/
def c0WaitEvTr (mask : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(0x644#32, .pure), (0x646#32, .evWait mask),
   (0x648#32, .evClr (mask.extractLsb' 0 24)), (0x64a#32, .pure)]

/-- Exact IO trace of `c0_wait_ev2` (`0x642 -> ret`) for event bit 2 (`mask = 4`). -/
def c0WaitEv2Tr : List (BitVec 32 × BioIoOp) :=
  (0x642#32, .pure) :: c0WaitEvTr 4#32

/-- Exact IO trace of `c0_addsub_ct` (`0x64c -> fe_sub_ba_fifo / fe_add_fifo -> ret`). -/
def c0AddSubCtTr (neg : Bool) (loc rem : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  if neg then
    [(0x64c#32, .pure), (0x654#32, .pure)] ++ feAddFifoTr 1 0 loc rem
  else
    [(0x64c#32, .pure), (0x650#32, .pure), (0x652#32, .pure)] ++ feSubBaFifoTr 1 0 loc rem

/-- Exact communication event trace of `c0_addsub_ct`: 8 × `[push FIFO1, pop FIFO0]`,
**100% independent of `neg`, `loc`, and `rem`**! -/
theorem c0AddSubCtTr_commEvents (neg : Bool) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    c0CommTrace (c0AddSubCtTr neg loc rem) =
      (List.replicate 8 [C0CommEvent.fifoPush 1, C0CommEvent.fifoPop 0]).flatten := by
  rcases loc with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | 
      ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hl
  rcases rem with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | 
      ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hr
  cases neg <;> rfl

theorem c0PopX16Tr_commEvents (ws : List (BitVec 32)) (h : ws.length = 8) :
    c0CommTrace (c0PopX16Tr ws) = List.replicate 8 (.fifoPop 0) := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | 
      ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases h
  rfl

theorem c0PushX18NTr_commEvents (ws : List (BitVec 32)) :
    c0CommTrace (c0PushX18NTr ws) = List.replicate ws.length (.fifoPush 2) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [c0PushX18NTr, c0CommTrace, c0BioIoOpCommEvent, List.map_cons, List.flatten_cons,
      List.cons_append, List.nil_append, List.filterMap_cons, List.length_cons,
      List.replicate_succ] at ih ⊢
    exact congrArg (.fifoPush 2 :: ·) ih

theorem c0PushX18Tr_commEvents (ws : List (BitVec 32)) (h : ws.length = 8) :
    c0CommTrace (c0PushX18Tr ws) = List.replicate 8 (.fifoPush 2) := by
  simpa [c0PushX18Tr, c0CommTrace, c0BioIoOpCommEvent, h] using c0PushX18NTr_commEvents ws

theorem c0PopX16Tr_pcs (ws : List (BitVec 32)) (h : ws.length = 8) :
    (c0PopX16Tr ws).map Prod.fst = (c0PopX16Tr (List.replicate 8 0#32)).map Prod.fst := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | 
      ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases h
  rfl

theorem c0PushX18NTr_pcs (ws : List (BitVec 32)) :
    (c0PushX18NTr ws).map Prod.fst =
      (c0PushX18NTr (List.replicate ws.length 0#32)).map Prod.fst := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [c0PushX18NTr, List.map_cons, List.flatten_cons, List.cons_append,
      List.nil_append, List.map_append, List.length_cons, List.replicate_succ] at ih ⊢
    simp only [ih]

/-- Exact IO trace of `c0_madd` (`0x656 -> fe_mul_a_fifo -> ret`). -/
def c0MaddTr (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (X Y M0 M1 E F : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x656#32, .pure), (0x658#32, .pure), (0x65c#32, .pure)] ++
  c0WaitEvTr 64#32 ++
  [(0x65e#32, .fifoPop 0 (c0CmdWord h idx neg)), (0x660#32, .pure),
   (0x662#32, .pure), (0x664#32, .pure), (0x666#32, .pure)] ++
  c0AddSubCtTr neg X Y ++
  [(0x668#32, .pure), (0x66a#32, .pure)] ++ c0TblA2Tr ++
  [(0x66c#32, .pure), (0x66e#32, .pure)] ++ feMulTr 0 ++
  [(0x670#32, .pure), (0x672#32, .pure), (0x674#32, .pure)] ++
  c0AddSubCtTr neg M0 M1 ++
  [(0x676#32, .pure), (0x678#32, .pure), (0x67c#32, .pure)] ++
  (if h.val = 1 then
    (0x67e#32, .pure) ::
    (E.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
      (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
    [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]
   else []) ++
  [(0x68e#32, .pure)] ++ c0WaitEv2Tr ++
  [(0x690#32, .pure), (0x692#32, .pure), (0x694#32, .pure), (0x696#32, .pure)] ++
  feMulAFifoTr 0 F

/-- Exact IO trace of inline `pt_dbl` (`0x6c6..0x70e`, including `c0_mul_0_32`). -/
def c0PtDblTr (X A B Gneg F' Eneg : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match X, Gneg with
  | [x0, x1, x2, x3, x4, x5, x6, x7], [g0, g1, g2, g3, g4, g5, g6, g7] =>
    [(0x6c6#32, .pure), (0x6c8#32, .fifoPush 2 x7), (0x6ca#32, .pure), (0x6cc#32, .pure),
     (0x6ce#32, .pure)] ++
    c0PushX18NTr [x0, x1, x2, x3, x4, x5, x6] ++
    [(0x6d0#32, .pure), (0x6d2#32, .evSet 1#24), (0x6d4#32, .pure), (0x6d6#32, .pure),
     (0x6d8#32, .pure)] ++
    feSqrTr 0 ++
    [(0x6da#32, .pure), (0x6dc#32, .pure), (0x6de#32, .pure)] ++
    feSubBaFifoTr 1 0 A B ++
    [(0x6e0#32, .pure), (0x6e2#32, .fifoPush 2 g7), (0x6e4#32, .pure)] ++
    ([g0, g1, g2, g3, g4, g5, g6].map fun w =>
      [(0x6e6#32, .pure), (0x6e8#32, .fifoPush 1 w), (0x6ea#32, .fifoPush 2 w),
       (0x6ec#32, .pure), (0x6ee#32, .pure), (0x6f0#32, .pure)]).flatten ++
    [(0x6f2#32, .pure), (0x6f4#32, .fifoPush 1 g7), (0x6f6#32, .pure), (0x6f8#32, .pure)] ++
    c0PopX16Tr F' ++
    [(0x6fa#32, .pure)] ++ c0WaitEv2Tr ++
    [(0x6fc#32, .pure), (0x6fe#32, .pure)] ++
    (Eneg.map fun w =>
      [(0x700#32, .fifoPop 1 w), (0x702#32, .pure), (0x704#32, .pure),
       (0x706#32, .pure), (0x708#32, .pure)]).flatten ++
    [(0x70a#32, .pure), (0x70c#32, .evSet 16#24), (0x70e#32, .pure)] ++
    c0Mul032Tr
  | _, _ => []

/-- `c0_madd` communication trace depends ONLY on the public half bit `h : Fin 2`
(100% independent of secret `idx`, `neg`, and all field elements `X, Y, M0, M1, E, F`)! -/
theorem c0MaddTr_commEvents (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (X Y M0 M1 E F : List (BitVec 32))
    (hX : X.length = 8) (hY : Y.length = 8) (hM0 : M0.length = 8)
    (hM1 : M1.length = 8) (hE : E.length = 8) (hF : F.length = 8) :
    c0CommTrace (c0MaddTr h idx neg X Y M0 M1 E F) =
      c0CommTrace (c0MaddTr h ⟨0, by decide⟩ false
        (List.replicate 8 0#32) (List.replicate 8 0#32) (List.replicate 8 0#32)
        (List.replicate 8 0#32) (List.replicate 8 0#32) (List.replicate 8 0#32)) := by
  have hfeMul : c0CommTrace (feMulTr 0) = [] := by
    have hne2 : ((0 : CoreId) = 2) = False := by decide
    dsimp only [feMulTr, p1Loop7Tr, p2Loop8Tr, red512Tr, p1Step3Tr, p2Step3Tr,
      p1Step4Tr, p2Step4Tr, p1J0Offsets]
    simp only [hne2, ↓reduceIte, c0CommTrace_append, c0CommTrace_purePcs,
      c0CommTrace_map_pure, List.append_nil, List.nil_append]
    rfl
  have hmulF : ∀ ws : List (BitVec 32), ws.length = 8 →
      c0CommTrace (feMulAFifoTr 0 ws) =
        [C0CommEvent.fifoPop 2, .fifoPop 2, .fifoPop 2, .fifoPop 2,
         .fifoPop 2, .fifoPop 2, .fifoPop 2, .fifoPop 2, .evSet 16#24] := by
    intro ws hws
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | 
      ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try cases hws
    have hne1 : ((0 : CoreId) = 1) = False := by decide
    have hne2 : ((0 : CoreId) = 2) = False := by decide
    dsimp only [feMulAFifoTr, p1Loop7Tr, p2Loop8Tr, red512Tr, p1Step3Tr, p2Step3Tr,
      p1Step4Tr, p2Step4Tr, p1J0Offsets, mulAFifoId, mulAFifoEv]
    simp only [hne1, hne2, ↓reduceIte, c0CommTrace_append, c0CommTrace_purePcs,
      c0CommTrace_map_pure, List.append_nil, List.nil_append]
    rfl
  have hpushE : ∀ ws : List (BitVec 32), ws.length = 8 →
      c0CommTrace ((0x67e#32, .pure) ::
        (ws.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w),
          (0x684#32, .pure), (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
        [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]) =
      List.replicate 8 (.fifoPush 0) ++ [.evSet 1#24] := by
    intro ws hws
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | 
      ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try cases hws
    rfl
  have hrep8 : (List.replicate 8 (0#32 : BitVec 32)).length = 8 := rfl
  simp only [c0MaddTr, c0CommTrace_append, c0AddSubCtTr_commEvents neg X Y hX hY,
    c0AddSubCtTr_commEvents neg M0 M1 hM0 hM1,
    c0AddSubCtTr_commEvents false (List.replicate 8 0#32) (List.replicate 8 0#32) hrep8 hrep8,
    hfeMul, hmulF F hF, hmulF (List.replicate 8 0#32) hrep8]
  split
  · rw [hpushE E hE, hpushE (List.replicate 8 0#32) hrep8]
    rfl
  · rfl

/-- `c0PtDblTr` has 100% secret-independent PCs AND communication events! -/
theorem c0PtDblTr_pcs (X A B Gneg F' Eneg : List (BitVec 32))
    (hX : X.length = 8) (hA : A.length = 8) (hB : B.length = 8)
    (hG : Gneg.length = 8) (hF : F'.length = 8) (hE : Eneg.length = 8) :
    (c0PtDblTr X A B Gneg F' Eneg).map Prod.fst =
      (c0PtDblTr (List.replicate 8 0#32) (List.replicate 8 0#32) (List.replicate 8 0#32)
        (List.replicate 8 0#32) (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst := by
  rcases X with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | 
      ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hX
  rcases Gneg with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | 
      ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, _ | ⟨g7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hG
  rcases Eneg with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | 
      ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hE
  simp only [c0PtDblTr, List.map_append, feSubBaFifoTr_pcs 1 0 A B hA hB, c0PopX16Tr_pcs F' hF,
    List.replicate]
  rfl

theorem c0PtDblTr_commEvents (X A B Gneg F' Eneg : List (BitVec 32))
    (hX : X.length = 8) (hA : A.length = 8) (hB : B.length = 8)
    (hG : Gneg.length = 8) (hF : F'.length = 8) (hE : Eneg.length = 8) :
    c0CommTrace (c0PtDblTr X A B Gneg F' Eneg) =
      c0CommTrace (c0PtDblTr (List.replicate 8 0#32) (List.replicate 8 0#32)
        (List.replicate 8 0#32) (List.replicate 8 0#32) (List.replicate 8 0#32)
        (List.replicate 8 0#32)) := by
  rcases X with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | 
      ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hX
  rcases Gneg with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | 
      ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, _ | ⟨g7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hG
  rcases Eneg with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | 
      ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hE
  have hsub : c0CommTrace (feSubBaFifoTr 1 0 A B) =
      c0CommTrace (feSubBaFifoTr 1 0 (List.replicate 8 0#32) (List.replicate 8 0#32)) := by
    have h1 := c0AddSubCtTr_commEvents false A B hA hB
    have h2 := c0AddSubCtTr_commEvents false (List.replicate 8 0#32) (List.replicate 8 0#32) rfl rfl
    simp only [c0AddSubCtTr, Bool.false_eq_true, ↓reduceIte, c0CommTrace,
      c0BioIoOpCommEvent] at h1 h2
    exact h1.trans h2.symm
  simp only [c0PtDblTr, c0CommTrace_append, hsub, c0PopX16Tr_commEvents F' hF, List.replicate]
  rfl

end

/-! ## 3. Private Decode Certificates for Core 0 Subroutines -/

private noncomputable def c0Zero8BodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x8, .sw .x0 .x10 0, 4), (0xc, .imm .addi .x10 .x10 4, 2),
   (0xe, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0PopX16InitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x610, .bin .add .x12 .x0 .x10, 2), (0x612, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c0PopX16BodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x614, .fifoPop .x14 0, 2), (0x616, .sw .x14 .x12 0, 2),
   (0x618, .imm .addi .x12 .x12 4, 2), (0x61a, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0PushX18BodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x622, .lw .x14 .x10 0, 2), (0x624, .fifoPush 2 .x14, 2),
   (0x626, .imm .addi .x10 .x10 4, 2), (0x628, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0Mul032Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x62e, .bin .add .x10 .x0 .x2, 2), (0x630, .bin .add .x11 .x0 .x2, 2),
   (0x632, .imm .addi .x12 .x2 32, 2)]

private noncomputable def c0TblA2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x638, .imm .andi .x13 .x14 2047, 4), (0x63c, .imm .addi .x12 .x13 1892, 4)]

private theorem c0Leaf_dec :
    decodeSLBlock4 0 0x6 1 = some [(0x6, .imm .addi .x11 .x0 8, 2)] ∧
    decodeSLBlock4 0 0x8 3 = some c0Zero8BodyOps ∧
    checkBranch4At 0 0x10 1 .x11 .x0 (-8) 2 = true ∧
    checkJalr4At 0 0x12 .x1 = true ∧
    decodeSLBlock4 0 0x610 2 = some c0PopX16InitOps ∧
    decodeSLBlock4 0 0x614 4 = some c0PopX16BodyOps ∧
    checkBranch4At 0 0x61c 1 .x11 .x0 (-8) 2 = true ∧
    checkJalr4At 0 0x61e .x1 = true ∧
    decodeSLBlock4 0 0x620 1 = some [(0x620, .imm .addi .x11 .x0 8, 2)] ∧
    decodeSLBlock4 0 0x622 4 = some c0PushX18BodyOps ∧
    checkBranch4At 0 0x62a 1 .x11 .x0 (-8) 2 = true ∧
    checkJalr4At 0 0x62c .x1 = true ∧
    decodeSLBlock4 0 0x62e 3 = some c0Mul032Ops ∧
    checkJal4At 0 0x634 .x0 (-1336) 2 = true ∧
    decodeSLBlock4 0 0x638 2 = some c0TblA2Ops ∧
    checkJalr4At 0 0x640 .x1 = true ∧
    decodeSLBlock4 0 0x642 1 = some [(0x642, .imm .addi .x10 .x0 4, 2)] ∧
    decodeSLBlock4 0 0x644 1 = some [(0x644, .bin .add .x27 .x0 .x10, 2)] ∧
    checkEvWait4At 0 0x646 .x11 2 = true ∧
    decodeSLBlock4 0 0x648 1 = some [(0x648, .evClr .x10, 2)] ∧
    checkJalr4At 0 0x64a .x1 = true ∧
    checkBranch4At 0 0x64c 2 .x14 .x0 8 4 = true ∧
    decodeSLBlock4 0 0x650 1 = some [(0x650, .nop, 2)] ∧
    checkJal4At 0 0x652 .x0 (-1598) 2 = true ∧
    checkJal4At 0 0x654 .x0 (-1484) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def c0MaddProOps : List (Nat × MiniOp4 × Nat) :=
  [(0x656, .sw .x1 .x2 72, 2), (0x658, .imm .addi .x10 .x0 64, 4)]

private noncomputable def c0MaddPopCmdOps : List (Nat × MiniOp4 × Nat) :=
  [(0x65e, .fifoPop .x14 0, 2), (0x660, .sw .x14 .x2 68, 2),
   (0x662, .imm .addi .x10 .x2 32, 2), (0x664, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def c0MaddAfterMulOps : List (Nat × MiniOp4 × Nat) :=
  [(0x670, .lw .x14 .x2 68, 2), (0x672, .bin .add .x11 .x0 .x10, 2)]

private noncomputable def c0MaddCheckHiOps : List (Nat × MiniOp4 × Nat) :=
  [(0x676, .lw .x14 .x2 68, 2), (0x678, .imm .andi .x14 .x14 1024, 4)]

private noncomputable def c0MaddPushEOps : List (Nat × MiniOp4 × Nat) :=
  [(0x680, .lw .x14 .x10 0, 2), (0x682, .fifoPush 0 .x14, 2),
   (0x684, .imm .addi .x10 .x10 4, 2), (0x686, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0MaddEv0Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x68a, .imm .addi .x10 .x0 1, 2), (0x68c, .evSet .x10, 2)]

private noncomputable def c0MaddTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x690, .bin .add .x10 .x0 .x2, 2), (0x692, .imm .addi .x12 .x2 32, 2),
   (0x694, .lw .x1 .x2 72, 2)]

private theorem c0Madd_dec :
    decodeSLBlock4 0 0x656 2 = some c0MaddProOps ∧
    checkJal4At 0 0x65c .x1 (-24) 2 = true ∧
    decodeSLBlock4 0 0x65e 4 = some c0MaddPopCmdOps ∧
    checkJal4At 0 0x666 .x1 (-26) 2 = true ∧
    decodeSLBlock4 0 0x668 1 = some [(0x668, .lw .x14 .x2 68, 2)] ∧
    checkJal4At 0 0x66a .x1 (-50) 2 = true ∧
    decodeSLBlock4 0 0x66c 1 = some [(0x66c, .bin .add .x11 .x0 .x10, 2)] ∧
    checkJal4At 0 0x66e .x1 (-1394) 2 = true ∧
    decodeSLBlock4 0 0x670 2 = some c0MaddAfterMulOps ∧
    checkJal4At 0 0x674 .x1 (-40) 2 = true ∧
    decodeSLBlock4 0 0x676 2 = some c0MaddCheckHiOps ∧
    checkBranch4At 0 0x67c 0 .x14 .x0 18 2 = true ∧
    decodeSLBlock4 0 0x67e 1 = some [(0x67e, .imm .addi .x11 .x0 8, 2)] ∧
    decodeSLBlock4 0 0x680 4 = some c0MaddPushEOps ∧
    checkBranch4At 0 0x688 1 .x11 .x0 (-8) 2 = true ∧
    decodeSLBlock4 0 0x68a 2 = some c0MaddEv0Ops ∧
    checkJal4At 0 0x68e .x1 (-76) 2 = true ∧
    decodeSLBlock4 0 0x690 3 = some c0MaddTailOps ∧
    checkJal4At 0 0x696 .x0 (-1450) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def c0DblA1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x6c6, .lw .x14 .x2 28, 2), (0x6c8, .fifoPush 2 .x14, 2),
   (0x6ca, .bin .add .x10 .x0 .x2, 2), (0x6cc, .imm .addi .x11 .x0 7, 2)]

private noncomputable def c0DblA2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x6d0, .imm .addi .x10 .x0 1, 2), (0x6d2, .evSet .x10, 2),
   (0x6d4, .imm .addi .x10 .x2 32, 2), (0x6d6, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def c0DblA3Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x6da, .bin .add .x10 .x0 .x2, 2), (0x6dc, .imm .addi .x11 .x2 32, 2)]

private noncomputable def c0DblG1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x6e0, .lw .x14 .x2 28, 2), (0x6e2, .fifoPush 2 .x14, 2),
   (0x6e4, .imm .addi .x11 .x0 7, 2)]

private noncomputable def c0DblGBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6e6, .lw .x14 .x10 0, 2), (0x6e8, .fifoPush 1 .x14, 2),
   (0x6ea, .fifoPush 2 .x14, 2), (0x6ec, .imm .addi .x10 .x10 4, 2),
   (0x6ee, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0DblG2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x6f2, .lw .x14 .x10 0, 2), (0x6f4, .fifoPush 1 .x14, 2),
   (0x6f6, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c0DblEInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6fc, .bin .add .x10 .x0 .x2, 2), (0x6fe, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c0DblEBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x700, .fifoPop .x14 1, 2), (0x702, .sw .x14 .x10 0, 2),
   (0x704, .imm .addi .x10 .x10 4, 2), (0x706, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0DblEv4Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x70a, .imm .addi .x10 .x0 16, 2), (0x70c, .evSet .x10, 2)]

private theorem c0Dbl_dec :
    decodeSLBlock4 0 0x6c6 4 = some c0DblA1Ops ∧
    checkJal4At 0 0x6ce .x1 (-172) 2 = true ∧
    decodeSLBlock4 0 0x6d0 4 = some c0DblA2Ops ∧
    checkJal4At 0 0x6d8 .x1 (-1502) 2 = true ∧
    decodeSLBlock4 0 0x6da 2 = some c0DblA3Ops ∧
    checkJal4At 0 0x6de .x1 (-1738) 2 = true ∧
    decodeSLBlock4 0 0x6e0 3 = some c0DblG1Ops ∧
    decodeSLBlock4 0 0x6e6 5 = some c0DblGBodyOps ∧
    checkBranch4At 0 0x6f0 1 .x11 .x0 (-10) 2 = true ∧
    decodeSLBlock4 0 0x6f2 3 = some c0DblG2Ops ∧
    checkJal4At 0 0x6f8 .x1 (-232) 2 = true ∧
    checkJal4At 0 0x6fa .x1 (-184) 2 = true ∧
    decodeSLBlock4 0 0x6fc 2 = some c0DblEInitOps ∧
    decodeSLBlock4 0 0x700 4 = some c0DblEBodyOps ∧
    checkBranch4At 0 0x708 1 .x11 .x0 (-8) 2 = true ∧
    decodeSLBlock4 0 0x70a 2 = some c0DblEv4Ops ∧
    checkJal4At 0 0x70e .x1 (-224) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Small Shared Loop / Word Helpers -/

private theorem bv32_ne_zero_of_pos_le8 {k : Nat} (h1 : 1 ≤ k) (h8 : k ≤ 8) :
    (BitVec.ofNat 32 (k - 1) != 0#32) = decide (k - 1 ≠ 0) := by
  have hc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem writeWords_loop_agree {im0 : Imem} {base : BitVec 32}
    (hHi : base.toNat + 32 ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    (off : Nat) (hoff : off < 8) (v : BitVec 32) :
    imemAgreeOutside im0 (im0.writeWord ((base + BitVec.ofNat 32 (4 * off)).extractLsb' 2 10) v)
      (base.toNat / 4 + off) (base.toNat / 4 + off + 1) := by
  intro idx hidx
  rw [readWord_writeWord_ite, beq_false_of_ne]
  · rfl
  · intro heq
    have ht := congrArg BitVec.toNat heq
    rw [bv32_idx_add_k base off (by omega) hAl] at ht
    omega

private theorem readWords_cons_step {im : Imem} {p : BitVec 32} {n : Nat} :
    readWords im p (n + 1) = im.readWord (p.extractLsb' 2 10) :: readWords im (p + 4#32) n := rfl

private theorem bv32_add_4_mul_succ (base : BitVec 32) (i : Nat) :
    base + BitVec.ofNat 32 (4 * i) + 4#32 = base + BitVec.ofNat 32 (4 * (i + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem coreIoExec_of_eq {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (h : CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1))
    {tr' : List (BitVec 32 × BioIoOp)} (htr : tr = tr') :
    CoreIoExec cid tr' (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) :=
  htr ▸ h

/-! ## 5. Verified Leaf Subroutines (`CoreIoExec 0`) -/

private theorem c0Zero8Loop_exec (base : BitVec 32)
    (hLo : coreStackBase 0 ≤ base.toNat) (hHi : base.toNat + 32 ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x8#32)
    (h10 : c0.regs.X10 = base + BitVec.ofNat 32 (4 * (8 - k)))
    (h11 : c0.regs.X11 = BitVec.ofNat 32 k) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0
        (purePcs ((List.replicate k [0x8, 0xc, 0xe, 0x10]).flatten.map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 (base + BitVec.ofNat 32 (4 * (8 - k))) k = List.replicate k 0#32 ∧
      imemAgreeOutside im0 im1 (base.toNat / 4 + (8 - k)) (base.toNat / 4 + 8) ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x12#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = base + 32#32 ∧ c1.regs.X11 = 0#32 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  induction k generalizing c0 im0 with
  | zero => omega
  | succ m ih =>
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    let ptr := base + BitVec.ofNat 32 (4 * (8 - (m + 1)))
    have hptr : c0.regs.X10 = ptr := h10
    have hStk : isCoreStackAddr 0 ptr :=
      isCoreStackAddr_add hLo (by omega) hAl (by omega)
    have hB := coreIoExec_of_slBlock4 0 3 0x8 c0Zero8BodyOps c0 im0 [] c0Leaf_dec.2.1
      hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c0Zero8BodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [h0_64, BitVec.add_zero, hptr]
        exact ⟨hStk, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0Zero8BodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨hexB, hldB, _, hntB, hnpB⟩
    simp only [hpc, h0_64, h4_64, hm1_64, BitVec.add_zero, hptr, h11,
      bv32_ofNat_sub1 (m + 1) (by omega) (by omega), Nat.add_sub_cancel,
      show (0x8#32 : BitVec 32) + 4#32 + 2#32 + 2#32 = 0x10#32 from by decide] at hexB hldB
    let imA := im0.writeWord (ptr.extractLsb' 2 10) 0#32
    let cA : BioCoreState :=
      { c0 with pc := 0x10#32
                regs := { c0.regs with X10 := ptr + 4#32, X11 := BitVec.ofNat 32 m } }
    have hBr := coreIoExec_branch4_tgt 0 0x10 1 .x11 .x0 (-8) 2 0x8#32 0x12#32 cA imA
      c0Leaf_dec.2.2.1 (by decide) (by decide) hldB hntB hnpB rfl
    have hcond : (getSReg cA .x11 != getSReg cA .x0) = decide (m ≠ 0) := by
      change (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0)
      simpa using bv32_ne_zero_of_pos_le8 (k := m + 1) (by omega) hk8
    rw [hcond] at hBr
    have hStep : CoreIoExec 0 (purePcs ([0x8, 0xc, 0xe, 0x10].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = { cA with pc := if decide (m ≠ 0) then 0x8#32 else 0x12#32 } ∧ im = imA) :=
      hexB.trans hBr
    have hagA : imemAgreeOutside im0 imA (base.toNat / 4 + (8 - (m + 1)))
        (base.toNat / 4 + (8 - (m + 1)) + 1) :=
      writeWords_loop_agree hHi hAl (8 - (m + 1)) (by omega) 0#32
    cases m with
    | zero =>
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hStep
      have hptr32 : ptr + 4#32 = base + 32#32 := by
        dsimp only [ptr]
        exact bv32_add_4_mul_succ base 7
      refine ⟨{ cA with pc := 0x12#32 }, imA, by simpa [purePcs] using hStep, ?_,
        imemAgreeOutside_mono hagA (Nat.le_refl _) (by omega), hldB, hnt, hnp, rfl, rfl, rfl,
        hptr32, rfl, rfl, rfl⟩
      change imA.readWord (ptr.extractLsb' 2 10) :: [] = [0#32]
      simp [imA, readWord_writeWord_ite]
    | succ m' =>
      have hne : decide (m' + 1 ≠ 0) = true := by simp
      simp only [hne, ↓reduceIte] at hStep
      have hptrNext : ptr + 4#32 = base + BitVec.ofNat 32 (4 * (8 - (m' + 1))) := by
        dsimp only [ptr]
        rw [show 8 - (m' + 1) = (8 - (m' + 2)) + 1 by omega, ← bv32_add_4_mul_succ]
      have ⟨cF, imF, hexR, hreadR, hagR, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, hfx11,
        hfgm, hfem⟩ :=
        ih (by omega) (by omega) { cA with pc := 0x8#32 } imA hldB hnt hnp rfl hptrNext rfl
      have htr : purePcs ([0x8, 0xc, 0xe, 0x10].map (BitVec.ofNat 32)) ++
          purePcs ((List.replicate (m' + 1) [0x8, 0xc, 0xe, 0x10]).flatten.map (BitVec.ofNat 32)) =
          purePcs ((List.replicate (m' + 2) [0x8, 0xc, 0xe, 0x10]).flatten.map
            (BitVec.ofNat 32)) := by
        simp only [purePcs, List.replicate_succ, List.flatten_cons, List.map_append]
      have hread0 : imF.readWord (ptr.extractLsb' 2 10) = 0#32 := by
        rw [hagR (ptr.extractLsb' 2 10) (.inl (by
          dsimp only [ptr]
          rw [bv32_idx_add_k base (8 - (m' + 2)) (by omega) hAl]
          omega))]
        simp [imA, readWord_writeWord_ite]
      refine ⟨cF, imF, htr ▸ hStep.trans hexR, ?_,
        (imemAgreeOutside_mono hagA (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hagR (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, hfx11, hfgm, hfem⟩
      rw [readWords_cons_step, hread0, hptrNext, hreadR]
      rfl

public section

/-- **`c0_zero8` (`0x6 -> ret`):** zeroes 8 consecutive stack words at `a0`. -/
theorem c0_zero8_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x6#32)
    (hLo : coreStackBase 0 ≤ c0.regs.X10.toNat) (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hAl : c0.regs.X10.toNat % 4 = 0) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 c0Zero8Tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 c0.regs.X10 8 = List.replicate 8 0#32 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 + 32#32 ∧ c1.gpioMask = c0.gpioMask ∧
      c1.eventMask = c0.eventMask := by
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hI := coreIoExec_of_slBlock4 0 1 0x6 [(0x6, .imm .addi .x11 .x0 8, 2)] c0 im0 []
    c0Leaf_dec.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨hexI, hldI, _, hntI, hnpI⟩
  simp only [hpc, h8_64, BitVec.zero_add, show (0x6#32 : BitVec 32) + 2#32 = 0x8#32 from by decide]
    at hexI
  let cI : BioCoreState := { c0 with pc := 0x8#32, regs := { c0.regs with X11 := 8#32 } }
  have ⟨cL, im1, hexL, hread, hag, hld1, hnt1, hnp1, hpc1, hlx1, hlx2, hlx10, _, hlgm, hlem⟩ :=
    c0Zero8Loop_exec c0.regs.X10 hLo hHi hAl 8 (by decide) (Nat.le_refl _) cI im0 hldI hntI hnpI rfl
      (by simp [cI]) rfl
  have hRet := coreIoExec_jalr4 0 0x12 .x1 cL im1 c0Leaf_dec.2.2.2.1 hld1 hnt1 hnp1 hpc1
  have htr : ([(0x6#32, BioIoOp.pure)] ++
      purePcs ((List.replicate 8 [0x8, 0xc, 0xe, 0x10]).flatten.map (BitVec.ofNat 32))) ++
      [(0x12#32, .pure)] = c0Zero8Tr := by
    dsimp only [c0Zero8Tr, purePcs]
    generalize (List.replicate 8 [0x8, 0xc, 0xe, 0x10]).flatten = r
    simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  exact ⟨{ cL with pc := getSReg cL .x1 &&& ~~~1#32 }, im1, htr ▸ (hexI.trans hexL).trans hRet,
    by simpa using hread, by simpa using hag, hld1, hnt1, hnp1,
    by
      change cL.regs.X1 &&& _ = _
      rw [hlx1],
    hlx1, hlx2, hlx10, hlgm, hlem⟩

end

private theorem c0PopX16Loop_exec (base : BitVec 32)
    (hLo : coreStackBase 0 ≤ base.toNat) (hHi : base.toNat + 32 ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    (ws : List (BitVec 32)) (h1 : 1 ≤ ws.length) (h8 : ws.length ≤ 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x614#32)
    (h12 : c0.regs.X12 = base + BitVec.ofNat 32 (4 * (8 - ws.length)))
    (h11 : c0.regs.X11 = BitVec.ofNat 32 ws.length) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0
        ((ws.map fun w => [(0x614#32, .fifoPop 0 w), (0x616#32, .pure), (0x618#32, .pure),
          (0x61a#32, .pure), (0x61c#32, .pure)]).flatten)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 (base + BitVec.ofNat 32 (4 * (8 - ws.length))) ws.length = ws ∧
      imemAgreeOutside im0 im1 (base.toNat / 4 + (8 - ws.length)) (base.toNat / 4 + 8) ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x61e#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  induction ws generalizing c0 im0 with
  | nil => simp at h1
  | cons w rest ih =>
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    simp only [List.length_cons] at h1 h8 h12 h11 ⊢
    let ptr := base + BitVec.ofNat 32 (4 * (8 - (rest.length + 1)))
    have hStk : isCoreStackAddr 0 ptr := isCoreStackAddr_add hLo (by omega) hAl (by omega)
    have hB := coreIoExec_of_slBlock4 0 4 0x614 c0PopX16BodyOps c0 im0 [w]
      c0Leaf_dec.2.2.2.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c0PopX16BodyOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h0_64, BitVec.add_zero, h12]
        exact ⟨List.cons_ne_nil _ _, hStk, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0PopX16BodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
    rcases hB with ⟨hexB, hldB, _, hntB, hnpB⟩
    simp only [hpc, h0_64, h4_64, hm1_64, BitVec.add_zero, h12, h11,
      bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega), Nat.add_sub_cancel,
      show (0x614#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x61c#32 from by decide]
      at hexB hldB
    let imA := im0.writeWord (ptr.extractLsb' 2 10) w
    let cA : BioCoreState :=
      { c0 with pc := 0x61c#32
                regs := { c0.regs with X11 := BitVec.ofNat 32 rest.length
                                       X12 := ptr + 4#32, X14 := w } }
    have hBr := coreIoExec_branch4_tgt 0 0x61c 1 .x11 .x0 (-8) 2 0x614#32 0x61e#32 cA imA
      c0Leaf_dec.2.2.2.2.2.2.1 (by decide) (by decide) hldB hntB hnpB rfl
    have hcond : (getSReg cA .x11 != getSReg cA .x0) = decide (rest.length ≠ 0) := by
      change (BitVec.ofNat 32 rest.length != 0#32) = decide (rest.length ≠ 0)
      simpa using bv32_ne_zero_of_pos_le8 (k := rest.length + 1) (by omega) h8
    rw [hcond] at hBr
    have hStep := hexB.trans hBr
    have hagA : imemAgreeOutside im0 imA (base.toNat / 4 + (8 - (rest.length + 1)))
        (base.toNat / 4 + (8 - (rest.length + 1)) + 1) :=
      writeWords_loop_agree (im0 := im0) hHi hAl (8 - (rest.length + 1)) (by omega) w
    cases rest with
    | nil =>
      simp only [List.length_nil, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hStep ⊢
      refine ⟨{ cA with pc := 0x61e#32 }, imA, by simpa using hStep, ?_,
        imemAgreeOutside_mono hagA (Nat.le_refl _) (by omega), hldB, hnt, hnp, rfl, rfl, rfl, rfl,
        rfl, rfl⟩
      change imA.readWord (ptr.extractLsb' 2 10) :: [] = [w]
      simp [imA, readWord_writeWord_ite]
    | cons w2 rest2 =>
      simp only [List.length_cons] at h8 hStep ⊢
      have hne : decide (rest2.length + 1 ≠ 0) = true := by simp
      simp only [hne, ↓reduceIte] at hStep
      have hptrNext : ptr + 4#32 = base + BitVec.ofNat 32 (4 * (8 - (rest2.length + 1))) := by
        dsimp only [ptr]
        simp only [List.length_cons]
        rw [show 8 - (rest2.length + 1) = (8 - (rest2.length + 1 + 1)) + 1 by omega,
          ← bv32_add_4_mul_succ]
      have ⟨cF, imF, hexR, hreadR, hagR, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, hfgm, hfem⟩ :=
        ih (by simp) (by
            simp
            omega)
          { cA with pc := 0x614#32 } imA hldB hnt hnp rfl hptrNext rfl
      have hread0 : imF.readWord (ptr.extractLsb' 2 10) = w := by
        rw [hagR (ptr.extractLsb' 2 10) (.inl (by
          dsimp only [ptr]
          simp only [List.length_cons]
          rw [bv32_idx_add_k base (8 - (rest2.length + 1 + 1)) (by omega) hAl]
          omega))]
        simp [imA, readWord_writeWord_ite]
      refine ⟨cF, imF, by simpa [List.cons_append] using hStep.trans hexR, ?_,
        (imemAgreeOutside_mono hagA (Nat.le_refl _) (by
            simp only [List.length_cons]
            omega)).trans
          (imemAgreeOutside_mono hagR (by
              simp only [List.length_cons]
              omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, hfgm, hfem⟩
      change imF.readWord (ptr.extractLsb' 2 10) :: readWords imF (ptr + 4#32) (rest2.length + 1) =
        w :: w2 :: rest2
      rw [hread0, hptrNext]
      exact congrArg (w :: ·) hreadR

public section

/-- **`c0_pop_x16` (`0x610 -> ret`):** pops 8 words `ws` from FIFO0 (`x16`) into `a0[0..7]`,
preserving `a0`, `ra`, `sp`, `gpioMask`, `eventMask`, and IMEM outside `a0[0..7]`. -/
theorem c0_pop_x16_exec (c0 : BioCoreState) (im0 : Imem) (ws : List (BitVec 32))
    (hLen : ws.length = 8)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x610#32)
    (hLo : coreStackBase 0 ≤ c0.regs.X10.toNat) (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hAl : c0.regs.X10.toNat % 4 = 0) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (c0PopX16Tr ws) (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 c0.regs.X10 8 = ws ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hI := coreIoExec_of_slBlock4 0 2 0x610 c0PopX16InitOps c0 im0 []
    c0Leaf_dec.2.2.2.2.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c0PopX16InitOps, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, c0PopX16InitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨hexI, hldI, _, hntI, hnpI⟩
  simp only [hpc, h8_64, BitVec.zero_add,
    show (0x610#32 : BitVec 32) + 2#32 + 2#32 = 0x614#32 from by decide] at hexI
  let cI : BioCoreState :=
    { c0 with pc := 0x614#32, regs := { c0.regs with X11 := 8#32, X12 := c0.regs.X10 } }
  have ⟨cL, im1, hexL, hread, hag, hld1, hnt1, hnp1, hpc1, hlx1, hlx2, hlx10, hlgm, hlem⟩ :=
    c0PopX16Loop_exec c0.regs.X10 hLo hHi hAl ws (by omega) (by omega) cI im0 hldI hntI hnpI rfl
      (by simp [cI, hLen]) (by simp [cI, hLen])
  have hRet := coreIoExec_jalr4 0 0x61e .x1 cL im1 c0Leaf_dec.2.2.2.2.2.2.2.1 hld1 hnt1 hnp1 hpc1
  exact ⟨{ cL with pc := getSReg cL .x1 &&& ~~~1#32 }, im1,
    by simpa [c0PopX16Tr] using (hexI.trans hexL).trans hRet,
    by simpa [hLen] using hread, by simpa [hLen] using hag, hld1, hnt1, hnp1,
    (by
      change cL.regs.X1 &&& _ = _
      rw [hlx1]), hlx1, hlx2, hlx10, hlgm, hlem⟩

end

private theorem c0PushX18Loop_exec (ws : List (BitVec 32)) (h1 : 1 ≤ ws.length) (h8 : ws.length ≤ 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x622#32)
    (hHi : c0.regs.X10.toNat + 4 * ws.length ≤ 0x1000) (hAl : c0.regs.X10.toNat % 4 = 0)
    (h11 : c0.regs.X11 = BitVec.ofNat 32 ws.length)
    (hRead : readWords im0 c0.regs.X10 ws.length = ws) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0
        ((ws.map fun w => [(0x622#32, .pure), (0x624#32, .fifoPush 2 w), (0x626#32, .pure),
          (0x628#32, .pure), (0x62a#32, .pure)]).flatten)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x62c#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 + BitVec.ofNat 32 (4 * ws.length) ∧ c1.regs.X11 = 0#32 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  induction ws generalizing c0 with
  | nil => simp at h1
  | cons w rest ih =>
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    simp only [List.length_cons] at h1 h8 hHi h11 hRead ⊢
    rw [readWords_cons_step] at hRead
    injection hRead with hw hrest
    have hLoc : isLocalWordAddr c0.regs.X10 := ⟨by omega, hAl⟩
    have hB := coreIoExec_of_slBlock4 0 4 0x622 c0PushX18BodyOps c0 im0 []
      c0Leaf_dec.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c0PushX18BodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [h0_64, BitVec.add_zero]
        exact ⟨hLoc, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0PushX18BodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨hexB, _, _, hntB, hnpB⟩
    simp only [hpc, h0_64, h4_64, hm1_64, BitVec.add_zero, hw, h11,
      bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega), Nat.add_sub_cancel,
      show (0x622#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x62a#32 from by decide] at hexB
    let cA : BioCoreState :=
      { c0 with pc := 0x62a#32
                regs := { c0.regs with X10 := c0.regs.X10 + 4#32
                                       X11 := BitVec.ofNat 32 rest.length, X14 := w } }
    have hBr := coreIoExec_branch4_tgt 0 0x62a 1 .x11 .x0 (-8) 2 0x622#32 0x62c#32 cA im0
      c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hntB hnpB rfl
    have hcond : (getSReg cA .x11 != getSReg cA .x0) = decide (rest.length ≠ 0) := by
      change (BitVec.ofNat 32 rest.length != 0#32) = decide (rest.length ≠ 0)
      simpa using bv32_ne_zero_of_pos_le8 (k := rest.length + 1) (by omega) h8
    rw [hcond] at hBr
    have hStep := hexB.trans hBr
    cases rest with
    | nil =>
      simp only [List.length_nil, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hStep ⊢
      exact ⟨{ cA with pc := 0x62c#32 }, by simpa using hStep, hnt, hnp, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩
    | cons w2 rest2 =>
      simp only [List.length_cons] at hStep ⊢
      have hNextNat : (c0.regs.X10 + 4#32).toNat = c0.regs.X10.toNat + 4 :=
        bv32_add_k_toNat c0.regs.X10 4 (by omega)
      have ⟨cF, hexR, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, hfx11, hfgm, hfem⟩ :=
        ih (by simp) (by
            simp only [List.length_cons] at h8 ⊢
            omega)
          { cA with pc := 0x622#32 } hnt hnp rfl
          (by
            change (c0.regs.X10 + 4#32).toNat + _ ≤ _
            rw [hNextNat]
            simp only [List.length_cons] at hHi ⊢
            omega)
          (by
            change (c0.regs.X10 + 4#32).toNat % 4 = 0
            rw [hNextNat]
            omega)
          rfl hrest
      have h10Fin : c0.regs.X10 + 4#32 + BitVec.ofNat 32 (4 * (rest2.length + 1)) =
          c0.regs.X10 + BitVec.ofNat 32 (4 * (rest2.length + 1 + 1)) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      exact ⟨cF, by simpa [List.cons_append] using hStep.trans hexR, hntF, hnpF, hpcF,
        hfx1, hfx2, by simpa [cA, h10Fin] using hfx10, hfx11, hfgm, hfem⟩

public section

/-- **`c0_push_x18_n` (`0x622 -> ret`):** pushes `ws` (`1 ≤ n ≤ 8` words at `a0`)
to FIFO2 (`x18`). -/
theorem c0_push_x18_n_exec (c0 : BioCoreState) (im0 : Imem) (ws : List (BitVec 32))
    (h1 : 1 ≤ ws.length) (h8 : ws.length ≤ 8)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x622#32)
    (hHi : c0.regs.X10.toNat + 4 * ws.length ≤ 0x1000) (hAl : c0.regs.X10.toNat % 4 = 0)
    (h11 : c0.regs.X11 = BitVec.ofNat 32 ws.length)
    (hRead : readWords im0 c0.regs.X10 ws.length = ws) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (c0PushX18NTr ws) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = c0.regs.X1 &&& ~~~1#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 + BitVec.ofNat 32 (4 * ws.length) ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have ⟨cL, hexL, hntL, hnpL, hpcL, hlx1, hlx2, hlx10, _, hlgm, hlem⟩ :=
    c0PushX18Loop_exec ws h1 h8 c0 im0 hload hnt hnp hpc hHi hAl h11 hRead
  have hRet := coreIoExec_jalr4 0 0x62c .x1 cL im0 c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.1
    hload hntL hnpL hpcL
  exact ⟨{ cL with pc := getSReg cL .x1 &&& ~~~1#32 }, hexL.trans hRet, hntL, hnpL,
    (by
      change cL.regs.X1 &&& _ = _
      rw [hlx1]), hlx1, hlx2, hlx10, hlgm, hlem⟩

/-- **`c0_push_x18` (`0x620 -> ret`):** pushes 8 words `ws` at `a0` to FIFO2 (`x18`). -/
theorem c0_push_x18_exec (c0 : BioCoreState) (im0 : Imem) (ws : List (BitVec 32))
    (hLen : ws.length = 8)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x620#32)
    (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000) (hAl : c0.regs.X10.toNat % 4 = 0)
    (hRead : readWords im0 c0.regs.X10 8 = ws) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (c0PushX18Tr ws) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = c0.regs.X1 &&& ~~~1#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 + 32#32 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hI := coreIoExec_of_slBlock4 0 1 0x620 [(0x620, .imm .addi .x11 .x0 8, 2)] c0 im0 []
    c0Leaf_dec.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨hexI, hldI, _, hntI, hnpI⟩
  simp only [hpc, h8_64, BitVec.zero_add,
    show (0x620#32 : BitVec 32) + 2#32 = 0x622#32 from by decide] at hexI
  let cI : BioCoreState := { c0 with pc := 0x622#32, regs := { c0.regs with X11 := 8#32 } }
  have ⟨cF, hexL, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, hfgm, hfem⟩ :=
    c0_push_x18_n_exec cI im0 ws (by omega) (by omega) hldI hntI hnpI rfl
      (by
        simp [cI, hLen]
        omega) hAl (by simp [cI, hLen]) (by simpa [cI, hLen] using hRead)
  exact ⟨cF, by simpa [c0PushX18Tr] using hexI.trans hexL, hntF, hnpF, hpcF, hfx1, hfx2,
    by simpa [cI, hLen] using hfx10, hfgm, hfem⟩

/-- **`c0_mul_0_32` (`0x62e -> fe_mul -> ret`):** computes `0(sp) = 0(sp) * 32(sp)`. -/
theorem c0_mul_0_32_exec (c0 : BioCoreState) (im0 : Imem) (a b : List (BitVec 32))
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x62e#32)
    (hsp : c0.regs.X2 = 0x0fb0#32)
    (hA : readWords im0 0x0fb0#32 8 = a) (hB : readWords im0 0x0fd0#32 8 = b) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 c0Mul032Tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 0x0fb0#32 8 = reduce512_8 (win4Mul16 a b) ∧
      (∀ idx : BitVec 10,
        (idx.toNat < 0x0f70 / 4 ∨ 0x0fd0 / 4 ≤ idx.toNat) → im1.readWord idx = im0.readWord idx) ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = 0x0fb0#32 ∧
      c1.regs.X10 = 0x0fb0#32 := by
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have hI := coreIoExec_of_slBlock4 0 3 0x62e c0Mul032Ops c0 im0 []
    c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
    (by
      dsimp only [SLBlock4Pre, c0Mul032Ops, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, c0Mul032Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨hexI, hldI, _, hntI, hnpI⟩
  simp only [hpc, hsp, h32_64, BitVec.zero_add,
    show (0x62e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x634#32 from by decide,
    show (0x0fb0#32 : BitVec 32) + 32#32 = 0x0fd0#32 from by decide] at hexI
  let cI : BioCoreState :=
    { c0 with pc := 0x634#32
              regs := { c0.regs with X2 := 0x0fb0#32, X10 := 0x0fb0#32
                                     X11 := 0x0fb0#32, X12 := 0x0fd0#32 } }
  have hexI' : CoreIoExec 0 [(0x62e#32, .pure), (0x630#32, .pure), (0x632#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cI ∧ im = im0) := hexI
  have hJ := coreIoExec_jal4_tgt 0 0x634 .x0 (-1336) 2 0x636#32 (BitVec.ofNat 32 (feMulBase 0))
    cI im0 c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hldI hntI hnpI rfl
  dsimp only [setSReg] at hJ
  have ⟨cF, imF, hexM, hread, hag, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩ :=
    fe_mul_exec_all 0 { cI with pc := BitVec.ofNat 32 (feMulBase 0) } im0 a b
      hldI hntI hnpI rfl (by simp [cI, coreStackBase]) (by simp [cI]) (by simp [cI])
      (by simp [cI, coreStackBase]) (by simp [cI]) (by simp [cI]) (by simp [cI])
      (by simp [cI]) (by simp [cI]) (by simp [cI]) (by simp [cI])
      (by simp [cI]) (by simp [cI]) (by simp [cI]) hA hB
  refine ⟨cF, imF, by simpa [c0Mul032Tr, purePcs] using (hexI'.trans hJ).trans hexM,
    hread, fun idx hidx => hag idx (by
      simp [cI]
      omega) (by
      simp [cI]
      omega),
    hldF, hntF, hnpF, hpcF, hfx1, by simpa [cI] using hfx2, hfx10⟩

/-- **`c0_tbl_a2` (`0x638 -> ret`):** decodes `a4 = c0CmdWord h idx neg` into
`a2 = c0TblAddr h idx` (`&tbl_ymx[h, idx]`). -/
theorem c0_tbl_a2_exec (c0 : BioCoreState) (im0 : Imem) (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x638#32) (h14 : c0.regs.X14 = c0CmdWord h idx neg) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0 c0TblA2Tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = c0.regs.X1 &&& ~~~1#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X12 = c0TblAddr h idx ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have h7ff : (2047 : Int64).toBitVec.setWidth 32 = 0x7ff#32 := by decide
  have h1892 : (1892 : Int64).toBitVec.setWidth 32 = 1892#32 := by decide
  have hI := coreIoExec_of_slBlock4 0 2 0x638 c0TblA2Ops c0 im0 []
    c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
    (by
      dsimp only [SLBlock4Pre, c0TblA2Ops, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, c0TblA2Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨hexI, hldI, _, hntI, hnpI⟩
  have haddr : BitVec.ofNat 32 (32 * (32 * h.val + idx.val)) + 1892#32 = c0TblAddr h idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [c0TblAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [hpc, h14, h7ff, h1892, c0CmdWord_and_7ff, haddr,
    show (0x638#32 : BitVec 32) + 4#32 + 4#32 = 0x640#32 from by decide] at hexI
  let cI : BioCoreState :=
    { c0 with pc := 0x640#32
              regs := { c0.regs with X12 := c0TblAddr h idx
                                     X13 := BitVec.ofNat 32 (32 * (32 * h.val + idx.val))
                                     X14 := c0CmdWord h idx neg } }
  have hexI' : CoreIoExec 0 [(0x638#32, .pure), (0x63c#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cI ∧ im = im0) := hexI
  have hRet := coreIoExec_jalr4 0 0x640 .x1 cI im0 c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hldI hntI hnpI rfl
  exact ⟨{ cI with pc := getSReg cI .x1 &&& ~~~1#32 },
    by simpa [c0TblA2Tr, purePcs] using hexI'.trans hRet, hntI, hnpI, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- **`c0_wait_ev` (`0x644 -> ret`):** waits on event mask `a0 ≠ 0` and clears it.
Quantifies existentially over the returned `aggVal : BitVec 32` stored in `a1`! -/
theorem c0_wait_ev_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x644#32) (hmask : c0.regs.X10 ≠ 0#32) :
    CoreIoExec 0 (c0WaitEvTr c0.regs.X10)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        (∃ aggVal : BitVec 32,
          c = { c0 with pc := c0.regs.X1 &&& ~~~1#32
                        regs := { c0.regs with X11 := aggVal }
                        eventMask := c0.regs.X10 }) ∧
        im = im0) := by
  have hS1 := coreIoExec_of_slBlock4 0 1 0x644 [(0x644, .bin .add .x27 .x0 .x10, 2)] c0 im0 []
    c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
    (by
      dsimp only [SLBlock4Pre, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hS1
  rcases hS1 with ⟨hex1, _, _, _, _⟩
  simp only [hpc, BitVec.zero_add,
    show (0x644#32 : BitVec 32) + 2#32 = 0x646#32 from by decide] at hex1
  let c1 : BioCoreState := { c0 with pc := 0x646#32, eventMask := c0.regs.X10 }
  have hW := coreIoExec_evWait4 0 0x646 .x11 2 0x648#32 c1 im0
    c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) hmask hload hnt hnp rfl
  have hTail : CoreIoExec 0
      [(0x648#32, .evClr (c0.regs.X10.extractLsb' 0 24)), (0x64a#32, .pure)]
      (fun c im => (∃ aggVal : BitVec 32, c = { setSReg c1 .x11 aggVal with pc := 0x648#32 }) ∧
        im = im0)
      (fun c im =>
        (∃ aggVal : BitVec 32,
          c = { c0 with pc := c0.regs.X1 &&& ~~~1#32
                        regs := { c0.regs with X11 := aggVal }
                        eventMask := c0.regs.X10 }) ∧
        im = im0) := by
    refine (coreIoExec_exists_left (P := fun aggVal c im =>
        c = { setSReg c1 .x11 aggVal with pc := 0x648#32 } ∧ im = im0) fun aggVal => ?_).conseq
      (fun _ _ ⟨⟨a, hc⟩, hi⟩ => ⟨a, hc, hi⟩) (fun _ _ h => h)
    let c2 : BioCoreState := { setSReg c1 .x11 aggVal with pc := 0x648#32 }
    have hClr := coreIoExec_of_slBlock4 0 1 0x648 [(0x648, .evClr .x10, 2)] c2 im0 []
      c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl
      (by
        dsimp only [SLBlock4Pre, Mini4Pre]
        trivial)
    dsimp only [evalSLBlock4, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set, c2, c1] at hClr
    rcases hClr with ⟨hexClr, _, _, _, _⟩
    simp only [show (0x648#32 : BitVec 32) + 2#32 = 0x64a#32 from by decide] at hexClr
    let c3 : BioCoreState :=
      { c0 with pc := 0x64a#32, regs := { c0.regs with X11 := aggVal }, eventMask := c0.regs.X10 }
    have hRet := coreIoExec_jalr4 0 0x64a .x1 c3 im0
      c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl
    exact (hexClr.trans hRet).conseq (fun _ _ h => h) fun _ _ ⟨hc, hi⟩ => ⟨⟨aggVal, hc⟩, hi⟩
  exact (hex1.trans (hW.trans hTail))

/-- **`c0_wait_ev2` (`0x642 -> ret`):** waits on event bit 2 (`mask = 4`) and clears it. -/
theorem c0_wait_ev2_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x642#32) :
    CoreIoExec 0 c0WaitEv2Tr
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        (∃ aggVal : BitVec 32,
          c = { c0 with pc := c0.regs.X1 &&& ~~~1#32
                        regs := { c0.regs with X10 := 4#32, X11 := aggVal }
                        eventMask := 4#32 }) ∧
        im = im0) := by
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hI := coreIoExec_of_slBlock4 0 1 0x642 [(0x642, .imm .addi .x10 .x0 4, 2)] c0 im0 []
    c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
    (by
      dsimp only [SLBlock4Pre, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨hexI, _, _, _, _⟩
  simp only [hpc, h4_64, BitVec.zero_add,
    show (0x642#32 : BitVec 32) + 2#32 = 0x644#32 from by decide] at hexI
  let cI : BioCoreState := { c0 with pc := 0x644#32, regs := { c0.regs with X10 := 4#32 } }
  have hW := c0_wait_ev_exec cI im0 hload hnt hnp rfl (by
    change (4#32 : BitVec 32) ≠ 0#32
    decide)
  exact hexI.trans hW

/-- **`c0_addsub_ct` (`0x64c -> fe_sub_ba_fifo / fe_add_fifo -> ret`):**
Computes `if neg then pfAdd8 loc rem else pfSub8 rem loc` at `a0`, preserving `a0, ra, sp`. -/
theorem c0_addsub_ct_exec (c0 : BioCoreState) (im0 : Imem) (loc rem : List (BitVec 32))
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x64c#32)
    (hInLo : c0.regs.X11.toNat + 32 ≤ 0x1000) (hInAl : c0.regs.X11.toNat % 4 = 0)
    (hOutLo : coreStackBase 0 ≤ c0.regs.X10.toNat) (hOutHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOutAl : c0.regs.X10.toNat % 4 = 0)
    (hAlias : c0.regs.X10 = c0.regs.X11 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X11.toNat ∨ c0.regs.X11.toNat + 32 ≤ c0.regs.X10.toNat)
    (hLoc : readWords im0 c0.regs.X11 8 = loc) (hRemLen : rem.length = 8) :
    let neg := c0.regs.X14.slt 0#32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (c0AddSubCtTr neg loc rem)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 c0.regs.X10 8 = (if neg then pfAdd8 loc rem else pfSub8 rem loc) ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 := by
  have hBr := coreIoExec_branch4_tgt 0 0x64c 2 .x14 .x0 8 4 0x654#32 0x650#32 c0 im0
    c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp hpc
  dsimp only [getSReg, BioRegs.get] at hBr
  cases hneg : c0.regs.X14.slt 0#32 with
  | true =>
    simp only [hneg, ↓reduceIte] at hBr ⊢
    have hJ := coreIoExec_jal4_tgt 0 0x654 .x0 (-1484) 2 0x656#32 0x88#32
      { c0 with pc := 0x654#32 } im0
      c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide)
      hload hnt hnp rfl
    dsimp only [setSReg] at hJ
    have ⟨cF, imF, hexF, hread, hag, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, _, _⟩ :=
      fe_add_fifo_exec 0 (.inl rfl) { c0 with pc := 0x88#32 } im0 loc rem
        hload hnt hnp rfl hInLo hInAl hOutLo hOutHi hOutAl hAlias hLoc hRemLen
    have hexF' : CoreIoExec 0 (feAddFifoTr 1 0 loc rem)
        (fun c im => c = { c0 with pc := 0x88#32 } ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) := hexF
    exact ⟨cF, imF, by simpa [c0AddSubCtTr] using (hBr.trans hJ).trans hexF',
      hread, hag, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩
  | false =>
    simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hBr ⊢
    have hNop := coreIoExec_of_slBlock4 0 1 0x650 [(0x650, .nop, 2)]
      { c0 with pc := 0x650#32 } im0 []
      c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl
      (by
        dsimp only [SLBlock4Pre, Mini4Pre]
        trivial)
    dsimp only [evalSLBlock4, execMini4] at hNop
    rcases hNop with ⟨hexN, _, _, _, _⟩
    simp only [show (0x650#32 : BitVec 32) + 2#32 = 0x652#32 from by decide] at hexN
    have hJ := coreIoExec_jal4_tgt 0 0x652 .x0 (-1598) 2 0x654#32 0x14#32
      { c0 with pc := 0x652#32 } im0
      c0Leaf_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      hload hnt hnp rfl
    dsimp only [setSReg] at hJ
    have ⟨cF, imF, hexF, hread, hag, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, _, _⟩ :=
      fe_sub_ba_fifo_exec 0 (.inl rfl) { c0 with pc := 0x14#32 } im0 loc rem
        hload hnt hnp rfl hInLo hInAl hOutLo hOutHi hOutAl hAlias hLoc hRemLen
    have hexF' : CoreIoExec 0 (feSubBaFifoTr 1 0 loc rem)
        (fun c im => c = { c0 with pc := 0x14#32 } ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) := hexF
    exact ⟨cF, imF, by simpa [c0AddSubCtTr] using ((hBr.trans hexN).trans hJ).trans hexF',
      hread, hag, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩

end

/-! ## 6. Verified `c0_madd` (`0x656 -> fe_mul_a_fifo -> ret`) -/

private theorem c0MaddPushELoop_exec (ws : List (BitVec 32))
    (h1 : 1 ≤ ws.length) (h8 : ws.length ≤ 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x680#32)
    (hHi : c0.regs.X10.toNat + 4 * ws.length ≤ 0x1000) (hAl : c0.regs.X10.toNat % 4 = 0)
    (h11 : c0.regs.X11 = BitVec.ofNat 32 ws.length)
    (hRead : readWords im0 c0.regs.X10 ws.length = ws) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0
        ((ws.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
          (0x686#32, .pure), (0x688#32, .pure)]).flatten)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x68a#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 := by
  induction ws generalizing c0 with
  | nil => simp at h1
  | cons w rest ih =>
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    simp only [List.length_cons] at h1 h8 hHi h11 hRead ⊢
    rw [readWords_cons_step] at hRead
    injection hRead with hw hrest
    have hLoc : isLocalWordAddr c0.regs.X10 := ⟨by omega, hAl⟩
    have hB := coreIoExec_of_slBlock4 0 4 0x680 c0MaddPushEOps c0 im0 []
      c0Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c0MaddPushEOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [h0_64, BitVec.add_zero]
        exact ⟨hLoc, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0MaddPushEOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨hexB, _, _, hntB, hnpB⟩
    simp only [hpc, h0_64, h4_64, hm1_64, BitVec.add_zero, hw, h11,
      bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega), Nat.add_sub_cancel,
      show (0x680#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x688#32 from by decide] at hexB
    let cA : BioCoreState :=
      { c0 with pc := 0x688#32
                regs := { c0.regs with X10 := c0.regs.X10 + 4#32
                                       X11 := BitVec.ofNat 32 rest.length, X14 := w } }
    have hBr := coreIoExec_branch4_tgt 0 0x688 1 .x11 .x0 (-8) 2 0x680#32 0x68a#32 cA im0
      c0Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hntB hnpB rfl
    have hcond : (getSReg cA .x11 != getSReg cA .x0) = decide (rest.length ≠ 0) := by
      change (BitVec.ofNat 32 rest.length != 0#32) = decide (rest.length ≠ 0)
      simpa using bv32_ne_zero_of_pos_le8 (k := rest.length + 1) (by omega) h8
    rw [hcond] at hBr
    have hStep := hexB.trans hBr
    cases rest with
    | nil =>
      simp only [List.length_nil, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hStep ⊢
      exact ⟨{ cA with pc := 0x68a#32 }, by simpa using hStep, hnt, hnp, rfl, rfl, rfl⟩
    | cons w2 rest2 =>
      simp only [List.length_cons] at hStep ⊢
      have hNextNat : (c0.regs.X10 + 4#32).toNat = c0.regs.X10.toNat + 4 :=
        bv32_add_k_toNat c0.regs.X10 4 (by omega)
      have ⟨cF, hexR, hntF, hnpF, hpcF, hfx1, hfx2⟩ :=
        ih (by simp) (by
            simp only [List.length_cons] at h8 ⊢
            omega)
          { cA with pc := 0x680#32 } hnt hnp rfl
          (by
            change (c0.regs.X10 + 4#32).toNat + _ ≤ _
            rw [hNextNat]
            simp only [List.length_cons] at hHi ⊢
            omega)
          (by
            change (c0.regs.X10 + 4#32).toNat % 4 = 0
            rw [hNextNat]
            omega)
          rfl hrest
      exact ⟨cF, by simpa [List.cons_append] using hStep.trans hexR, hntF, hnpF, hpcF, hfx1, hfx2⟩

private theorem c0_madd_tail_exec (c8 : BioCoreState) (im5 : Imem)
    (raSave iterSave : BitVec 32) (F Eval : List (BitVec 32)) (hF : F.length = 8)
    (hld5 : coreImemLoaded 0 im5) (hnt8 : c8.trapped = false) (hnp8 : c8.pendingWb = none)
    (h8x2 : c8.regs.X2 = 0x0fb0#32)
    (hE' : readWords im5 0x0fd0#32 8 = Eval)
    (hRa5 : im5.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = raSave)
    (hIter5 : im5.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = iterSave) :
    let c8b : BioCoreState := { setSReg c8 .x1 0x690#32 with pc := 0x642#32 }
    CoreIoExec 0
      ([(0x690#32, .pure), (0x692#32, .pure), (0x694#32, .pure), (0x696#32, .pure)] ++
       feMulAFifoTr 0 F)
      (fun c im =>
        (∃ aggVal2 : BitVec 32,
          c = { c8b with pc := c8b.regs.X1 &&& ~~~1#32
                         regs := { c8b.regs with X10 := 4#32, X11 := aggVal2 }
                         eventMask := 4#32 }) ∧
        im = im5)
      (fun c im =>
        readWords im 0x0fb0#32 8 = reduce512_8 (win4Mul16 F Eval) ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = iterSave ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = raSave &&& ~~~1#32 ∧ c.regs.X2 = 0x0fb0#32) := by
  have h72_64 : (72 : Int64).toBitVec.setWidth 32 = 72#32 := by decide
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  dsimp only
  let c8b : BioCoreState := { setSReg c8 .x1 0x690#32 with pc := 0x642#32 }
  refine (coreIoExec_exists_left (P := fun aggVal2 c im =>
      c = { c8b with pc := c8b.regs.X1 &&& ~~~1#32
                     regs := { c8b.regs with X10 := 4#32, X11 := aggVal2 }
                     eventMask := 4#32 } ∧ im = im5) fun aggVal2 => ?_).conseq
    (fun _ _ ⟨⟨a, hc⟩, hi⟩ => ⟨a, hc, hi⟩) (fun _ _ h' => h')
  let c9 : BioCoreState :=
    { c8b with pc := 0x690#32
               regs := { c8b.regs with X2 := 0x0fb0#32, X10 := 4#32, X11 := aggVal2 }
               eventMask := 4#32 }
  have h9eq : { c8b with pc := c8b.regs.X1 &&& ~~~1#32
                         regs := { c8b.regs with X10 := 4#32, X11 := aggVal2 }
                         eventMask := 4#32 } = c9 := by
    dsimp only [c9, c8b, setSReg, BioRegs.set]
    rcases c8 with ⟨_, ⟨_, x2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at h8x2
    subst h8x2
    rfl
  have hT := coreIoExec_of_slBlock4 0 3 0x690 c0MaddTailOps c9 im5 []
    c0Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt8 hnp8 rfl (by
      dsimp only [SLBlock4Pre, c0MaddTailOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c9, c8b]
      rw [h72_64]
      exact ⟨trivial, trivial, by simp [isLocalWordAddr], trivial⟩)
  dsimp only [evalSLBlock4, c0MaddTailOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c9, c8b] at hT
  rcases hT with ⟨hexT, _, _, _, _⟩
  simp only [h32_64, h72_64, BitVec.zero_add,
    show (0x690#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x696#32 from by decide,
    show (0x0fb0#32 : BitVec 32) + 32#32 = 0x0fd0#32 from by decide,
    show (0x0fb0#32 : BitVec 32) + 72#32 = 0x0ff8#32 from by decide, hRa5] at hexT
  let c9b : BioCoreState :=
    { c8 with pc := 0x696#32
              regs := { c8.regs with X1 := raSave, X2 := 0x0fb0#32, X10 := 0x0fb0#32
                                     X11 := aggVal2, X12 := 0x0fd0#32 }
              eventMask := 4#32 }
  have hJ7 := coreIoExec_jal4_tgt 0 0x696 .x0 (-1450) 2 0x698#32
    (BitVec.ofNat 32 (feMulBase 0 - 16)) c9b im5
    c0Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) hld5 hnt8 hnp8 rfl
  dsimp only [setSReg] at hJ7
  have ⟨cF, imF, hexMF, hreadF, hag5F, hldF, hntF, hnpF, hpcF, _, hFx2, _⟩ :=
    fe_mul_a_fifo_exec_all 0 (by decide)
      { c9b with pc := BitVec.ofNat 32 (feMulBase 0 - 16) } im5 F Eval hF
      hld5 hnt8 hnp8 rfl
      (by
        dsimp only [c9b, coreStackBase]
        decide)
      (by
        dsimp only [c9b]
        decide)
      (by
        dsimp only [c9b]
        decide)
      (by
        dsimp only [c9b, coreStackBase]
        decide)
      (by
        dsimp only [c9b]
        decide)
      (by
        dsimp only [c9b]
        decide)
      (by
        left
        dsimp only [c9b]
        decide)
      (by
        dsimp only [c9b]
        decide)
      (by
        dsimp only [c9b]
        decide)
      (by
        left
        dsimp only [c9b]
        decide) hE'
  have hTailExec : CoreIoExec 0
      ([(0x690#32, .pure), (0x692#32, .pure), (0x694#32, .pure), (0x696#32, .pure)] ++
       feMulAFifoTr 0 F)
      (fun c im => c = c9 ∧ im = im5) (fun c im => c = cF ∧ im = imF) := by
    dsimp only [c9, c8b, setSReg, BioRegs.set]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (hexT.trans hJ7).trans hexMF
  exact hTailExec.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans h9eq, hi⟩) (by
    rintro c im ⟨rfl, rfl⟩
    exact ⟨hreadF,
      (hag5F _ (.inr (by
        dsimp only [c9b]
        decide))
        (.inr (by
          dsimp only [c9b]
          decide))).trans hIter5,
      hldF, hntF, hnpF, hpcF, hFx2⟩)

private theorem c0_madd_opt_push_exec (h : Fin 2) (Eval : List (BitVec 32))
    (c7b : BioCoreState) (im5 : Imem)
    (hload : coreImemLoaded 0 im5) (hnt : c7b.trapped = false) (hnp : c7b.pendingWb = none)
    (hx2 : c7b.regs.X2 = 0x0fb0#32) (hx10 : c7b.regs.X10 = 0x0fd0#32)
    (hE' : readWords im5 0x0fd0#32 8 = Eval) :
    ∃ c8 : BioCoreState,
      CoreIoExec 0
        (if h.val = 1 then
          (0x67e#32, .pure) ::
          (Eval.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
            (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
          [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]
         else [])
        (fun c im => c = { c7b with pc := if h.val == 0 then 0x68e#32 else 0x67e#32 } ∧ im = im5)
        (fun c im => c = c8 ∧ im = im5) ∧
      c8.trapped = false ∧ c8.pendingWb = none ∧ c8.pc = 0x68e#32 ∧ c8.regs.X2 = 0x0fb0#32 := by
  have hELen : Eval.length = 8 := by rw [← hE', readWords_length]
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h1_64 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  rcases h with ⟨hv, hlt⟩
  match hv, hlt with
  | 0, _ =>
    exact ⟨{ c7b with pc := 0x68e#32 }, .nil fun _ _ h' => h', hnt, hnp, rfl, hx2⟩
  | 1, _ =>
    have hLi8 := coreIoExec_of_slBlock4 0 1 0x67e [(0x67e, .imm .addi .x11 .x0 8, 2)]
      { c7b with pc := 0x67e#32 } im5 [] c0Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.1
      hload hnt hnp rfl (by simp [SLBlock4Pre, Mini4Pre])
    dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hLi8
    rcases hLi8 with ⟨hexLi8, _, _, _, _⟩
    simp only [h8_64, BitVec.zero_add,
      show (0x67e#32 : BitVec 32) + 2#32 = 0x680#32 from by decide] at hexLi8
    let c7c : BioCoreState := { c7b with pc := 0x680#32, regs := { c7b.regs with X11 := 8#32 } }
    have ⟨c7d, hexP, hnt7d, hnp7d, hpc7d, _, h7dx2⟩ :=
      c0MaddPushELoop_exec Eval (by omega) (by omega) c7c im5 hload hnt hnp rfl
        (by
          change c7b.regs.X10.toNat + _ ≤ _
          rw [hx10, hELen]
          decide)
        (by
          change c7b.regs.X10.toNat % 4 = 0
          rw [hx10]
          decide)
        (by simp [c7c, hELen])
        (by
          change readWords im5 c7b.regs.X10 Eval.length = Eval
          rw [hx10, hELen]
          exact hE')
    have hEv0 := coreIoExec_of_slBlock4 0 2 0x68a c0MaddEv0Ops c7d im5 []
      c0Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt7d hnp7d hpc7d
      (by simp [SLBlock4Pre, c0MaddEv0Ops, Mini4Pre])
    dsimp only [evalSLBlock4, c0MaddEv0Ops, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hEv0
    rcases hEv0 with ⟨hexEv0, _, _, _, _⟩
    simp only [hpc7d, h1_64, BitVec.zero_add,
      show (0x68a#32 : BitVec 32) + 2#32 + 2#32 = 0x68e#32 from by decide,
      show (1#32 : BitVec 32).extractLsb' 0 24 = 1#24 from rfl] at hexEv0
    let c7e : BioCoreState :=
      { c7d with pc := 0x68e#32, regs := { c7d.regs with X10 := 1#32 } }
    exact ⟨c7e, by simpa [List.cons_append, List.nil_append, List.append_assoc] using
      (hexLi8.trans hexP).trans hexEv0, hnt7d, hnp7d, rfl, h7dx2.trans hx2⟩

public section

/-- **`c0_madd` (`0x656 -> fe_mul_a_fifo -> ret`):**
Executes one Core 0 mixed-addition step (`U0 = neg ? X+Y : Y-X`, `M0 = U0 * tbl_ymx[h,idx]`,
`E = neg ? M0+M1 : M1-M0`, optional `E -> x16` + `ev0` when `h = 1`, wait `ev2`, `X' = F * E`).
Preserves `ra`, `sp = 0x0fb0`, and `64(sp)` (loop counter) and all IMEM outside
`[0x0f70..0x0ff0) ∪ {0x0ff4, 0x0ff8}`! -/
theorem c0_madd_exec (c0 : BioCoreState) (im0 : Imem)
    (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (X Y M1 F : List (BitVec 32))
    (hY : Y.length = 8) (hM1 : M1.length = 8) (hF : F.length = 8)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x656#32) (hsp : c0.regs.X2 = 0x0fb0#32)
    (hX : readWords im0 0x0fb0#32 8 = X) :
    let U0 := if neg then pfAdd8 X Y else pfSub8 Y X
    let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 h idx))
    let E := if neg then pfAdd8 M0 M1 else pfSub8 M1 M0
    let X' := reduce512_8 (win4Mul16 F E)
    CoreIoExec 0 (c0MaddTr h idx neg X Y M0 M1 E F)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        readWords im 0x0fb0#32 8 = X' ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) =
          im0.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c0.regs.X1 &&& ~~~1#32 ∧ c.regs.X2 = 0x0fb0#32) := by
  have hXLen : X.length = 8 := by rw [← hX, readWords_length]
  have h72_64 : (72 : Int64).toBitVec.setWidth 32 = 72#32 := by decide
  have h68_64 : (68 : Int64).toBitVec.setWidth 32 = 68#32 := by decide
  have h64_64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h1024_64 : (1024 : Int64).toBitVec.setWidth 32 = 0x400#32 := by decide
  have hPro := coreIoExec_of_slBlock4 0 2 0x656 c0MaddProOps c0 im0 [] c0Madd_dec.1
    hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c0MaddProOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hsp, h72_64]
      exact ⟨by simp [isCoreStackAddr, coreStackBase], trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0MaddProOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hPro
  rcases hPro with ⟨hexPro, hld1, _, hnt1, hnp1⟩
  simp only [hpc, hsp, h72_64, h64_64, BitVec.zero_add,
    show (0x656#32 : BitVec 32) + 2#32 + 4#32 = 0x65c#32 from by decide,
    show (0x0fb0#32 : BitVec 32) + 72#32 = 0x0ff8#32 from by decide] at hexPro hld1
  let im1 := im0.writeWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) c0.regs.X1
  let c1 : BioCoreState :=
    { c0 with pc := 0x65c#32, regs := { c0.regs with X2 := 0x0fb0#32, X10 := 64#32 } }
  have hexPro' : CoreIoExec 0 [(0x656#32, .pure), (0x658#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) := hexPro
  have hJ1 := coreIoExec_jal4_tgt 0 0x65c .x1 (-24) 2 0x65e#32 0x644#32 c1 im1
    c0Madd_dec.2.1 (by decide) (by decide) hld1 hnt1 hnp1 rfl
  let c1b : BioCoreState := { setSReg c1 .x1 0x65e#32 with pc := 0x644#32 }
  have hW1 := c0_wait_ev_exec c1b im1 hld1 hnt1 hnp1 rfl (by
    change (64#32 : BitVec 32) ≠ 0#32
    decide)
  have hPostW1 : CoreIoExec 0
      ([(0x65e#32, .fifoPop 0 (c0CmdWord h idx neg)), (0x660#32, .pure),
        (0x662#32, .pure), (0x664#32, .pure), (0x666#32, .pure)] ++
       c0AddSubCtTr neg X Y ++
       [(0x668#32, .pure), (0x66a#32, .pure)] ++ c0TblA2Tr ++
       [(0x66c#32, .pure), (0x66e#32, .pure)] ++ feMulTr 0 ++
       [(0x670#32, .pure), (0x672#32, .pure), (0x674#32, .pure)] ++
       c0AddSubCtTr neg (reduce512_8 (win4Mul16 (if neg then pfAdd8 X Y else pfSub8 Y X)
         (coreTblWords 0 h idx))) M1 ++
       [(0x676#32, .pure), (0x678#32, .pure), (0x67c#32, .pure)] ++
       (if h.val = 1 then
         (0x67e#32, .pure) ::
         (((if neg then pfAdd8 (reduce512_8 (win4Mul16 (if neg then pfAdd8 X Y else pfSub8 Y X)
              (coreTblWords 0 h idx))) M1
            else pfSub8 M1 (reduce512_8 (win4Mul16 (if neg then pfAdd8 X Y else pfSub8 Y X)
              (coreTblWords 0 h idx)))).map fun w =>
            [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
             (0x686#32, .pure), (0x688#32, .pure)]).flatten) ++
         [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]
        else []) ++
       [(0x68e#32, .pure)] ++ c0WaitEv2Tr ++
       [(0x690#32, .pure), (0x692#32, .pure), (0x694#32, .pure), (0x696#32, .pure)] ++
       feMulAFifoTr 0 F)
      (fun c im =>
        (∃ aggVal : BitVec 32,
          c = { c1b with pc := c1b.regs.X1 &&& ~~~1#32
                         regs := { c1b.regs with X11 := aggVal }
                         eventMask := c1b.regs.X10 }) ∧
        im = im1)
      (fun c im =>
        readWords im 0x0fb0#32 8 =
          reduce512_8 (win4Mul16 F (if neg then
            pfAdd8 (reduce512_8 (win4Mul16 (if neg then pfAdd8 X Y else pfSub8 Y X)
              (coreTblWords 0 h idx))) M1
          else pfSub8 M1 (reduce512_8 (win4Mul16 (if neg then pfAdd8 X Y else pfSub8 Y X)
              (coreTblWords 0 h idx))))) ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) =
          im0.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = c0.regs.X1 &&& ~~~1#32 ∧ c.regs.X2 = 0x0fb0#32) := by
    refine (coreIoExec_exists_left (P := fun aggVal c im =>
        c = { c1b with pc := c1b.regs.X1 &&& ~~~1#32
                       regs := { c1b.regs with X11 := aggVal }
                       eventMask := c1b.regs.X10 } ∧ im = im1) fun aggVal => ?_).conseq
      (fun _ _ ⟨⟨a, hc⟩, hi⟩ => ⟨a, hc, hi⟩) (fun _ _ h' => h')
    let c2 : BioCoreState :=
      { c1b with pc := 0x65e#32, regs := { c1b.regs with X11 := aggVal }, eventMask := 64#32 }
    have hPop := coreIoExec_of_slBlock4 0 4 0x65e c0MaddPopCmdOps c2 im1 [c0CmdWord h idx neg]
      c0Madd_dec.2.2.1 hld1 hnt1 hnp1 rfl (by
        dsimp only [SLBlock4Pre, c0MaddPopCmdOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, c2, c1b, c1]
        rw [h68_64]
        exact ⟨List.cons_ne_nil _ _, by simp [isCoreStackAddr, coreStackBase],
          trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0MaddPopCmdOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons, c2, c1b, c1] at hPop
    rcases hPop with ⟨hexPop, hld2, _, hnt2, hnp2⟩
    simp only [h68_64, h32_64, BitVec.zero_add,
      show (0x65e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x666#32 from by decide,
      show (0x0fb0#32 : BitVec 32) + 68#32 = 0x0ff4#32 from by decide,
      show (0x0fb0#32 : BitVec 32) + 32#32 = 0x0fd0#32 from by decide] at hexPop hld2
    let im2 := im1.writeWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) (c0CmdWord h idx neg)
    let c2b : BioCoreState :=
      { c0 with pc := 0x666#32
                regs := { c0.regs with X1 := 0x65e#32, X2 := 0x0fb0#32, X10 := 0x0fd0#32
                                       X11 := 0x0fb0#32, X14 := c0CmdWord h idx neg }
                eventMask := 64#32 }
    have hexPop' : CoreIoExec 0
        [(0x65e#32, .fifoPop 0 (c0CmdWord h idx neg)), (0x660#32, .pure),
         (0x662#32, .pure), (0x664#32, .pure)]
        (fun c im => c = c2 ∧ im = im1) (fun c im => c = c2b ∧ im = im2) := hexPop
    have hX2 : readWords im2 0x0fb0#32 8 = X := by
      have hag1 : imemAgreeOutside im0 im2 (0x0ff4 / 4) 1024 := by
        intro w hw
        have h1 : w ≠ (0x0ff4#32 : BitVec 32).extractLsb' 2 10 := fun he => by
          have ht := congrArg BitVec.toNat he
          have hv : ((0x0ff4#32 : BitVec 32).extractLsb' 2 10).toNat = 1021 := rfl
          omega
        have h2 : w ≠ (0x0ff8#32 : BitVec 32).extractLsb' 2 10 := fun he => by
          have ht := congrArg BitVec.toNat he
          have hv : ((0x0ff8#32 : BitVec 32).extractLsb' 2 10).toNat = 1022 := rfl
          omega
        simp only [im2, im1, readWord_writeWord_ite, beq_false_of_ne h1, beq_false_of_ne h2,
          Bool.false_eq_true, ↓reduceIte]
      rw [readWords_eq_of_agreeOutside hag1 (by decide) (by decide) (by decide)]
      exact hX
    -- Call 1: c0_addsub_ct -> buf0 = U0
    have hJ2 := coreIoExec_jal4_tgt 0 0x666 .x1 (-26) 2 0x668#32 0x64c#32 c2b im2
      c0Madd_dec.2.2.2.1 (by decide) (by decide) hld2 hnt2 hnp2 rfl
    let c3 : BioCoreState := { setSReg c2b .x1 0x668#32 with pc := 0x64c#32 }
    have ⟨c4, im3, hexAS1, hU0, hag23, hld3, hnt3, hnp3, hpc4, h4x1, h4x2, h4x10⟩ :=
      c0_addsub_ct_exec c3 im2 X Y hld2 hnt2 hnp2 rfl
        (by simp [c3, c2b, setSReg, BioRegs.set])
        (by simp [c3, c2b, setSReg, BioRegs.set])
        (by simp [c3, c2b, setSReg, BioRegs.set, coreStackBase])
        (by simp [c3, c2b, setSReg, BioRegs.set])
        (by simp [c3, c2b, setSReg, BioRegs.set])
        (.inr (.inr (by simp [c3, c2b, setSReg, BioRegs.set]))) hX2 hY
    have hneg1 : c3.regs.X14.slt 0#32 = neg := c0CmdWord_slt_zero h idx neg
    simp only [hneg1] at hexAS1 hU0
    have hpc4' : c4.pc = 0x668#32 := by
      rw [hpc4]
      dsimp only [c3, c2b, setSReg, BioRegs.set]
      decide
    have h4x2' : c4.regs.X2 = 0x0fb0#32 := h4x2
    have h4x10' : c4.regs.X10 = 0x0fd0#32 := h4x10
    have hCmd3 : im3.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = c0CmdWord h idx neg := by
      rw [hag23 _ (.inr (by simp [c3, c2b, setSReg, BioRegs.set]))]
      simp [im2, readWord_writeWord_ite]
    -- lw a4, 68(sp); jal c0_tbl_a2; mv a1, a0; jal fe_mul
    have hLw1 := coreIoExec_of_slBlock4 0 1 0x668 [(0x668, .lw .x14 .x2 68, 2)] c4 im3 []
      c0Madd_dec.2.2.2.2.1 hld3 hnt3 hnp3 hpc4' (by
        dsimp only [SLBlock4Pre, Mini4Pre, getSReg, BioRegs.get]
        rw [h4x2', h68_64]
        exact ⟨by simp [isLocalWordAddr], trivial⟩)
    dsimp only [evalSLBlock4, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hLw1
    rcases hLw1 with ⟨hexLw1, _, _, _, _⟩
    simp only [hpc4', h4x2', h68_64,
      show (0x668#32 : BitVec 32) + 2#32 = 0x66a#32 from by decide,
      show (0x0fb0#32 : BitVec 32) + 68#32 = 0x0ff4#32 from by decide, hCmd3] at hexLw1
    let c4b : BioCoreState :=
      { c4 with pc := 0x66a#32
                regs := { c4.regs with X2 := 0x0fb0#32, X14 := c0CmdWord h idx neg } }
    have hJ3 := coreIoExec_jal4_tgt 0 0x66a .x1 (-50) 2 0x66c#32 0x638#32 c4b im3
      c0Madd_dec.2.2.2.2.2.1 (by decide) (by decide) hld3 hnt3 hnp3 rfl
    have ⟨c5, hexTbl, hnt5, hnp5, hpc5, _, h5x2, h5x10, h5x12, _, _⟩ :=
      c0_tbl_a2_exec { setSReg c4b .x1 0x66c#32 with pc := 0x638#32 } im3 h idx neg
        hld3 hnt3 hnp3 rfl rfl
    have hpc5' : c5.pc = 0x66c#32 := by
      rw [hpc5]
      dsimp only [c4b, setSReg, BioRegs.set]
      decide
    have h5x2' : c5.regs.X2 = 0x0fb0#32 := h5x2
    have h5x10' : c5.regs.X10 = 0x0fd0#32 := h5x10.trans h4x10'
    have hMv := coreIoExec_of_slBlock4 0 1 0x66c [(0x66c, .bin .add .x11 .x0 .x10, 2)] c5 im3 []
      c0Madd_dec.2.2.2.2.2.2.1 hld3 hnt5 hnp5 hpc5' (by
        dsimp only [SLBlock4Pre, Mini4Pre]
        trivial)
    dsimp only [evalSLBlock4, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hMv
    rcases hMv with ⟨hexMv, _, _, _, _⟩
    simp only [hpc5', h5x10', BitVec.zero_add,
      show (0x66c#32 : BitVec 32) + 2#32 = 0x66e#32 from by decide] at hexMv
    let c5b : BioCoreState :=
      { c5 with pc := 0x66e#32, regs := { c5.regs with X10 := 0x0fd0#32, X11 := 0x0fd0#32 } }
    have hJ4 := coreIoExec_jal4_tgt 0 0x66e .x1 (-1394) 2 0x670#32 (BitVec.ofNat 32 (feMulBase 0))
      c5b im3 c0Madd_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hld3 hnt5 hnp5 rfl
    let c5c : BioCoreState := { setSReg c5b .x1 0x670#32 with pc := BitVec.ofNat 32 (feMulBase 0) }
    have hTblNat : (c0TblAddr h idx).toNat = 1892 + 32 * (32 * h.val + idx.val) := by
      simp only [c0TblAddr, BitVec.toNat_ofNat]
      omega
    have hsp4016 : (0x0fb0#32 : BitVec 32).toNat = 4016 := rfl
    have ⟨c6, im4, hexMul, hM0, hag34, hld4, hnt6, hnp6, hpc6, _, h6x2, h6x10⟩ :=
      fe_mul_exec_all 0 c5c im3 (if neg then pfAdd8 X Y else pfSub8 Y X) (coreTblWords 0 h idx)
        hld3 hnt5 hnp5 rfl
        (by simp [c5c, c5b, setSReg, BioRegs.set, h5x2', coreStackBase])
        (by simp [c5c, c5b, setSReg, BioRegs.set, h5x2'])
        (by simp [c5c, c5b, setSReg, BioRegs.set, h5x2'])
        (by simp [c5c, c5b, setSReg, BioRegs.set, coreStackBase])
        (by simp [c5c, c5b, setSReg, BioRegs.set])
        (by simp [c5c, c5b, setSReg, BioRegs.set])
        (.inl (by simp [c5c, c5b, setSReg, BioRegs.set, h5x2']))
        (by simp [c5c, c5b, setSReg, BioRegs.set])
        (by simp [c5c, c5b, setSReg, BioRegs.set])
        (by simp [c5c, c5b, setSReg, BioRegs.set])
        (.inl (by simp [c5c, c5b, setSReg, BioRegs.set, h5x2']))
        (by
          change c5.regs.X12.toNat + 32 ≤ 0x1000
          rw [h5x12, hTblNat]
          omega)
        (by
          change c5.regs.X12.toNat % 4 = 0
          rw [h5x12, hTblNat]
          omega)
        (.inr (by
          change c5.regs.X12.toNat + 32 ≤ c5.regs.X2.toNat - 64
          rw [h5x12, h5x2', hTblNat, hsp4016]
          omega))
        hU0 (by
          change readWords im3 c5.regs.X12 8 = _
          rw [h5x12]
          exact readWords_c0Tbl hld3 h idx)
    have hpc6' : c6.pc = 0x670#32 := by
      rw [hpc6]
      dsimp only [c5c, c5b, setSReg, BioRegs.set]
      decide
    have h6x2' : c6.regs.X2 = 0x0fb0#32 := h6x2.trans h5x2'
    have h6x10' : c6.regs.X10 = 0x0fd0#32 := h6x10
    have hM0' : readWords im4 0x0fd0#32 8 =
        reduce512_8 (win4Mul16 (if neg then pfAdd8 X Y else pfSub8 Y X)
          (coreTblWords 0 h idx)) := hM0
    have hCmd4 : im4.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = c0CmdWord h idx neg := by
      rw [hag34 _ (.inr (by simp [c5c, c5b, setSReg, BioRegs.set, h5x2']))
        (.inr (by simp [c5c, c5b, setSReg, BioRegs.set]))]
      exact hCmd3
    -- lw a4, 68(sp); mv a1, a0; jal c0_addsub_ct -> buf0 = E
    have hAM := coreIoExec_of_slBlock4 0 2 0x670 c0MaddAfterMulOps c6 im4 []
      c0Madd_dec.2.2.2.2.2.2.2.2.1 hld4 hnt6 hnp6 hpc6' (by
        dsimp only [SLBlock4Pre, c0MaddAfterMulOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [h6x2', h68_64]
        exact ⟨by simp [isLocalWordAddr], trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0MaddAfterMulOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hAM
    rcases hAM with ⟨hexAM, _, _, _, _⟩
    simp only [hpc6', h6x2', h6x10', h68_64, BitVec.zero_add,
      show (0x670#32 : BitVec 32) + 2#32 + 2#32 = 0x674#32 from by decide,
      show (0x0fb0#32 : BitVec 32) + 68#32 = 0x0ff4#32 from by decide, hCmd4] at hexAM
    let c6b : BioCoreState :=
      { c6 with pc := 0x674#32
                regs := { c6.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32
                                       X11 := 0x0fd0#32, X14 := c0CmdWord h idx neg } }
    have hJ5 := coreIoExec_jal4_tgt 0 0x674 .x1 (-40) 2 0x676#32 0x64c#32 c6b im4
      c0Madd_dec.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld4 hnt6 hnp6 rfl
    let c6c : BioCoreState := { setSReg c6b .x1 0x676#32 with pc := 0x64c#32 }
    have ⟨c7, im5, hexAS2, hE, hag45, hld5, hnt7, hnp7, hpc7, _, h7x2, h7x10⟩ :=
      c0_addsub_ct_exec c6c im4 _ M1 hld4 hnt6 hnp6 rfl
        (by simp [c6c, c6b, setSReg, BioRegs.set])
        (by simp [c6c, c6b, setSReg, BioRegs.set])
        (by simp [c6c, c6b, setSReg, BioRegs.set, coreStackBase])
        (by simp [c6c, c6b, setSReg, BioRegs.set])
        (by simp [c6c, c6b, setSReg, BioRegs.set])
        (.inl rfl) hM0' hM1
    have hneg2 : c6c.regs.X14.slt 0#32 = neg := c0CmdWord_slt_zero h idx neg
    simp only [hneg2] at hexAS2 hE
    have hpc7' : c7.pc = 0x676#32 := by
      rw [hpc7]
      dsimp only [c6c, c6b, setSReg, BioRegs.set]
      decide
    have h7x2' : c7.regs.X2 = 0x0fb0#32 := h7x2
    have h7x10' : c7.regs.X10 = 0x0fd0#32 := h7x10
    let Eval := if neg then
      pfAdd8 (reduce512_8 (win4Mul16 (if neg then pfAdd8 X Y else pfSub8 Y X)
        (coreTblWords 0 h idx))) M1
      else pfSub8 M1 (reduce512_8 (win4Mul16 (if neg then pfAdd8 X Y else pfSub8 Y X)
        (coreTblWords 0 h idx)))
    have hE' : readWords im5 0x0fd0#32 8 = Eval := hE
    have hCmd5 : im5.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = c0CmdWord h idx neg := by
      rw [hag45 _ (.inr (by simp [c6c, c6b, setSReg, BioRegs.set]))]
      exact hCmd4
    -- Check is_hi (`andi a4, a4, 0x400; beqz a4, 0x68e`)
    have hCk := coreIoExec_of_slBlock4 0 2 0x676 c0MaddCheckHiOps c7 im5 []
      c0Madd_dec.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt7 hnp7 hpc7' (by
        dsimp only [SLBlock4Pre, c0MaddCheckHiOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [h7x2', h68_64]
        exact ⟨by simp [isLocalWordAddr], trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0MaddCheckHiOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hCk
    rcases hCk with ⟨hexCk, _, _, _, _⟩
    simp only [hpc7', h7x2', h68_64, h1024_64,
      show (0x676#32 : BitVec 32) + 2#32 + 4#32 = 0x67c#32 from by decide,
      show (0x0fb0#32 : BitVec 32) + 68#32 = 0x0ff4#32 from by decide, hCmd5] at hexCk
    let c7b : BioCoreState :=
      { c7 with pc := 0x67c#32
                regs := { c7.regs with X2 := 0x0fb0#32, X14 := c0CmdWord h idx neg &&& 0x400#32 } }
    have hBr := coreIoExec_branch4_tgt 0 0x67c 0 .x14 .x0 18 2 0x68e#32 0x67e#32 c7b im5
      c0Madd_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt7 hnp7 rfl
    dsimp only at hBr
    have hbeq : (getSReg c7b .x14 == getSReg c7b .x0) = (h.val == 0) :=
      c0CmdWord_and_400_eq_zero h idx neg
    rw [hbeq] at hBr
    -- Optional E -> x16 + ev0 branch (depends ONLY on h.val!)
    have ⟨c8, hexOpt, hnt8, hnp8, hpc8, h8x2⟩ :=
      c0_madd_opt_push_exec h Eval c7b im5 hld5 hnt7 hnp7 rfl h7x10' hE'
    -- jal c0_wait_ev2; tail-call fe_mul_a_fifo
    have hJ6 := coreIoExec_jal4_tgt 0 0x68e .x1 (-76) 2 0x690#32 0x642#32 c8 im5
      c0Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt8 hnp8 hpc8
    let c8b : BioCoreState := { setSReg c8 .x1 0x690#32 with pc := 0x642#32 }
    have hW2 := c0_wait_ev2_exec c8b im5 hld5 hnt8 hnp8 rfl
    have hRa5 : im5.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = c0.regs.X1 := by
      rw [hag45 _ (.inr (by simp [c6c, c6b, setSReg, BioRegs.set])),
          hag34 _ (.inr (by simp [c5c, c5b, setSReg, BioRegs.set, h5x2']))
            (.inr (by simp [c5c, c5b, setSReg, BioRegs.set])),
          hag23 _ (.inr (by simp [c3, c2b, setSReg, BioRegs.set]))]
      simp only [im2, im1, readWord_writeWord_ite,
        show ((0x0ff8#32 : BitVec 32).extractLsb' 2 10 ==
          (0x0ff4#32 : BitVec 32).extractLsb' 2 10) = false from by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hIter5 : im5.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) =
        im0.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) := by
      rw [hag45 _ (.inr (by simp [c6c, c6b, setSReg, BioRegs.set])),
          hag34 _ (.inr (by simp [c5c, c5b, setSReg, BioRegs.set, h5x2']))
            (.inr (by simp [c5c, c5b, setSReg, BioRegs.set])),
          hag23 _ (.inr (by simp [c3, c2b, setSReg, BioRegs.set]))]
      simp only [im2, im1, readWord_writeWord_ite,
        show (((0x0fb0#32 : BitVec 32) + 64#32).extractLsb' 2 10 ==
          (0x0ff4#32 : BitVec 32).extractLsb' 2 10) = false from by decide,
        show (((0x0fb0#32 : BitVec 32) + 64#32).extractLsb' 2 10 ==
          (0x0ff8#32 : BitVec 32).extractLsb' 2 10) = false from by decide,
        Bool.false_eq_true, ↓reduceIte]
    have hPostW2 := c0_madd_tail_exec c8 im5 c0.regs.X1
      (im0.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10)) F Eval hF
      hld5 hnt8 hnp8 h8x2 hE' hRa5 hIter5
    have hChain := ((((((((((hexPop'.trans hJ2).trans hexAS1).trans hexLw1).trans hJ3).trans
      hexTbl).trans hexMv).trans hJ4).trans hexMul).trans hexAM).trans hJ5).trans
      ((((hexAS2.trans hexCk).trans hBr).trans hexOpt).trans (hJ6.trans (hW2.trans hPostW2)))
    dsimp only [Eval, c2, c1b, c1, setSReg, BioRegs.set] at hChain ⊢
    simpa only [show (0x65e#32 : BitVec 32) &&& ~~~1#32 = 0x65e#32 from by decide,
      List.append_assoc, List.cons_append, List.nil_append] using hChain
  have hW1' : CoreIoExec 0 (c0WaitEvTr 64#32)
      (fun c im => c = c1b ∧ im = im1)
      (fun c im =>
        (∃ aggVal : BitVec 32,
          c = { c1b with pc := c1b.regs.X1 &&& ~~~1#32
                         regs := { c1b.regs with X11 := aggVal }
                         eventMask := c1b.regs.X10 }) ∧
        im = im1) := hW1
  simpa only [c0MaddTr, List.append_assoc, List.cons_append, List.nil_append] using
    (hexPro'.trans hJ1).trans (hW1'.trans hPostW1)

end

/-! ## 7. Verified Inline `pt_dbl` (`0x6c6..0x70e`) -/

private theorem c0DblGLoop_exec (ws : List (BitVec 32)) (h1 : 1 ≤ ws.length) (h7 : ws.length ≤ 7)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x6e6#32)
    (hHi : c0.regs.X10.toNat + 4 * ws.length ≤ 0x1000) (hAl : c0.regs.X10.toNat % 4 = 0)
    (h11 : c0.regs.X11 = BitVec.ofNat 32 ws.length)
    (hRead : readWords im0 c0.regs.X10 ws.length = ws) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0
        ((ws.map fun w => [(0x6e6#32, .pure), (0x6e8#32, .fifoPush 1 w),
          (0x6ea#32, .fifoPush 2 w), (0x6ec#32, .pure), (0x6ee#32, .pure),
          (0x6f0#32, .pure)]).flatten)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x6f2#32 ∧
      c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 + BitVec.ofNat 32 (4 * ws.length) := by
  induction ws generalizing c0 with
  | nil => simp at h1
  | cons w rest ih =>
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    simp only [List.length_cons] at h1 h7 hHi h11 hRead ⊢
    rw [readWords_cons_step] at hRead
    injection hRead with hw hrest
    have hLoc : isLocalWordAddr c0.regs.X10 := ⟨by omega, hAl⟩
    have hB := coreIoExec_of_slBlock4 0 5 0x6e6 c0DblGBodyOps c0 im0 []
      c0Dbl_dec.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c0DblGBodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
        rw [h0_64, BitVec.add_zero]
        exact ⟨hLoc, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0DblGBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨hexB, _, _, hntB, hnpB⟩
    simp only [hpc, h0_64, h4_64, hm1_64, BitVec.add_zero, hw, h11,
      bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega), Nat.add_sub_cancel,
      show (0x6e6#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x6f0#32 from by decide]
      at hexB
    let cA : BioCoreState :=
      { c0 with pc := 0x6f0#32
                regs := { c0.regs with X10 := c0.regs.X10 + 4#32
                                       X11 := BitVec.ofNat 32 rest.length, X14 := w } }
    have hBr := coreIoExec_branch4_tgt 0 0x6f0 1 .x11 .x0 (-10) 2 0x6e6#32 0x6f2#32 cA im0
      c0Dbl_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hntB hnpB rfl
    have hcond : (getSReg cA .x11 != getSReg cA .x0) = decide (rest.length ≠ 0) := by
      change (BitVec.ofNat 32 rest.length != 0#32) = decide (rest.length ≠ 0)
      simpa using bv32_ne_zero_of_pos_le8 (k := rest.length + 1) (by omega) (by omega)
    rw [hcond] at hBr
    have hStep := hexB.trans hBr
    cases rest with
    | nil =>
      simp only [List.length_nil, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hStep ⊢
      exact ⟨{ cA with pc := 0x6f2#32 }, by simpa using hStep, hnt, hnp, rfl, rfl, rfl⟩
    | cons w2 rest2 =>
      simp only [List.length_cons] at hStep ⊢
      have hNextNat : (c0.regs.X10 + 4#32).toNat = c0.regs.X10.toNat + 4 :=
        bv32_add_k_toNat c0.regs.X10 4 (by omega)
      have ⟨cF, hexR, hntF, hnpF, hpcF, hfx2, hfx10⟩ :=
        ih (by simp) (by
            simp only [List.length_cons] at h7 ⊢
            omega)
          { cA with pc := 0x6e6#32 } hnt hnp rfl
          (by
            change (c0.regs.X10 + 4#32).toNat + _ ≤ _
            rw [hNextNat]
            simp only [List.length_cons] at hHi ⊢
            omega)
          (by
            change (c0.regs.X10 + 4#32).toNat % 4 = 0
            rw [hNextNat]
            omega)
          rfl hrest
      have h10Fin : c0.regs.X10 + 4#32 + BitVec.ofNat 32 (4 * (rest2.length + 1)) =
          c0.regs.X10 + BitVec.ofNat 32 (4 * (rest2.length + 1 + 1)) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      exact ⟨cF, by simpa [List.cons_append] using hStep.trans hexR, hntF, hnpF, hpcF, hfx2,
        by simpa [cA, h10Fin] using hfx10⟩

private theorem c0DblELoop_exec (base : BitVec 32)
    (hLo : coreStackBase 0 ≤ base.toNat) (hHi : base.toNat + 32 ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    (ws : List (BitVec 32)) (h1 : 1 ≤ ws.length) (h8 : ws.length ≤ 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x700#32)
    (h10 : c0.regs.X10 = base + BitVec.ofNat 32 (4 * (8 - ws.length)))
    (h11 : c0.regs.X11 = BitVec.ofNat 32 ws.length) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0
        ((ws.map fun w => [(0x700#32, .fifoPop 1 w), (0x702#32, .pure), (0x704#32, .pure),
          (0x706#32, .pure), (0x708#32, .pure)]).flatten)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 (base + BitVec.ofNat 32 (4 * (8 - ws.length))) ws.length = ws ∧
      imemAgreeOutside im0 im1 (base.toNat / 4 + (8 - ws.length)) (base.toNat / 4 + 8) ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x70a#32 ∧ c1.regs.X2 = c0.regs.X2 := by
  induction ws generalizing c0 im0 with
  | nil => simp at h1
  | cons w rest ih =>
    have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    simp only [List.length_cons] at h1 h8 h10 h11 ⊢
    let ptr := base + BitVec.ofNat 32 (4 * (8 - (rest.length + 1)))
    have hStk : isCoreStackAddr 0 ptr := isCoreStackAddr_add hLo (by omega) hAl (by omega)
    have hB := coreIoExec_of_slBlock4 0 4 0x700 c0DblEBodyOps c0 im0 [w]
      c0Dbl_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c0DblEBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h0_64, BitVec.add_zero, h10]
        exact ⟨List.cons_ne_nil _ _, hStk, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0DblEBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
    rcases hB with ⟨hexB, hldB, _, hntB, hnpB⟩
    simp only [hpc, h0_64, h4_64, hm1_64, BitVec.add_zero, h10, h11,
      bv32_ofNat_sub1 (rest.length + 1) (by omega) (by omega), Nat.add_sub_cancel,
      show (0x700#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x708#32 from by decide]
      at hexB hldB
    let imA := im0.writeWord (ptr.extractLsb' 2 10) w
    let cA : BioCoreState :=
      { c0 with pc := 0x708#32
                regs := { c0.regs with X10 := ptr + 4#32
                                       X11 := BitVec.ofNat 32 rest.length, X14 := w } }
    have hBr := coreIoExec_branch4_tgt 0 0x708 1 .x11 .x0 (-8) 2 0x700#32 0x70a#32 cA imA
      c0Dbl_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hldB hntB hnpB rfl
    have hcond : (getSReg cA .x11 != getSReg cA .x0) = decide (rest.length ≠ 0) := by
      change (BitVec.ofNat 32 rest.length != 0#32) = decide (rest.length ≠ 0)
      simpa using bv32_ne_zero_of_pos_le8 (k := rest.length + 1) (by omega) h8
    rw [hcond] at hBr
    have hStep := hexB.trans hBr
    have hagA : imemAgreeOutside im0 imA (base.toNat / 4 + (8 - (rest.length + 1)))
        (base.toNat / 4 + (8 - (rest.length + 1)) + 1) :=
      writeWords_loop_agree (im0 := im0) hHi hAl (8 - (rest.length + 1)) (by omega) w
    cases rest with
    | nil =>
      simp only [List.length_nil, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hStep ⊢
      refine ⟨{ cA with pc := 0x70a#32 }, imA, by simpa using hStep, ?_,
        imemAgreeOutside_mono hagA (Nat.le_refl _) (by omega), hldB, hnt, hnp, rfl, rfl⟩
      change imA.readWord (ptr.extractLsb' 2 10) :: [] = [w]
      simp [imA, readWord_writeWord_ite]
    | cons w2 rest2 =>
      simp only [List.length_cons] at h8 hStep ⊢
      have hne : decide (rest2.length + 1 ≠ 0) = true := by simp
      simp only [hne, ↓reduceIte] at hStep
      have hptrNext : ptr + 4#32 = base + BitVec.ofNat 32 (4 * (8 - (rest2.length + 1))) := by
        dsimp only [ptr]
        simp only [List.length_cons]
        rw [show 8 - (rest2.length + 1) = (8 - (rest2.length + 1 + 1)) + 1 by omega,
          ← bv32_add_4_mul_succ]
      have ⟨cF, imF, hexR, hreadR, hagR, hldF, hntF, hnpF, hpcF, hfx2⟩ :=
        ih (by simp) (by
            simp
            omega)
          { cA with pc := 0x700#32 } imA hldB hnt hnp rfl hptrNext rfl
      have hread0 : imF.readWord (ptr.extractLsb' 2 10) = w := by
        rw [hagR (ptr.extractLsb' 2 10) (.inl (by
          dsimp only [ptr]
          simp only [List.length_cons]
          rw [bv32_idx_add_k base (8 - (rest2.length + 1 + 1)) (by omega) hAl]
          omega))]
        simp [imA, readWord_writeWord_ite]
      refine ⟨cF, imF, by simpa [List.cons_append] using hStep.trans hexR, ?_,
        (imemAgreeOutside_mono hagA (Nat.le_refl _) (by
            simp only [List.length_cons]
            omega)).trans
          (imemAgreeOutside_mono hagR (by
              simp only [List.length_cons]
              omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx2⟩
      change imF.readWord (ptr.extractLsb' 2 10) :: readWords imF (ptr + 4#32) (rest2.length + 1) =
        w :: w2 :: rest2
      rw [hread0, hptrNext]
      exact congrArg (w :: ·) hreadR

private theorem c0_pt_dbl_tail_exec (c6 : BioCoreState) (im3 : Imem)
    (F' Eneg : List (BitVec 32)) (iterVal : BitVec 32)
    (hE : Eneg.length = 8)
    (hld3 : coreImemLoaded 0 im3) (hnt6 : c6.trapped = false) (hnp6 : c6.pendingWb = none)
    (h6x2 : c6.regs.X2 = 0x0fb0#32)
    (hF'Read : readWords im3 0x0fd0#32 8 = F')
    (hIter3 : im3.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = iterVal) :
    CoreIoExec 0
      ([(0x6fc#32, .pure), (0x6fe#32, .pure)] ++
       (Eneg.map fun w => [(0x700#32, .fifoPop 1 w), (0x702#32, .pure), (0x704#32, .pure),
         (0x706#32, .pure), (0x708#32, .pure)]).flatten ++
       [(0x70a#32, .pure), (0x70c#32, .evSet 16#24), (0x70e#32, .pure)] ++
       c0Mul032Tr)
      (fun c im =>
        ∃ aggVal : BitVec 32,
          c = { c6 with pc := 0x6fc#32
                        regs := { c6.regs with X1 := 0x6fc#32, X10 := 4#32, X11 := aggVal }
                        eventMask := 4#32 } ∧
          im = im3)
      (fun c im =>
        readWords im 0x0fb0#32 8 = reduce512_8 (win4Mul16 Eneg F') ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = iterVal ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x710#32 ∧ c.regs.X2 = 0x0fb0#32) := by
  refine coreIoExec_exists_left fun aggVal => ?_
  let c6w : BioCoreState :=
    { c6 with pc := 0x6fc#32
              regs := { c6.regs with X1 := 0x6fc#32, X10 := 4#32, X11 := aggVal }
              eventMask := 4#32 }
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h16_64 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hEI := coreIoExec_of_slBlock4 0 2 0x6fc c0DblEInitOps c6w im3 []
    c0Dbl_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hld3 hnt6 hnp6 rfl
    (by
      dsimp only [SLBlock4Pre, c0DblEInitOps, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, c0DblEInitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hEI
  rcases hEI with ⟨hexEI, _, _, _, _⟩
  simp only [c6w, h6x2, h8_64, BitVec.zero_add,
    show (0x6fc#32 : BitVec 32) + 2#32 + 2#32 = 0x700#32 from by decide] at hexEI
  let c6b : BioCoreState :=
    { c6w with pc := 0x700#32
               regs := { c6w.regs with X2 := 0x0fb0#32, X10 := 0x0fb0#32, X11 := 8#32 } }
  have hexEI' : CoreIoExec 0 [(0x6fc#32, .pure), (0x6fe#32, .pure)]
      (fun c im => c = c6w ∧ im = im3) (fun c im => c = c6b ∧ im = im3) := by
    simpa [c6w, c6b, h6x2] using hexEI
  have ⟨c7, im4, hexEL, hERead, hag34, hld4, hnt7, hnp7, hpc7, h7x2⟩ :=
    c0DblELoop_exec 0x0fb0#32 (by decide) (by decide) (by decide) Eneg (by omega) (by omega)
      c6b im3 hld3 hnt6 hnp6 rfl (by simp [c6b, hE]) (by simp [c6b, hE])
  have h7x2' : c7.regs.X2 = 0x0fb0#32 := h7x2
  have hEv4 := coreIoExec_of_slBlock4 0 2 0x70a c0DblEv4Ops c7 im4 []
    c0Dbl_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld4 hnt7 hnp7 hpc7
    (by
      dsimp only [SLBlock4Pre, c0DblEv4Ops, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, c0DblEv4Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hEv4
  rcases hEv4 with ⟨hexEv4, _, _, _, _⟩
  simp only [hpc7, h16_64, BitVec.zero_add,
    show (0x70a#32 : BitVec 32) + 2#32 + 2#32 = 0x70e#32 from by decide,
    show (16#32 : BitVec 32).extractLsb' 0 24 = 16#24 from rfl] at hexEv4
  let c7b : BioCoreState := { c7 with pc := 0x70e#32, regs := { c7.regs with X10 := 16#32 } }
  have hJ5 := coreIoExec_jal4_tgt 0 0x70e .x1 (-224) 2 0x710#32 0x62e#32 c7b im4
    c0Dbl_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) hld4 hnt7 hnp7 rfl
  have hF'4 : readWords im4 0x0fd0#32 8 = F' := by
    rw [readWords_eq_of_agreeOutside (by simpa [hE] using hag34) (by decide) (by decide)
      (.inr (by decide))]
    exact hF'Read
  have ⟨cF, imF, hexMul, hOut, hag4F, hldF, hntF, hnpF, hpcF, _, hFx2, _⟩ :=
    c0_mul_0_32_exec { setSReg c7b .x1 0x710#32 with pc := 0x62e#32 } im4 Eneg F'
      hld4 hnt7 hnp7 rfl h7x2' (by simpa [hE] using hERead) hF'4
  have hIterF : imF.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) = iterVal := by
    have hag34' : imemAgreeOutside im3 im4 ((0x0fb0#32 : BitVec 32).toNat / 4)
        ((0x0fb0#32 : BitVec 32).toNat / 4 + 8) := by
      simpa [hE] using hag34
    rw [hag4F _ (.inr (by decide)), hag34' _ (.inr (by decide)), hIter3]
  have hCh := (hexEI'.trans hexEL).trans ((hexEv4.trans hJ5).trans hexMul)
  have hCh' : CoreIoExec 0
      ([(0x6fc#32, .pure), (0x6fe#32, .pure)] ++
       (Eneg.map fun w => [(0x700#32, .fifoPop 1 w), (0x702#32, .pure), (0x704#32, .pure),
         (0x706#32, .pure), (0x708#32, .pure)]).flatten ++
       [(0x70a#32, .pure), (0x70c#32, .evSet 16#24), (0x70e#32, .pure)] ++
       c0Mul032Tr)
      (fun c im => c = c6w ∧ im = im3) (fun c im => c = cF ∧ im = imF) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hCh
  refine hCh'.conseq (fun _ _ h => h) ?_
  rintro c im ⟨rfl, rfl⟩
  exact ⟨hOut, hIterF, hldF, hntF, hnpF,
    (by
      rw [hpcF]
      dsimp only [c7b, setSReg, BioRegs.set]
      decide), hFx2⟩

public section

/-- **Inline `pt_dbl` (`0x6c6..0x710`):**
Executes Core 0's projective-negation doubling step: pushes `X[7], X[0..6] -> x18` + `ev0`,
`A = X^2`, `G_neg = B - A` (FIFO-fused with C1), broadcasts `G_neg` to `x17/x18`, pops
`F' <- x16`, waits `ev2` (C1 drained `G_neg`), pops `E_neg <- x17`, signals `ev4`, and computes
`X' = E_neg * F'` at `0(sp)`. Preserves `sp = 0x0fb0` and `64(sp)` (`iter`)! -/
theorem c0_pt_dbl_exec (c0 : BioCoreState) (im0 : Imem)
    (X B F' Eneg : List (BitVec 32))
    (hB : B.length = 8) (hF' : F'.length = 8) (hE : Eneg.length = 8)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x6c6#32) (hsp : c0.regs.X2 = 0x0fb0#32)
    (hX : readWords im0 0x0fb0#32 8 = X) :
    let A := reduce512_8 (win4Mul16 X X)
    let Gneg := pfSub8 B A
    let X' := reduce512_8 (win4Mul16 Eneg F')
    CoreIoExec 0 (c0PtDblTr X A B Gneg F' Eneg)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        readWords im 0x0fb0#32 8 = X' ∧
        im.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) =
          im0.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) ∧
        coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x710#32 ∧ c.regs.X2 = 0x0fb0#32) := by
  have hXLen : X.length = 8 := by rw [← hX, readWords_length]
  rcases X with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | 
      ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hXLen
  have h28_64 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h1_64 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h7_64 : (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h16_64 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hx7 : im0.readWord ((0x0fb0#32 + 28#32).extractLsb' 2 10) = x7 :=
    readWord_of_readWords hX (by decide) (by decide) 7 (by decide)
  have hX7 : readWords im0 0x0fb0#32 7 = [x0, x1, x2, x3, x4, x5, x6] := by
    have hsplit : readWords im0 0x0fb0#32 (7 + 1) =
        readWords im0 0x0fb0#32 7 ++ readWords im0 (0x0fb0#32 + 28#32) 1 := by
      simpa using readWords_append im0 0x0fb0#32 7 1
    rw [show (7 + 1 : Nat) = 8 from rfl, hX] at hsplit
    have := congrArg (List.take 7) hsplit
    simpa [readWords_length] using this.symm
  -- Step 1: push X[7] -> x18, jal c0_push_x18_n (7 words)
  have hA1 := coreIoExec_of_slBlock4 0 4 0x6c6 c0DblA1Ops c0 im0 [] c0Dbl_dec.1
    hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c0DblA1Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hsp, h28_64]
      exact ⟨by simp [isLocalWordAddr], trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0DblA1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hA1
  rcases hA1 with ⟨hexA1, _, _, _, _⟩
  simp only [hpc, hsp, h28_64, h7_64, BitVec.zero_add, hx7,
    show (0x6c6#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x6ce#32 from by decide] at hexA1
  let c1 : BioCoreState :=
    { c0 with pc := 0x6ce#32
              regs := { c0.regs with X2 := 0x0fb0#32, X10 := 0x0fb0#32
                                     X11 := 7#32, X14 := x7 } }
  have hexA1' : CoreIoExec 0 [(0x6c6#32, .pure), (0x6c8#32, .fifoPush 2 x7),
      (0x6ca#32, .pure), (0x6cc#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) := hexA1
  have hJ1 := coreIoExec_jal4_tgt 0 0x6ce .x1 (-172) 2 0x6d0#32 0x622#32 c1 im0
    c0Dbl_dec.2.1 (by decide) (by decide) hload hnt hnp rfl
  have ⟨c2, hexP1, hnt2, hnp2, hpc2, _, h2x2, _, _, _⟩ :=
    c0_push_x18_n_exec { setSReg c1 .x1 0x6d0#32 with pc := 0x622#32 } im0
      [x0, x1, x2, x3, x4, x5, x6] (by simp) (by simp) hload hnt hnp rfl
      (by
        dsimp only [c1, setSReg, BioRegs.set, List.length_cons, List.length_nil]
        decide)
      (by
        dsimp only [c1, setSReg, BioRegs.set]
        decide) rfl hX7
  have hpc2' : c2.pc = 0x6d0#32 := by
    rw [hpc2]
    dsimp only [c1, setSReg, BioRegs.set]
    decide
  have h2x2' : c2.regs.X2 = 0x0fb0#32 := h2x2
  -- Step 2: evSet 1, jal fe_sqr -> 32(sp) = A
  have hA2 := coreIoExec_of_slBlock4 0 4 0x6d0 c0DblA2Ops c2 im0 [] c0Dbl_dec.2.2.1
    hload hnt2 hnp2 hpc2' (by
      dsimp only [SLBlock4Pre, c0DblA2Ops, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, c0DblA2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hA2
  rcases hA2 with ⟨hexA2, _, _, _, _⟩
  simp only [hpc2', h2x2', h1_64, h32_64, BitVec.zero_add,
    show (0x6d0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x6d8#32 from by decide,
    show (0x0fb0#32 : BitVec 32) + 32#32 = 0x0fd0#32 from by decide,
    show (1#32 : BitVec 32).extractLsb' 0 24 = 1#24 from rfl] at hexA2
  let c2b : BioCoreState :=
    { c2 with pc := 0x6d8#32
              regs := { c2.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32, X11 := 0x0fb0#32 } }
  have hexA2' : CoreIoExec 0 [(0x6d0#32, .pure), (0x6d2#32, .evSet 1#24),
      (0x6d4#32, .pure), (0x6d6#32, .pure)]
      (fun c im => c = c2 ∧ im = im0) (fun c im => c = c2b ∧ im = im0) := hexA2
  have hJ2 := coreIoExec_jal4_tgt 0 0x6d8 .x1 (-1502) 2 0x6da#32
    (BitVec.ofNat 32 (feMulBase 0 - 2)) c2b im0 c0Dbl_dec.2.2.2.1 (by decide) (by decide)
    hload hnt2 hnp2 rfl
  let c2c : BioCoreState :=
    { setSReg c2b .x1 0x6da#32 with pc := BitVec.ofNat 32 (feMulBase 0 - 2) }
  have ⟨c3, im1, hexSqr, hA, hag01, hld1, hnt3, hnp3, hpc3, _, h3x2, _⟩ :=
    fe_sqr_exec_all 0 c2c im0 [x0, x1, x2, x3, x4, x5, x6, x7] hload hnt2 hnp2 rfl
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set, coreStackBase]
        decide)
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        decide)
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        decide)
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set, coreStackBase]
        decide)
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        decide)
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        decide)
      (by
        left
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        decide)
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        decide)
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        decide)
      (by
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        decide)
      (by
        left
        dsimp only [c2c, c2b, setSReg, BioRegs.set]
        decide) hX
  have hpc3' : c3.pc = 0x6da#32 := by
    rw [hpc3]
    dsimp only [c2c, c2b, setSReg, BioRegs.set]
    decide
  have h3x2' : c3.regs.X2 = 0x0fb0#32 := h3x2
  -- Step 3: jal fe_sub_ba_fifo -> 0(sp) = Gneg = pfSub8 B A
  have hA3 := coreIoExec_of_slBlock4 0 2 0x6da c0DblA3Ops c3 im1 [] c0Dbl_dec.2.2.2.2.1
    hld1 hnt3 hnp3 hpc3' (by
      dsimp only [SLBlock4Pre, c0DblA3Ops, Mini4Pre]
      trivial)
  dsimp only [evalSLBlock4, c0DblA3Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hA3
  rcases hA3 with ⟨hexA3, _, _, _, _⟩
  simp only [hpc3', h3x2', h32_64, BitVec.zero_add,
    show (0x6da#32 : BitVec 32) + 2#32 + 2#32 = 0x6de#32 from by decide,
    show (0x0fb0#32 : BitVec 32) + 32#32 = 0x0fd0#32 from by decide] at hexA3
  let c3b : BioCoreState :=
    { c3 with pc := 0x6de#32
              regs := { c3.regs with X2 := 0x0fb0#32, X10 := 0x0fb0#32, X11 := 0x0fd0#32 } }
  have hexA3' : CoreIoExec 0 [(0x6da#32, .pure), (0x6dc#32, .pure)]
      (fun c im => c = c3 ∧ im = im1) (fun c im => c = c3b ∧ im = im1) := hexA3
  have hJ3 := coreIoExec_jal4_tgt 0 0x6de .x1 (-1738) 2 0x6e0#32 0x14#32 c3b im1
    c0Dbl_dec.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt3 hnp3 rfl
  let c3c : BioCoreState := { setSReg c3b .x1 0x6e0#32 with pc := 0x14#32 }
  have ⟨c4, im2, hexSub, hGneg, hag12, hld2, hnt4, hnp4, hpc4, _, h4x2, h4x10, _, _⟩ :=
    fe_sub_ba_fifo_exec 0 (.inl rfl) c3c im1 _ B hld1 hnt3 hnp3 rfl
      (by
        dsimp only [c3c, c3b, setSReg, BioRegs.set]
        decide)
      (by
        dsimp only [c3c, c3b, setSReg, BioRegs.set]
        decide)
      (by
        dsimp only [c3c, c3b, setSReg, BioRegs.set, coreStackBase]
        decide)
      (by
        dsimp only [c3c, c3b, setSReg, BioRegs.set]
        decide)
      (by
        dsimp only [c3c, c3b, setSReg, BioRegs.set]
        decide)
      (.inr (.inl (by
                    dsimp only [c3c, c3b, setSReg, BioRegs.set]
                    decide))) hA hB
  have hexSub' : CoreIoExec 0 (feSubBaFifoTr 1 0
      (reduce512_8 (win4Mul16 [x0, x1, x2, x3, x4, x5, x6, x7] [x0, x1, x2, x3, x4, x5, x6, x7])) B)
      (fun c im => c = c3c ∧ im = im1) (fun c im => c = c4 ∧ im = im2) := hexSub
  have hpc4' : c4.pc = 0x6e0#32 := by
    rw [hpc4]
    dsimp only [c3c, c3b, setSReg, BioRegs.set]
    decide
  have h4x2' : c4.regs.X2 = 0x0fb0#32 := h4x2
  have h4x10' : c4.regs.X10 = 0x0fb0#32 := h4x10
  have hGLen : (pfSub8 B (reduce512_8 (win4Mul16 [x0, x1, x2, x3, x4, x5, x6, x7]
      [x0, x1, x2, x3, x4, x5, x6, x7]))).length = 8 := by rw [← hGneg, readWords_length]
  dsimp only
  generalize hGeq : pfSub8 B (reduce512_8 (win4Mul16 [x0, x1, x2, x3, x4, x5, x6, x7]
      [x0, x1, x2, x3, x4, x5, x6, x7])) = Gval at hGLen hGneg ⊢
  rcases Gval with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | 
      ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, _ | ⟨g7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hGLen
  have hGneg' : readWords im2 0x0fb0#32 8 = [g0, g1, g2, g3, g4, g5, g6, g7] := hGneg
  have hg7 : im2.readWord ((0x0fb0#32 + 28#32).extractLsb' 2 10) = g7 :=
    readWord_of_readWords hGneg' (by decide) (by decide) 7 (by decide)
  have hG7 : readWords im2 0x0fb0#32 7 = [g0, g1, g2, g3, g4, g5, g6] := by
    have hsplit : readWords im2 0x0fb0#32 (7 + 1) =
        readWords im2 0x0fb0#32 7 ++ readWords im2 (0x0fb0#32 + 28#32) 1 := by
      simpa using readWords_append im2 0x0fb0#32 7 1
    rw [show (7 + 1 : Nat) = 8 from rfl, hGneg'] at hsplit
    have := congrArg (List.take 7) hsplit
    simpa [readWords_length] using this.symm
  -- Step 4: broadcast Gneg -> x17/x18
  have hG1 := coreIoExec_of_slBlock4 0 3 0x6e0 c0DblG1Ops c4 im2 []
    c0Dbl_dec.2.2.2.2.2.2.1 hld2 hnt4 hnp4 hpc4' (by
      dsimp only [SLBlock4Pre, c0DblG1Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [h4x2', h28_64]
      exact ⟨by simp [isLocalWordAddr], trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0DblG1Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hG1
  rcases hG1 with ⟨hexG1, _, _, _, _⟩
  simp only [hpc4', h4x2', h28_64, h7_64, BitVec.zero_add, hg7,
    show (0x6e0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x6e6#32 from by decide] at hexG1
  let c4b : BioCoreState :=
    { c4 with pc := 0x6e6#32
              regs := { c4.regs with X2 := 0x0fb0#32, X11 := 7#32, X14 := g7 } }
  have hexG1' : CoreIoExec 0 [(0x6e0#32, .pure), (0x6e2#32, .fifoPush 2 g7), (0x6e4#32, .pure)]
      (fun c im => c = c4 ∧ im = im2) (fun c im => c = c4b ∧ im = im2) := hexG1
  have ⟨c5, hexGL, hnt5, hnp5, hpc5, h5x2, h5x10⟩ :=
    c0DblGLoop_exec [g0, g1, g2, g3, g4, g5, g6] (by simp) (by simp) c4b im2 hld2 hnt4 hnp4 rfl
      (by
        change c4.regs.X10.toNat + 4 * 7 ≤ 0x1000
        rw [h4x10']
        decide)
      (by
        change c4.regs.X10.toNat % 4 = 0
        rw [h4x10']
        decide) rfl
      (by
        change readWords im2 c4.regs.X10 7 = _
        rw [h4x10']
        exact hG7)
  have h5x2' : c5.regs.X2 = 0x0fb0#32 := h5x2
  have h5x10' : c5.regs.X10 = 0x0fb0#32 + 28#32 := by
    simpa [c4b, h4x10'] using h5x10
  have hG2 := coreIoExec_of_slBlock4 0 3 0x6f2 c0DblG2Ops c5 im2 []
    c0Dbl_dec.2.2.2.2.2.2.2.2.2.1 hld2 hnt5 hnp5 hpc5 (by
      dsimp only [SLBlock4Pre, c0DblG2Ops, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [h5x10', h0_64, BitVec.add_zero]
      exact ⟨by simp [isLocalWordAddr], trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0DblG2Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hG2
  rcases hG2 with ⟨hexG2, _, _, _, _⟩
  simp only [hpc5, h5x2', h5x10', h0_64, h32_64, BitVec.add_zero, hg7,
    show (0x6f2#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x6f8#32 from by decide,
    show (0x0fb0#32 : BitVec 32) + 32#32 = 0x0fd0#32 from by decide] at hexG2
  let c5b : BioCoreState :=
    { c5 with pc := 0x6f8#32
              regs := { c5.regs with X2 := 0x0fb0#32, X10 := 0x0fd0#32, X14 := g7 } }
  have hexG2' : CoreIoExec 0 [(0x6f2#32, .pure), (0x6f4#32, .fifoPush 1 g7), (0x6f6#32, .pure)]
      (fun c im => c = c5 ∧ im = im2) (fun c im => c = c5b ∧ im = im2) := hexG2
  -- Step 5: pop F' <- x16 -> 32(sp); pop Eneg <- x17 -> 0(sp)
  have hJ4 := coreIoExec_jal4_tgt 0 0x6f8 .x1 (-232) 2 0x6fa#32 0x610#32 c5b im2
    c0Dbl_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 hnt5 hnp5 rfl
  let c5c : BioCoreState := { setSReg c5b .x1 0x6fa#32 with pc := 0x610#32 }
  have ⟨c6, im3, hexPopF, hF'Read, hag23, hld3, hnt6, hnp6, hpc6, _, h6x2, _, _, _⟩ :=
    c0_pop_x16_exec c5c im2 F' hF' hld2 hnt5 hnp5 rfl
      (by
        dsimp only [c5c, c5b, setSReg, BioRegs.set, coreStackBase]
        decide)
      (by
        dsimp only [c5c, c5b, setSReg, BioRegs.set]
        decide)
      (by
        dsimp only [c5c, c5b, setSReg, BioRegs.set]
        decide)
  have hpc6' : c6.pc = 0x6fa#32 := by
    rw [hpc6]
    dsimp only [c5c, c5b, setSReg, BioRegs.set]
    decide
  have hIter3 : im3.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) =
      im0.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10) := by
    rw [hag23 _ (.inr (by
          dsimp only [c5c, c5b, setSReg, BioRegs.set]
          decide)),
        hag12 _ (.inr (by
          dsimp only [c3c, c3b, setSReg, BioRegs.set]
          decide)),
        hag01 _ (.inr (by
          dsimp only [c2c, c2b, setSReg, BioRegs.set]
          decide))
                (.inr (by
                        dsimp only [c2c, c2b, setSReg, BioRegs.set]
                        decide))]
  have hJ4b := coreIoExec_jal4_tgt 0 0x6fa .x1 (-184) 2 0x6fc#32 0x642#32 c6 im3
    c0Dbl_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld3 hnt6 hnp6 hpc6'
  let c6w0 : BioCoreState := { setSReg c6 .x1 0x6fc#32 with pc := 0x642#32 }
  have hW2 := c0_wait_ev2_exec c6w0 im3 hld3 hnt6 hnp6 rfl
  have hW2' : CoreIoExec 0 c0WaitEv2Tr (fun c im => c = c6w0 ∧ im = im3)
      (fun c im =>
        ∃ aggVal : BitVec 32,
          c = { c6 with pc := 0x6fc#32
                        regs := { c6.regs with X1 := 0x6fc#32, X10 := 4#32, X11 := aggVal }
                        eventMask := 4#32 } ∧
          im = im3) :=
    hW2.conseq (fun _ _ h => h) fun c im ⟨⟨aggVal, hc⟩, him⟩ => by
      refine ⟨aggVal, ?_, him⟩
      rw [hc]
      dsimp only [c6w0, setSReg, BioRegs.set]
      have hpcAnd : (0x6fc#32 : BitVec 32) &&& ~~~1#32 = 0x6fc#32 := by decide
      rw [hpcAnd]
  have hTail := c0_pt_dbl_tail_exec c6 im3 F' Eneg
    (im0.readWord ((0x0fb0#32 + 64#32).extractLsb' 2 10)) hE hld3 hnt6 hnp6 h6x2 hF'Read hIter3
  have hFull := ((((((((((((hexA1'.trans hJ1).trans hexP1).trans hexA2').trans hJ2).trans
    hexSqr).trans hexA3').trans hJ3).trans hexSub').trans hexG1').trans hexGL).trans hexG2').trans
    ((((hJ4.trans hexPopF).trans hJ4b).trans hW2').trans hTail))
  simpa only [c0PtDblTr, List.append_assoc, List.cons_append, List.nil_append] using hFull

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
