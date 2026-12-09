/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for `fd_init_ctx` (`Cec/FrontDoor/Proofs/InitCtx.lean`)

Proves `fd_init_ctx_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

local instance : @Std.Associative (Mem 64 → Prop) Std.ExtHashMap.sep :=
  ⟨Std.ExtHashMap.sep_assoc⟩
local instance : @Std.Commutative (Mem 64 → Prop) Std.ExtHashMap.sep :=
  ⟨Std.ExtHashMap.sep_comm⟩

private theorem sep_perm {P Q : Mem 64 → Prop} (hEq : P = Q) {m : Mem 64} (hm : P m) : Q m :=
  hEq ▸ hm

private theorem option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

private theorem parseAigerHdr_bounds {bs : List UInt8} {hdr : AigerHdr} {pos : Nat}
    (h : parseAigerHdr bs = some (hdr, pos)) : hdr.O < 2 ^ 32 ∧ pos ≤ bs.length := by
  unfold parseAigerHdr at h
  obtain ⟨p1, _, h⟩ := option_bind_eq_some h
  obtain ⟨p2, _, h⟩ := option_bind_eq_some h
  obtain ⟨p3, _, h⟩ := option_bind_eq_some h
  obtain ⟨p4, _, h⟩ := option_bind_eq_some h
  obtain ⟨mp5, _, h⟩ := option_bind_eq_some h
  obtain ⟨p6, _, h⟩ := option_bind_eq_some h
  obtain ⟨ip7, _, h⟩ := option_bind_eq_some h
  obtain ⟨p8, _, h⟩ := option_bind_eq_some h
  obtain ⟨lp9, _, h⟩ := option_bind_eq_some h
  obtain ⟨p10, _, h⟩ := option_bind_eq_some h
  obtain ⟨op11, _, h⟩ := option_bind_eq_some h
  obtain ⟨p12, _, h⟩ := option_bind_eq_some h
  obtain ⟨ap13, _, h⟩ := option_bind_eq_some h
  obtain ⟨p14, h14, h⟩ := option_bind_eq_some h
  dsimp only at h
  split at h
  · injection h with hEq
    injection hEq with hHdr hPos
    rw [← hHdr, ← hPos]
    refine ⟨UInt32.toNat_lt _, ?_⟩
    unfold parseCh at h14
    split at h14
    · split at h14
      · simp only [Option.some.injEq] at h14; omega
      · cases h14
    · cases h14
  · cases h

private theorem fd_rejoin_work_ctx {wPtr wCap ctxPtr : BitVec 64}
    {workPre : List UInt8} {s : FdCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hWle : wPtr.toNat ≤ ctxPtr.toNat)
    (hCtxLe : ctxPtr.toNat + fdCtxBytesNat ≤ wPtr.toNat + wCap.toNat)
    (hNoWrap : wPtr.toNat + wCap.toNat < 2 ^ 64)
    (hPreLen : workPre.length = ctxPtr.toNat - wPtr.toNat)
    (hm : (bytesMem wPtr workPre ⋆ fdCtxMem ctxPtr s ⋆
      region (ctxPtr + BitVec.ofNat 64 fdCtxBytesNat)
        (wPtr.toNat + wCap.toNat - (ctxPtr.toNat + fdCtxBytesNat)) ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = wCap.toNat ∧ (bytesMem wPtr workBs' ⋆ R) m := by
  have hmReg : (region ctxPtr fdCtxBytesNat ⋆ (bytesMem wPtr workPre ⋆
      region (ctxPtr + BitVec.ofNat 64 fdCtxBytesNat)
        (wPtr.toNat + wCap.toNat - (ctxPtr.toNat + fdCtxBytesNat)) ⋆ R)) m :=
    sep_mono (P := fdCtxMem ctxPtr s) (fun _ h => fdCtxMem_to_region h) (by framecalc using hm)
  exact bytesMem_glue_region_frame (wPtr := wPtr) (cx := ctxPtr) (sz := fdCtxBytesNat)
    (wCap := wCap.toNat) (workPre := workPre) (m := m) hWle hCtxLe hNoWrap hPreLen
    (by framecalc using hmReg)

private theorem fd_countFreeBefore_le (entries : Array RMapEntry) (k : Nat) :
    countFreeBefore entries k ≤ min k entries.size := by
  unfold countFreeBefore
  have hStep : ∀ (l : List RMapEntry) (a : Nat),
      l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) a ≤ a + l.length := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons y ys ihy =>
      intro a
      simp only [List.foldl_cons, List.length_cons]
      cases y with
      | free => have := ihy (a + 1); simp only []; omega
      | constVal _ => have := ihy a; simp only []; omega
      | goldBit _ _ => have := ihy a; simp only []; omega
  have h1 := hStep (entries.toList.take k) 0
  simp only [Nat.zero_add, List.length_take, Array.length_toList] at h1
  exact h1

private theorem fd_init_fail_tail {P : Mem 64 → Prop} {wPtr wCap cx : BitVec 64}
    {workPre : List UInt8} {s : FdCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (hQFail : ∀ (workBs' : List UInt8) m', workBs'.length = wCap.toNat →
      (P ⋆ bytesMem wPtr workBs' ⋆ R) m' → Q (0#64, ()) m')
    (hWle : wPtr.toNat ≤ cx.toNat)
    (hCtxLe : cx.toNat + fdCtxBytesNat ≤ wPtr.toNat + wCap.toNat)
    (hNoWrap : wPtr.toNat + wCap.toNat < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - wPtr.toNat)
    (hm : (P ⋆ bytesMem wPtr workPre ⋆ fdCtxMem cx s ⋆
      region (cx + BitVec.ofNat 64 fdCtxBytesNat)
        (wPtr.toNat + wCap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R) m) :
    Q (0#64, ()) m := by
  obtain ⟨workBs', hLen', hm'⟩ := fd_rejoin_work_ctx (m := m)
    (R := P ⋆ R) hWle hCtxLe hNoWrap hPreLen (by framecalc using hm)
  exact hQFail workBs' m hLen' (by framecalc using hm')

private theorem pairwise_lt_len_le_aux :
    ∀ (l : List Nat) (lo n : Nat),
      l.Pairwise (· < ·) → (∀ x ∈ l, lo ≤ x ∧ x < n) → l.length ≤ n - lo
  | [], _, _, _, _ => Nat.zero_le _
  | a :: t, lo, n, hp, hbd => by
    have hcons := List.pairwise_cons.mp hp
    have ha := hbd a List.mem_cons_self
    have ih := pairwise_lt_len_le_aux t (a + 1) n hcons.2 fun x hx =>
      ⟨Nat.succ_le_of_lt (hcons.1 x hx), (hbd x (List.mem_cons_of_mem a hx)).2⟩
    simp only [List.length_cons]
    omega

private theorem fd_aiger_hdr_bds {I L A M : Nat} (hSum : M = I + L + A) (hMax : M ≤ aigerMaxM) :
    M < 2 ^ 32 ∧ I < 2 ^ 32 ∧ L < 2 ^ 32 ∧ A < 2 ^ 32 ∧
    I ≤ fdAigerMaxMNat ∧ L ≤ fdAigerMaxMNat ∧ A ≤ fdAigerMaxMNat := by
  unfold aigerMaxM fdAigerMaxMNat at *
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem fd_init_ok_of_steps
    {d : CecPairDescState} {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap} {pos0 pos1 : Nat} {cxPtr : BitVec 64}
    {s0 s1 s2 s3 s4 s5 : FdCtxState}
    (hs1Eq : s1 = { s0 with
      aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64
      aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64
      rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len
      work_ptr := d.work_ptr, work_cap := d.work_cap })
    (hs2Eq : s2 = { s1 with
      M0 := BitVec.ofNat 32 hdr0.M, I0 := BitVec.ofNat 32 hdr0.I,
      L0 := BitVec.ofNat 32 hdr0.L, O0 := BitVec.ofNat 32 hdr0.O,
      A0 := BitVec.ofNat 32 hdr0.A, pos0 := BitVec.ofNat 64 pos0 })
    (hs3Eq : s3 = { s2 with
      M1 := BitVec.ofNat 32 hdr1.M, I1 := BitVec.ofNat 32 hdr1.I,
      L1 := BitVec.ofNat 32 hdr1.L, O1 := BitVec.ofNat 32 hdr1.O,
      A1 := BitVec.ofNat 32 hdr1.A, pos1 := BitVec.ofNat 64 pos1 })
    (hs4Eq : s4 = { s3 with
      n_free := BitVec.ofNat 32 rm.nFree,
      n_mapped := BitVec.ofNat 32 (fdNMapped rm),
      n_pi_const := BitVec.ofNat 32 rm.piConsts.length })
    (hPres : FdSetupPreserves s5 s4) (hPtrs : FdArenaPtrs s5 cxPtr)
    (hHdr0 : parseAigerHdr aig0Bs = some (hdr0, pos0))
    (hHdr1 : parseAigerHdr aig1Bs = some (hdr1, pos1))
    (hPos0Le : pos0 ≤ aig0Bs.length) (hPos1Le : pos1 ≤ aig1Bs.length)
    (hRmap : parseRMap rmapBs hdr0.I hdr0.L hdr1.L = some rm)
    (_hFreeMap : rm.nFree + fdNMapped rm = hdr1.L)
    (hIEq : hdr0.I = hdr1.I) (hOEq : hdr0.O = hdr1.O) (hOBd : hdr0.O ≤ fdCecMaxOutNat)
    (hA0Len : d.aig0_len.toNat = aig0Bs.length)
    (hA1Len : d.aig1_len.toNat = aig1Bs.length)
    (hRmLen : d.rmap_len.toNat = rmapBs.length)
    (hA0Nz : d.aig0_ptr ≠ 0#64) (hA1Nz : d.aig1_ptr ≠ 0#64)
    (hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64)
    (hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64)
    (hRmNw : d.rmap_len ≠ 0#64 → d.rmap_ptr ≠ 0#64 ∧ d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64)
    (hWPtrNz : d.work_ptr ≠ 0#64) (hWAlign : d.work_ptr.toNat % 8 = 0)
    (hNoWrap : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64)
    (hWle : d.work_ptr.toNat ≤ cxPtr.toNat)
    (hCtxLe : cxPtr.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat)
    (hPiM : s5.n_pi_m.toNat = s4.I0.toNat + s4.L0.toNat + s4.n_free.toNat)
    (hGM : s5.n_gates_m.toNat = s4.A0.toNat + s4.A1.toNat)
    (hOM : s5.n_out_m.toNat =
      (if s4.O0.toNat + s4.n_mapped.toNat = 0 then 1 else s4.O0.toNat + s4.n_mapped.toNat))
    (hOBd' : s5.n_out_m.toNat ≤ fdCecMaxOutNat)
    (hMaxN : s5.n_pi_m.toNat + 1 + s5.n_gates_m.toNat < fdCecMaxNodesNat)
    (hCLen : s5.cec2_len.toNat = 20 + 8 * s5.n_gates_m.toNat + 8 * s5.n_out_m.toNat)
    (hCBs : cec2Bs.length = s5.cec2_len.toNat)
    (hPL : piVal.length = s4.I0.toNat) (hRL : r1Latch.length = s4.L1.toNat)
    (hL0L : lnxt0.length = s4.L0.toNat) (hO0L : out0.length = s4.O0.toNat)
    (hL1L : lnxt1.length = s4.L1.toNat) (hO1L : out1.length = s4.O1.toNat) :
    FdInitOk s5 cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm ∧
    parseAigerHdr aig0Bs = some (hdr0, s5.pos0.toNat) ∧
    parseAigerHdr aig1Bs = some (hdr1, s5.pos1.toNat) ∧
    s5.aig0_ptr = d.aig0_ptr ∧ s5.aig1_ptr = d.aig1_ptr ∧
    s5.rmap_ptr = d.rmap_ptr ∧ s5.work_ptr = d.work_ptr ∧ s5.work_cap = d.work_cap := by
  rcases hPres with ⟨ha0p, ha0l, hp0, ha1p, ha1l, hp1, hrmp, hrml, hwp, hwc,
    hm0, hi0, hl0, ho0, ha0, hm1, hi1, hl1, ho1, ha1, hnf, hnm, hnpc⟩
  have h43 : ∀ {α} (f : FdCtxState → α),
      (∀ s, f { s with n_free := BitVec.ofNat 32 rm.nFree,
                       n_mapped := BitVec.ofNat 32 (fdNMapped rm),
                       n_pi_const := BitVec.ofNat 32 rm.piConsts.length } = f s) →
      f s4 = f s3 := fun f hf => by rw [hs4Eq]; exact hf s3
  have h32 : ∀ {α} (f : FdCtxState → α),
      (∀ s, f { s with M1 := BitVec.ofNat 32 hdr1.M, I1 := BitVec.ofNat 32 hdr1.I,
                       L1 := BitVec.ofNat 32 hdr1.L, O1 := BitVec.ofNat 32 hdr1.O,
                       A1 := BitVec.ofNat 32 hdr1.A, pos1 := BitVec.ofNat 64 pos1 } = f s) →
      f s3 = f s2 := fun f hf => by rw [hs3Eq]; exact hf s2
  have h21 : ∀ {α} (f : FdCtxState → α),
      (∀ s, f { s with M0 := BitVec.ofNat 32 hdr0.M, I0 := BitVec.ofNat 32 hdr0.I,
                       L0 := BitVec.ofNat 32 hdr0.L, O0 := BitVec.ofNat 32 hdr0.O,
                       A0 := BitVec.ofNat 32 hdr0.A, pos0 := BitVec.ofNat 64 pos0 } = f s) →
      f s2 = f s1 := fun f hf => by rw [hs2Eq]; exact hf s1
  have ha0p' : s5.aig0_ptr = d.aig0_ptr :=
    ha0p.trans ((h43 _ fun _ => rfl).trans ((h32 _ fun _ => rfl).trans
      ((h21 _ fun _ => rfl).trans (by rw [hs1Eq]))))
  have ha0l' : s5.aig0_len = d.aig0_len :=
    ha0l.trans ((h43 _ fun _ => rfl).trans ((h32 _ fun _ => rfl).trans
      ((h21 _ fun _ => rfl).trans (by rw [hs1Eq]))))
  have ha1p' : s5.aig1_ptr = d.aig1_ptr :=
    ha1p.trans ((h43 _ fun _ => rfl).trans ((h32 _ fun _ => rfl).trans
      ((h21 _ fun _ => rfl).trans (by rw [hs1Eq]))))
  have ha1l' : s5.aig1_len = d.aig1_len :=
    ha1l.trans ((h43 _ fun _ => rfl).trans ((h32 _ fun _ => rfl).trans
      ((h21 _ fun _ => rfl).trans (by rw [hs1Eq]))))
  have hrmp' : s5.rmap_ptr = d.rmap_ptr :=
    hrmp.trans ((h43 _ fun _ => rfl).trans ((h32 _ fun _ => rfl).trans
      ((h21 _ fun _ => rfl).trans (by rw [hs1Eq]))))
  have hrml' : s5.rmap_len = d.rmap_len :=
    hrml.trans ((h43 _ fun _ => rfl).trans ((h32 _ fun _ => rfl).trans
      ((h21 _ fun _ => rfl).trans (by rw [hs1Eq]))))
  have hwp' : s5.work_ptr = d.work_ptr :=
    hwp.trans ((h43 _ fun _ => rfl).trans ((h32 _ fun _ => rfl).trans
      ((h21 _ fun _ => rfl).trans (by rw [hs1Eq]))))
  have hwc' : s5.work_cap = d.work_cap :=
    hwc.trans ((h43 _ fun _ => rfl).trans ((h32 _ fun _ => rfl).trans
      ((h21 _ fun _ => rfl).trans (by rw [hs1Eq]))))
  rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, hM0Sum⟩
  rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, hM1Sum⟩
  have hRmWf := parseRMap_wf hRmap
  have hPiCLenLe : rm.piConsts.length ≤ hdr0.I := by
    have h1 := pairwise_lt_len_le_aux (rm.piConsts.map Prod.fst) 0 hdr0.I hRmWf.pi_sorted
      fun x hx => by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        exact ⟨Nat.zero_le _, hRmWf.pi_bd c hc⟩
    simpa [List.length_map] using h1
  rcases fd_aiger_hdr_bds hM0Sum hM0Max with
    ⟨hM0Lt, hI0Lt, hL0Lt, hA0Lt, _, _, _⟩
  rcases fd_aiger_hdr_bds hM1Sum hM1Max with
    ⟨hM1Lt, hI1Lt, hL1Lt, hA1Lt, _, _, _⟩
  have hO0Lt : hdr0.O < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hOBd (by unfold fdCecMaxOutNat; decide)
  have hO1Lt : hdr1.O < 2 ^ 32 := hOEq ▸ hO0Lt
  have hp0Lt : pos0 < 2 ^ 64 := Nat.lt_of_le_of_lt hPos0Le (hA0Len ▸ d.aig0_len.isLt)
  have hp1Lt : pos1 < 2 ^ 64 := Nat.lt_of_le_of_lt hPos1Le (hA1Len ▸ d.aig1_len.isLt)
  have hNFLt : rm.nFree < 2 ^ 32 := by
    have hLe : rm.nFree ≤ hdr1.L := by
      simpa [RMap.nFree, hRmWf.entries_sz] using fd_countFreeBefore_le rm.entries rm.entries.size
    exact Nat.lt_of_le_of_lt hLe hL1Lt
  have hNMLt : fdNMapped rm < 2 ^ 32 := by
    have hLe : fdNMapped rm ≤ hdr1.L := by
      unfold fdNMapped; rw [hRmWf.entries_sz]; exact Nat.sub_le _ _
    exact Nat.lt_of_le_of_lt hLe hL1Lt
  have hNPLt : rm.piConsts.length < 2 ^ 32 := Nat.lt_of_le_of_lt hPiCLenLe hI0Lt
  have hsP0 : s5.pos0.toNat = pos0 := by
    rw [hp0, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hp0Lt
  have hsP1 : s5.pos1.toNat = pos1 := by
    rw [hp1, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hp1Lt
  have hsM0 : s5.M0.toNat = hdr0.M := by
    rw [hm0, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hM0Lt
  have hsI0 : s5.I0.toNat = hdr0.I := by
    rw [hi0, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hI0Lt
  have hsL0 : s5.L0.toNat = hdr0.L := by
    rw [hl0, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hL0Lt
  have hsO0 : s5.O0.toNat = hdr0.O := by
    rw [ho0, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hO0Lt
  have hsA0 : s5.A0.toNat = hdr0.A := by
    rw [ha0, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hA0Lt
  have hsM1 : s5.M1.toNat = hdr1.M := by
    rw [hm1, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hM1Lt
  have hsI1 : s5.I1.toNat = hdr1.I := by
    rw [hi1, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hI1Lt
  have hsL1 : s5.L1.toNat = hdr1.L := by
    rw [hl1, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hL1Lt
  have hsO1 : s5.O1.toNat = hdr1.O := by
    rw [ho1, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hO1Lt
  have hsA1 : s5.A1.toNat = hdr1.A := by
    rw [ha1, hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hA1Lt
  have hsNF : s5.n_free.toNat = rm.nFree := by
    rw [hnf, hs4Eq]; exact Nat.mod_eq_of_lt hNFLt
  have hsNM : s5.n_mapped.toNat = fdNMapped rm := by
    rw [hnm, hs4Eq]; exact Nat.mod_eq_of_lt hNMLt
  have hsNP : s5.n_pi_const.toNat = rm.piConsts.length := by
    rw [hnpc, hs4Eq]; exact Nat.mod_eq_of_lt hNPLt
  have hsPiM : s5.n_pi_m.toNat = hdr0.I + hdr0.L + rm.nFree := by
    rw [hPiM, ← hi0, ← hl0, ← hnf, hsI0, hsL0, hsNF]
  have hsGM : s5.n_gates_m.toNat = hdr0.A + hdr1.A := by
    rw [hGM, ← ha0, ← ha1, hsA0, hsA1]
  have hsOM : s5.n_out_m.toNat =
      (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm) := by
    rw [hOM, ← ho0, ← hnm, hsO0, hsNM]
  refine ⟨⟨⟨pos0, hHdr0⟩, ⟨pos1, hHdr1⟩, hRmap, hIEq, hOEq, hOBd, hsM0, hsI0, hsL0, hsO0, hsA0,
      hsM1, hsI1, hsL1, hsO1, hsA1, hsNF, hsNM, hsNP, hsPiM, hsGM, hsOM, hOBd', hMaxN,
      hCLen, hCBs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by rwa [hsP0], by rwa [hsP1], ha0p', ha1p', hrmp', hwp', hwc'⟩
  · rw [hPL, ← hi0, hsI0]
  · rw [hRL, ← hl1, hsL1]
  · rw [hL0L, ← hl0, hsL0]
  · rw [hO0L, ← ho0, hsO0]
  · rw [hL1L, ← hl1, hsL1]
  · rw [hO1L, ← ho1, hsO1]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, hPtrs⟩⟩
    · rw [ha0l']; exact hA0Len
    · rw [ha1l']; exact hA1Len
    · rw [hrml']; exact hRmLen
    · rw [ha0p']; exact hA0Nz
    · rw [ha1p']; exact hA1Nz
    · rw [ha0p', ha0l']; exact hA0Nw
    · rw [ha1p', ha1l']; exact hA1Nw
    · rw [hrmp', hrml']; exact hRmNw
    · rw [hwp']; exact hWPtrNz
    · rw [hwp']; exact hWAlign
    · rw [hwp', hwc']; exact hNoWrap
    · rw [hwp']; exact hWle
    · rw [hwp', hwc']; exact hCtxLe

private def fdInitAfterScanExpr {L : List Ty → Type} (cxPtr : BitVec 64) : Expr Val L [i64] :=
  Expr.call "fd_setup_layout" (as := [i64]) (bs := [.bool]) (Arg.var cxPtr, PUnit.unit) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.ret (Arg.var cxPtr, PUnit.unit))
      (Expr.ret (Arg.imm 0, PUnit.unit))

private def fdInitAfterHdr0Expr {L : List Ty → Type} (cxPtr : BitVec 64) : Expr Val L [i64] :=
  Expr.call "fd_parse_aig_hdr" (as := [i64, i32]) (bs := [.bool])
    (Arg.var cxPtr, Arg.imm 1, PUnit.unit) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_ (op2 (.add i64) (Arg.var cxPtr) (Arg.imm 140)) fun p =>
        Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.let_ (op2 (.add i64) (Arg.var cxPtr) (Arg.imm 160)) fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld_1 =>
              Expr.let_ (op2 (.cmp .ne i32 .bool (by rfl)) (Arg.var ld) (Arg.var ld_1))
                fun p =>
                Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                  (Expr.let_ (op2 (.add i64) (Arg.var cxPtr) (Arg.imm 148)) fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld =>
                      Expr.let_ (op2 (.add i64) (Arg.var cxPtr) (Arg.imm 168)) fun p =>
                        Expr.load i32 (Arg.var p.fst) fun ld_2 =>
                          Expr.let_ (op2 (.cmp .ne i32 .bool (by rfl)) (Arg.var ld)
                              (Arg.var ld_2)) fun p =>
                            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                              (Expr.let_ (op2 (.add i64) (Arg.var cxPtr) (Arg.imm 148)) fun p =>
                                Expr.load i32 (Arg.var p.fst) fun ld =>
                                  Expr.let_ (op2 (.cmp .ugt i32 .bool (by rfl))
                                      (Arg.var ld) (Arg.imm 65536)) fun p =>
                                    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                                      (Expr.call "fd_scan_rmap" (as := [i64]) (bs := [.bool])
                                        (Arg.var cxPtr, PUnit.unit) fun p =>
                                        Expr.jnz (Arg.var p.fst)
                                          (fdInitAfterScanExpr cxPtr)
                                          (Expr.ret (Arg.imm 0, PUnit.unit))))))
      (Expr.ret (Arg.imm 0, PUnit.unit))

private theorem fd_init_after_scan (Γ : Env)
    (hSetupLayout : Γ.Has "fd_setup_layout" fdSetupLayoutSpec)
    {descPtr cxPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs workPre : List UInt8} {R : Mem 64 → Prop}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {s0 s1 s2 s3 s4 : FdCtxState} {hdr0 hdr1 : AigerHdr} {rm : RMap} {pos0 pos1 : Nat}
    {m4 : Mem 64}
    (hs1Eq : s1 = { s0 with
      aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64
      aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64
      rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len
      work_ptr := d.work_ptr, work_cap := d.work_cap })
    (hs2Eq : s2 = { s1 with
      M0 := BitVec.ofNat 32 hdr0.M, I0 := BitVec.ofNat 32 hdr0.I,
      L0 := BitVec.ofNat 32 hdr0.L, O0 := BitVec.ofNat 32 hdr0.O,
      A0 := BitVec.ofNat 32 hdr0.A, pos0 := BitVec.ofNat 64 pos0 })
    (hs3Eq : s3 = { s2 with
      M1 := BitVec.ofNat 32 hdr1.M, I1 := BitVec.ofNat 32 hdr1.I,
      L1 := BitVec.ofNat 32 hdr1.L, O1 := BitVec.ofNat 32 hdr1.O,
      A1 := BitVec.ofNat 32 hdr1.A, pos1 := BitVec.ofNat 64 pos1 })
    (hs4Eq : s4 = { s3 with
      n_free := BitVec.ofNat 32 rm.nFree,
      n_mapped := BitVec.ofNat 32 (fdNMapped rm),
      n_pi_const := BitVec.ofNat 32 rm.piConsts.length })
    (hHdr0 : parseAigerHdr aig0Bs = some (hdr0, pos0))
    (hHdr1 : parseAigerHdr aig1Bs = some (hdr1, pos1))
    (hPos0Le : pos0 ≤ aig0Bs.length) (hPos1Le : pos1 ≤ aig1Bs.length)
    (hRmap : parseRMap rmapBs hdr0.I hdr0.L hdr1.L = some rm)
    (hFreeMap : rm.nFree + fdNMapped rm = hdr1.L)
    (hIEq : hdr0.I = hdr1.I) (hOEq : hdr0.O = hdr1.O) (hOBd : hdr0.O ≤ fdCecMaxOutNat)
    (_hO0Lt : hdr0.O < 2 ^ 32)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat) (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hA0Nz : d.aig0_ptr ≠ 0#64) (hA1Nz : d.aig1_ptr ≠ 0#64)
    (hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64)
    (hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64)
    (hRmNw : d.rmap_len ≠ 0#64 → d.rmap_ptr ≠ 0#64 ∧ d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64)
    (hWPtrNz : d.work_ptr ≠ 0#64) (hWAlign : d.work_ptr.toNat % 8 = 0)
    (hNoWrap : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64)
    (hWle : d.work_ptr.toNat ≤ cxPtr.toNat)
    (hCtxLe : cxPtr.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat)
    (hCxNz : cxPtr ≠ 0#64) (hPreLen : workPre.length = cxPtr.toNat - d.work_ptr.toNat)
    (hQFail' : ∀ (workBs' : List UInt8) m', workBs'.length = d.work_cap.toNat →
      ((Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs) ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m')
    (hQOk : ∀ (cxPtr : BitVec 64) (s : FdCtxState) (cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : AigerHdr) (rm : RMap) m',
      cxPtr ≠ 0#64 →
      FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
        hdr0 hdr1 rm →
      parseAigerHdr aig0Bs = some (hdr0, s.pos0.toNat) →
      parseAigerHdr aig1Bs = some (hdr1, s.pos1.toNat) →
      s.work_ptr = d.work_ptr → s.work_cap = d.work_cap →
      s.aig0_ptr = d.aig0_ptr → s.aig1_ptr = d.aig1_ptr → s.rmap_ptr = d.rmap_ptr →
      (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
      Q (cxPtr, ()) m')
    (hm4 : (fdCtxMem cxPtr s4 ⋆ bytesMem d.rmap_ptr rmapBs ⋆ Eq ((toPairDesc d).At descPtr) ⋆
      bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.work_ptr workPre ⋆
      region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
        (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) m4) :
    wp Γ Q X (fdInitAfterScanExpr cxPtr) m4 := by
  have hs4_wp : s4.work_ptr = d.work_ptr := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only; rw [hs1Eq]
  have hs4_wc : s4.work_cap = d.work_cap := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only; rw [hs1Eq]
  rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, hM0Sum⟩
  rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, hM1Sum⟩
  rcases fd_aiger_hdr_bds hM0Sum hM0Max with ⟨_, hI0Lt, hL0Lt, hA0Lt, hI0B, hL0B, hA0B⟩
  rcases fd_aiger_hdr_bds hM1Sum hM1Max with ⟨_, _, hL1Lt, hA1Lt, _, hL1B, hA1B⟩
  have hSL0 : s4.L0.toNat ≤ fdAigerMaxMNat := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL0Lt]
  have hSI0 : s4.I0.toNat ≤ fdAigerMaxMNat := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hI0Lt]
  have hSA0 : s4.A0.toNat ≤ fdAigerMaxMNat := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA0Lt]
  have hSL1 : s4.L1.toNat ≤ fdAigerMaxMNat := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL1Lt]
  have hSA1 : s4.A1.toNat ≤ fdAigerMaxMNat := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA1Lt]
  have hNFLeL1 : rm.nFree ≤ hdr1.L := by rw [← hFreeMap]; exact Nat.le_add_right _ _
  have hNMLeL1 : fdNMapped rm ≤ hdr1.L := by rw [← hFreeMap]; exact Nat.le_add_left _ _
  have hSFree : s4.n_free.toNat ≤ s4.L1.toNat := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hNFLeL1 hL1Lt),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL1Lt]
    exact hNFLeL1
  have hSMap : s4.n_mapped.toNat ≤ s4.L1.toNat := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hNMLeL1 hL1Lt),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL1Lt]
    exact hNMLeL1
  have hSOEq : s4.O1 = s4.O0 := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only; simp [hOEq]
  have hO0Lt' : hdr0.O < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hOBd (by unfold fdCecMaxOutNat; decide)
  have hSOBd : s4.O0.toNat ≤ fdCecMaxOutNat := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hO0Lt']
  have hWle' : s4.work_ptr.toNat ≤ cxPtr.toNat := by rwa [hs4_wp]
  have hCtxLe' : cxPtr.toNat + fdCtxBytesNat ≤ s4.work_ptr.toNat + s4.work_cap.toNat := by
    rwa [hs4_wp, hs4_wc]
  have hNoWrap' : s4.work_ptr.toNat + s4.work_cap.toNat < 2 ^ 64 := by rwa [hs4_wp, hs4_wc]
  have hPreLen' : workPre.length = cxPtr.toNat - s4.work_ptr.toNat := by rwa [hs4_wp]
  rw [← hs4_wp, ← hs4_wc] at hm4
  unfold fdInitAfterScanExpr
  apply wp_call_of_spec; apply hSetupLayout
  dsimp only [vals, Arg.val]
  refine ⟨s4, workPre,
    (bytesMem d.rmap_ptr rmapBs ⋆ Eq ((toPairDesc d).At descPtr) ⋆
      bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆ R),
    hWle', hCtxLe', hNoWrap', hPreLen', hSOEq, hSOBd,
    hSI0, hSL0, hSA0, hSL1, hSA1, hSFree, hSMap,
    by framecalc using hm4, ?_⟩
  intro okL s5 cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m5 hOkL hFailL
  rw [wp_jnz]; constructor
  · intro hOk
    dsimp only [Arg.val] at hOk
    obtain ⟨hPiM, hGM, hOM, hOBd', hMaxN, hCLen, hCBs,
      hPL, hRL, hL0L, hO0L, hL1L, hO1L, hm5, hPres, hPtrs⟩ := hOkL hOk
    obtain ⟨hInit, hP0Eq, hP1Eq, ha0p, ha1p, hrmp', hwp', hwc'⟩ :=
      fd_init_ok_of_steps hs1Eq hs2Eq hs3Eq hs4Eq hPres hPtrs hHdr0 hHdr1 hPos0Le hPos1Le
        hRmap hFreeMap hIEq hOEq hOBd hA0Len.symm hA1Len.symm hRmLen.symm hA0Nz hA1Nz hA0Nw
        hA1Nw hRmNw hWPtrNz hWAlign hNoWrap hWle hCtxLe hPiM hGM hOM hOBd' hMaxN hCLen hCBs
        hPL hRL hL0L hO0L hL1L hO1L
    rw [wp_ret]
    exact hQOk cxPtr s5 cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm m5 hCxNz
      hInit hP0Eq hP1Eq hwp' hwc' ha0p ha1p hrmp' (sep_perm (by ac_rfl) hm5)
  · intro hNo
    dsimp only [Arg.val] at hNo
    have hF : okL = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNo; cases hNo
    have hmF := hFailL hF
    rw [hs4_wp, hs4_wc] at hmF
    rw [wp_ret]
    exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen (by framecalc using hmF)

private theorem fd_init_after_hdr0 (Γ : Env)
    (hParseHdr : Γ.Has "fd_parse_aig_hdr" fdParseAigHdrSpec)
    (hScanRmap : Γ.Has "fd_scan_rmap" fdScanRmapSpec)
    (hSetupLayout : Γ.Has "fd_setup_layout" fdSetupLayoutSpec)
    {descPtr cxPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs workPre : List UInt8} {R : Mem 64 → Prop}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {s0 s1 s2 : FdCtxState} {hdr0 : AigerHdr} {pos0 : Nat} {m2 : Mem 64}
    (hs1Eq : s1 = { s0 with
      aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64
      aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64
      rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len
      work_ptr := d.work_ptr, work_cap := d.work_cap })
    (hs2Eq : s2 = { s1 with
      M0 := BitVec.ofNat 32 hdr0.M, I0 := BitVec.ofNat 32 hdr0.I,
      L0 := BitVec.ofNat 32 hdr0.L, O0 := BitVec.ofNat 32 hdr0.O,
      A0 := BitVec.ofNat 32 hdr0.A, pos0 := BitVec.ofNat 64 pos0 })
    (hHdr0 : parseAigerHdr aig0Bs = some (hdr0, pos0))
    (hA0Len : aig0Bs.length = d.aig0_len.toNat) (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hA0Nz : d.aig0_ptr ≠ 0#64) (hA1Nz : d.aig1_ptr ≠ 0#64)
    (hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64)
    (hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64)
    (hRmNw : d.rmap_len ≠ 0#64 → d.rmap_ptr ≠ 0#64 ∧ d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64)
    (hWPtrNz : d.work_ptr ≠ 0#64) (hWAlign : d.work_ptr.toNat % 8 = 0)
    (hNoWrap : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64)
    (hWle : d.work_ptr.toNat ≤ cxPtr.toNat)
    (hCtxLe : cxPtr.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat)
    (hCxNz : cxPtr ≠ 0#64) (hPreLen : workPre.length = cxPtr.toNat - d.work_ptr.toNat)
    (hQFail' : ∀ (workBs' : List UInt8) m', workBs'.length = d.work_cap.toNat →
      ((Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs) ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m')
    (hQOk : ∀ (cxPtr : BitVec 64) (s : FdCtxState) (cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : AigerHdr) (rm : RMap) m',
      cxPtr ≠ 0#64 →
      FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
        hdr0 hdr1 rm →
      parseAigerHdr aig0Bs = some (hdr0, s.pos0.toNat) →
      parseAigerHdr aig1Bs = some (hdr1, s.pos1.toNat) →
      s.work_ptr = d.work_ptr → s.work_cap = d.work_cap →
      s.aig0_ptr = d.aig0_ptr → s.aig1_ptr = d.aig1_ptr → s.rmap_ptr = d.rmap_ptr →
      (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
      Q (cxPtr, ()) m')
    (hm2 : (fdCtxMem cxPtr s2 ⋆ Eq ((toPairDesc d).At descPtr) ⋆
      bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      bytesMem d.work_ptr workPre ⋆
      region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
        (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) m2) :
    wp Γ Q X (fdInitAfterHdr0Expr cxPtr) m2 := by
  have hs2_a1p : s2.aig1_ptr = d.aig1_ptr := by rw [hs2Eq, hs1Eq]
  have hs2_a1l : s2.aig1_len = d.aig1_len := by rw [hs2Eq, hs1Eq]
  rw [← hs2_a1p] at hm2
  have hA1Len' : aig1Bs.length = s2.aig1_len.toNat := by rwa [hs2_a1l]
  have hA1Nw' : s2.aig1_ptr.toNat + s2.aig1_len.toNat < 2 ^ 64 := by rwa [hs2_a1p, hs2_a1l]
  unfold fdInitAfterHdr0Expr
  apply wp_call_of_spec; apply hParseHdr
  dsimp only [vals, Arg.val, fdParseAigHdrSpec, fdParseHdrSpecOf]
  have hb1 : (1 == 0#32) = false := rfl
  refine ⟨s2, aig1Bs,
    (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workPre ⋆
      region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
        (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R),
    by simp only [hb1, Bool.false_eq_true, ↓reduceIte, hA1Len'],
    by simp only [hb1, Bool.false_eq_true, ↓reduceIte, hA1Nw'],
    by simp only [hb1, Bool.false_eq_true, ↓reduceIte]; framecalc using hm2, ?_⟩
  intro ok1 s3 m3 hSpec1 hm3
  simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hSpec1 hm3
  rw [wp_jnz]; constructor
  · intro hOk1
    dsimp only [Arg.val] at hOk1
    rw [hs2_a1p] at hm3
    have hm3At : (Eq ((toFdCtx s3).At cxPtr) ⋆ Eq ((toPairDesc d).At descPtr) ⋆
        bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
        bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workPre ⋆
        region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
          (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) m3 := by
      rw [← fdCtxMem_eq_At]; framecalc using hm3
    clear hm2 hm3
    generalize hkScan :
      (Expr.call "fd_scan_rmap" (as := [i64]) (bs := [.bool])
        (Arg.var cxPtr, PUnit.unit) fun p =>
        Expr.jnz (Arg.var p.fst)
          (fdInitAfterScanExpr cxPtr)
          (Expr.ret (Arg.imm 0, PUnit.unit)) : Expr Val Cont [i64]) = kScan
    sym =>
      fsteps_nogrp
      · ftactic =>
          rw [← fdCtxMem_eq_At] at hm3At
          exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen
            (by framecalc using hm3At)
      · ftactic =>
          rw [← fdCtxMem_eq_At] at hm3At
          exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen
            (by framecalc using hm3At)
      · ftactic =>
          rw [← fdCtxMem_eq_At] at hm3At
          exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen
            (by framecalc using hm3At)
      · tactic =>
          rw [← hkScan]; clear hkScan kScan
          obtain ⟨hdr1, pos1, hHdr1, hs3Eq⟩ := hSpec1 hOk1
          rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, _⟩
          rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, _⟩
          rcases parseAigerHdr_bounds hHdr0 with ⟨hO0Lt, hPos0Le⟩
          rcases parseAigerHdr_bounds hHdr1 with ⟨hO1Lt, hPos1Le⟩
          unfold aigerMaxM at hM0Max hM1Max
          have hs3_I0 : s3.I0 = BitVec.ofNat 32 hdr0.I := by rw [hs3Eq]; dsimp only; rw [hs2Eq]
          have hs3_I1 : s3.I1 = BitVec.ofNat 32 hdr1.I := by rw [hs3Eq]
          have hs3_O0 : s3.O0 = BitVec.ofNat 32 hdr0.O := by rw [hs3Eq]; dsimp only; rw [hs2Eq]
          have hs3_O1 : s3.O1 = BitVec.ofNat 32 hdr1.O := by rw [hs3Eq]
          have hs3_L0 : s3.L0 = BitVec.ofNat 32 hdr0.L := by rw [hs3Eq]; dsimp only; rw [hs2Eq]
          have hs3_L1 : s3.L1 = BitVec.ofNat 32 hdr1.L := by rw [hs3Eq]
          have hs3_rmp : s3.rmap_ptr = d.rmap_ptr := by
            rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only; rw [hs1Eq]
          have hs3_rml : s3.rmap_len = d.rmap_len := by
            rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only; rw [hs1Eq]
          have hIEq : hdr0.I = hdr1.I := by
            have hs : s3.I0 = s3.I1 := ‹s3.I0 = s3.I1›
            rw [hs3_I0, hs3_I1] at hs
            have h := congrArg BitVec.toNat hs
            simpa [Nat.mod_eq_of_lt (by omega : hdr0.I < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : hdr1.I < 2 ^ 32)] using h
          have hOEq : hdr0.O = hdr1.O := by
            have hs : s3.O0 = s3.O1 := ‹s3.O0 = s3.O1›
            rw [hs3_O0, hs3_O1] at hs
            have h := congrArg BitVec.toNat hs
            simpa [Nat.mod_eq_of_lt hO0Lt, Nat.mod_eq_of_lt hO1Lt] using h
          have hOBd : hdr0.O ≤ fdCecMaxOutNat := by
            have hNlt : ¬ BitVec.toNat (65536 : BitVec 32) < s3.O0.toNat := ‹_›
            rw [show (65536 : BitVec 32).toNat = 65536 from rfl] at hNlt
            rw [hs3_O0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hO0Lt] at hNlt
            unfold fdCecMaxOutNat; omega
          rw [← fdCtxMem_eq_At, ← hs3_rmp] at hm3At
          have hRmLen' : s3.rmap_len.toNat = rmapBs.length := by rw [hs3_rml, ← hRmLen]
          have hRmNw' : s3.rmap_len ≠ 0#64 →
              s3.rmap_ptr ≠ 0#64 ∧ s3.rmap_ptr.toNat + s3.rmap_len.toNat < 2 ^ 64 := by
            rwa [hs3_rmp, hs3_rml]
          apply wp_call_of_spec; apply hScanRmap
          dsimp only [vals, Arg.val]
          refine ⟨s3, rmapBs,
            (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.work_ptr workPre ⋆
              region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R),
            hRmLen', hRmNw', by framecalc using hm3At, ?_⟩
          intro okR s4 m4 hSpecR hm4
          rw [wp_jnz]; constructor
          · intro hOkR
            dsimp only [Arg.val] at hOkR
            rw [hs3_rmp] at hm4
            obtain ⟨rm, hRmap, hs4Eq⟩ := hSpecR hOkR
            have hs3_I0N : s3.I0.toNat = hdr0.I := by
              rw [hs3_I0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hs3_L0N : s3.L0.toNat = hdr0.L := by
              rw [hs3_L0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hs3_L1N : s3.L1.toNat = hdr1.L := by
              rw [hs3_L1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hRmap' : parseRMap rmapBs hdr0.I hdr0.L hdr1.L = some rm := by
              simpa [hs3_I0N, hs3_L0N, hs3_L1N] using hRmap
            have hRmWf := parseRMap_wf hRmap'
            have hFreeMap : rm.nFree + fdNMapped rm = hdr1.L := by
              have hLe : rm.nFree ≤ hdr1.L := by
                simpa [RMap.nFree, hRmWf.entries_sz] using
                  fd_countFreeBefore_le rm.entries rm.entries.size
              unfold fdNMapped
              rw [hRmWf.entries_sz]; omega
            exact fd_init_after_scan Γ hSetupLayout hs1Eq hs2Eq hs3Eq hs4Eq
              hHdr0 hHdr1 hPos0Le hPos1Le hRmap' hFreeMap hIEq hOEq hOBd hO0Lt
              hA0Len hA1Len hRmLen hA0Nz hA1Nz hA0Nw hA1Nw hRmNw hWPtrNz hWAlign
              hNoWrap hWle hCtxLe hCxNz hPreLen hQFail' hQOk (by framecalc using hm4)
          · intro _
            rw [hs3_rmp] at hm4
            rw [wp_ret]
            exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen
              (by framecalc using hm4)
  · intro _
    rw [hs2_a1p] at hm3
    rw [wp_ret]
    exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen (by framecalc using hm3)

/-- FrameCalc V2 WP soundness for `fd_init_ctx`. -/
public theorem fd_init_ctx_wp (Γ : Env)
    (hParseHdr : Γ.Has "fd_parse_aig_hdr" fdParseAigHdrSpec)
    (hScanRmap : Γ.Has "fd_scan_rmap" fdScanRmapSpec)
    (hSetupLayout : Γ.Has "fd_setup_layout" fdSetupLayoutSpec) :
    ∀ xs m Q X, fdInitCtxSpec xs m Q X → Func.wp Γ fd_init_ctx_body xs m Q X := by
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hm, hQFail, hQOk⟩
  simp only [cecPairDescMem_eq_At] at hm hQFail hQOk
  have hQFail' : ∀ (workBs' : List UInt8) m', workBs'.length = d.work_cap.toNat →
      ((Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs) ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m' := fun wb m' hl hm' =>
    hQFail wb m' hl (by framecalc using hm')
  sym =>
    fsteps_nogrp
    all_goals try (ftactic => exact hQFail workBs m hWCapLen hm)
    tactic =>
        have hWPtrNz : d.work_ptr ≠ 0#64 := ‹_›
        have hWAlign : d.work_ptr.toNat % 8 = 0 :=
          RegionBytes.bv64_mod8_zero_of_and7 ‹(d.work_ptr &&& 7#64) = 0#64›
        have hWCapGe : fdCtxBytesNat ≤ d.work_cap.toNat := by
          have : ¬ d.work_cap < 200#64 := ‹_›
          rw [BitVec.lt_def, show (200#64 : BitVec 64).toNat = 200 from rfl] at this
          unfold fdCtxBytesNat; omega
        have hNoWrap : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 := by
          have : ¬ d.work_ptr + d.work_cap < d.work_ptr := ‹_›
          rw [BitVec.lt_def, BitVec.toNat_add] at this
          rcases Nat.lt_or_ge (d.work_ptr.toNat + d.work_cap.toNat) (2 ^ 64) with hLt | hBig
          · exact hLt
          · have hLt0 : (d.work_ptr.toNat + d.work_cap.toNat) % 2 ^ 64 < d.work_ptr.toNat := by
              have hCL := d.work_cap.isLt; omega
            exact False.elim (this hLt0)
        have hWEndEq : (d.work_ptr + d.work_cap).toNat = d.work_ptr.toNat + d.work_cap.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt hNoWrap]
        let alignedEnd := (d.work_ptr + d.work_cap) &&& 0xFFFFFFFFFFFFFFF8#64
        have hAlEndLe : alignedEnd.toNat ≤ d.work_ptr.toNat + d.work_cap.toNat := by
          rw [← hWEndEq]; exact RegionBytes.bv64_and_f8_le _
        have hW200 : (d.work_ptr + 200#64).toNat = d.work_ptr.toNat + 200 := by
          rw [BitVec.toNat_add, show (200#64 : BitVec 64).toNat = 200 from rfl,
            Nat.mod_eq_of_lt (by unfold fdCtxBytesNat at hWCapGe; omega)]
        have hAlEndGe : d.work_ptr.toNat + 200 ≤ alignedEnd.toNat := by
          have : ¬ alignedEnd < d.work_ptr + 200#64 := ‹_›
          rw [BitVec.lt_def, hW200] at this; omega
        let cxPtr := alignedEnd - 200#64
        have hCxNat : cxPtr.toNat = alignedEnd.toNat - 200 := by
          dsimp only [cxPtr]; rw [BitVec.toNat_sub]; have := alignedEnd.isLt
          rw [show (200#64 : BitVec 64).toNat = 200 from rfl]; omega
        have hWle : d.work_ptr.toNat ≤ cxPtr.toNat := by omega
        have hCtxLe : cxPtr.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat := by
          unfold fdCtxBytesNat; omega
        have hCxNz : cxPtr ≠ 0#64 := by
          intro hz; apply hWPtrNz; apply BitVec.eq_of_toNat_eq
          have hWz : cxPtr.toNat = 0 := by rw [hz]; rfl
          have : d.work_ptr.toNat = 0 := by omega
          exact BitVec.eq_of_toNat_eq (by simpa using this) |> congrArg BitVec.toNat
        have hA0Nz : d.aig0_ptr ≠ 0#64 := ‹_›
        have hA1Nz : d.aig1_ptr ≠ 0#64 := ‹_›
        have hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64 := by
          have : ¬ d.aig0_ptr + d.aig0_len < d.aig0_ptr := ‹_›
          rw [BitVec.lt_def, BitVec.toNat_add] at this
          rcases Nat.lt_or_ge (d.aig0_ptr.toNat + d.aig0_len.toNat) (2 ^ 64) with hLt | hBig
          · exact hLt
          · have hAL := d.aig0_len.isLt
            exact False.elim (this (by omega : (d.aig0_ptr.toNat + d.aig0_len.toNat) % 2 ^ 64 <
              d.aig0_ptr.toNat))
        have hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64 := by
          have : ¬ d.aig1_ptr + d.aig1_len < d.aig1_ptr := ‹_›
          rw [BitVec.lt_def, BitVec.toNat_add] at this
          rcases Nat.lt_or_ge (d.aig1_ptr.toNat + d.aig1_len.toNat) (2 ^ 64) with hLt | hBig
          · exact hLt
          · have hAL := d.aig1_len.isLt
            exact False.elim (this (by omega : (d.aig1_ptr.toNat + d.aig1_len.toNat) % 2 ^ 64 <
              d.aig1_ptr.toNat))
        refine wp_join_group (ts := [])
          (fun () m0 =>
            (d.rmap_len ≠ 0#64 → d.rmap_ptr ≠ 0#64 ∧ d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64) ∧
            (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
              bytesMem d.work_ptr workBs ⋆ R) m0)
          ?_ ?_
        · rintro _ ⟨⟩ m0 ⟨hRmNw, hm0⟩
          clear hm
          let preLen := cxPtr.toNat - d.work_ptr.toNat
          let workPre := workBs.take preLen
          have hPreLen : workPre.length = cxPtr.toNat - d.work_ptr.toNat := by
            simp [workPre, List.length_take]; omega
          have hPrePlusCtx : preLen + fdCtxBytesNat ≤ workBs.length := by omega
          have hPtrCx : d.work_ptr + BitVec.ofNat 64 preLen = cxPtr :=
            ptr_add_sub_cancel_toNat hWle
          have hPtrTail : cxPtr + BitVec.ofNat 64 fdCtxBytesNat =
              d.work_ptr + BitVec.ofNat 64 preLen + BitVec.ofNat 64 fdCtxBytesNat := by
            rw [hPtrCx]
          rw [bytesMem_split d.work_ptr workBs (off := preLen) (by omega),
            bytesMem_split (d.work_ptr + BitVec.ofNat 64 preLen) (workBs.drop preLen)
              (off := fdCtxBytesNat) (by simp; omega),
            hPtrCx] at hm0
          have hMidLen : ((workBs.drop preLen).take fdCtxBytesNat).length = fdCtxBytesNat := by
            simp [List.length_take]; omega
          have hTailLen : ((workBs.drop preLen).drop fdCtxBytesNat).length =
              d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat) := by
            simp [List.length_drop]; omega
          have hmReg : (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
              bytesMem d.work_ptr workPre ⋆ region cxPtr fdCtxBytesNat ⋆
              region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) m0 := by
            have h1 : ∀ {mSub}, bytesMem cxPtr ((workBs.drop preLen).take fdCtxBytesNat) mSub →
                region cxPtr fdCtxBytesNat mSub := fun hmSub => by
              rw [← hMidLen]
              exact bytesMem_to_region (by rw [hMidLen]; unfold fdCtxBytesNat; omega) hmSub
            have h2 : ∀ {mSub}, bytesMem (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                  ((workBs.drop preLen).drop fdCtxBytesNat) mSub →
                region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                  (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) mSub :=
              fun hmSub => by
                rw [← hTailLen]
                exact bytesMem_to_region (by rw [hTailLen]; omega) hmSub
            have hmSwap : (bytesMem cxPtr ((workBs.drop preLen).take fdCtxBytesNat) ⋆
                bytesMem (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                  ((workBs.drop preLen).drop fdCtxBytesNat) ⋆
                (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                  bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                  bytesMem d.work_ptr workPre ⋆ R)) m0 := by
              framecalc using hm0
            rcases sep_iff.mp hmSwap with ⟨m12, m3, hun12, hd12, hm12, hm3⟩
            rcases sep_iff.mp hm12 with ⟨m1, m2, hun1, hd1, hm1, hm2⟩
            have hmReg' := sep_iff.mpr ⟨m12, m3, hun12, hd12,
              sep_iff.mpr ⟨m1, m2, hun1, hd1, h1 hm1, h2 hm2⟩, hm3⟩
            framecalc using hmReg'
          obtain ⟨s0, hmCx⟩ := region_to_fdCtxMem_frame
            (cx := cxPtr) (m := m0) (by framecalc using hmReg)
          clear hm0 hmReg
          obtain ⟨s1, hs1Eq⟩ : ∃ s1 : FdCtxState, s1 = { s0 with
              aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64
              aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64
              rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len
              work_ptr := d.work_ptr, work_cap := d.work_cap } := ⟨_, rfl⟩
          obtain ⟨Rrest, hRrest⟩ : ∃ Rrest, Rrest =
              (bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workPre ⋆
                region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                  (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) :=
            ⟨_, rfl⟩
          have hmCx3 :
              (Eq ((toFdCtx s0).At cxPtr) ⋆ Eq ((toPairDesc d).At descPtr) ⋆ Rrest) m0 := by
            rw [fdCtxMem_eq_At] at hmCx
            rw [hRrest]; framecalc using hmCx
          clear hmCx
          sym =>
            fsteps_nogrp
            tactic =>
              rename_i m10 hm10
              have hEq1 :
                  ((((((((((toFdCtx s0).set_aig0_ptr d.aig0_ptr).set_aig0_len
                    d.aig0_len).set_pos0 0#64).set_aig1_ptr d.aig1_ptr).set_aig1_len
                      d.aig1_len).set_pos1 0#64).set_rmap_ptr d.rmap_ptr).set_rmap_len
                        d.rmap_len).set_work_ptr d.work_ptr).set_work_cap d.work_cap =
                  toFdCtx s1 := by rw [hs1Eq]; rfl
              rw [hEq1, ← fdCtxMem_eq_At, hRrest] at hm10
              have hm10' : (fdCtxMem cxPtr s1 ⋆ Eq ((toPairDesc d).At descPtr) ⋆
                  bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                  bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workPre ⋆
                  region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                    (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆
                  R) m10 := by
                framecalc using hm10
              clear hm10 hmCx3 hRrest
              apply wp_call_of_spec; apply hParseHdr
              dsimp only [vals, Arg.val, fdParseAigHdrSpec, fdParseHdrSpecOf]
              have hb0 : (0 == 0#32) = true := rfl
              have hs1_a0p : s1.aig0_ptr = d.aig0_ptr := by rw [hs1Eq]
              have hs1_a0l : s1.aig0_len = d.aig0_len := by rw [hs1Eq]
              refine ⟨s1, aig0Bs,
                (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                  bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workPre ⋆
                  region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                    (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R),
                by simp only [hb0, ↓reduceIte, hs1_a0l, hA0Len],
                by simp only [hb0, ↓reduceIte, hs1_a0p, hs1_a0l, hA0Nw],
                by simp only [hb0, ↓reduceIte, hs1_a0p]; framecalc using hm10', ?_⟩
              intro ok0 s2 m2 hSpec0 hm2
              simp only [hb0, ↓reduceIte] at hSpec0 hm2
              rw [hs1_a0p] at hm2
              change (fdCtxMem cxPtr s2 ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ _) m2 at hm2
              rw [wp_jnz]; constructor
              · intro hOk0
                dsimp only [Arg.val] at hOk0
                obtain ⟨hdr0, pos0, hHdr0, hs2Eq⟩ := hSpec0 hOk0
                exact fd_init_after_hdr0 Γ hParseHdr hScanRmap hSetupLayout
                  hs1Eq hs2Eq hHdr0 hA0Len hA1Len hRmLen hA0Nz hA1Nz hA0Nw hA1Nw hRmNw
                  hWPtrNz hWAlign hNoWrap hWle hCtxLe hCxNz hPreLen hQFail' hQOk
                  (by framecalc using hm2)
              · intro _
                rw [wp_ret]
                exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen
                  (by framecalc using hm2)
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic => exact hQFail workBs m hWCapLen hm
            · ftactic => exact hQFail workBs m hWCapLen hm
            · ftactic =>
                have hPtrNz : d.rmap_ptr ≠ 0#64 := ‹_›
                have hNoWrapRm : d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64 := by
                  have : ¬ d.rmap_ptr + d.rmap_len < d.rmap_ptr := ‹_›
                  rw [BitVec.lt_def, BitVec.toNat_add] at this
                  rcases Nat.lt_or_ge (d.rmap_ptr.toNat + d.rmap_len.toNat) (2 ^ 64) with hLt | hBig
                  · exact hLt
                  · have hRL := d.rmap_len.isLt
                    exact False.elim (this (by omega :
                      (d.rmap_ptr.toNat + d.rmap_len.toNat) % 2 ^ 64 < d.rmap_ptr.toNat))
                exact ⟨fun _ => ⟨hPtrNz, hNoWrapRm⟩, hm⟩
            · ftactic => exact ⟨fun hz => absurd ‹d.rmap_len = 0#64› hz, hm⟩

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
