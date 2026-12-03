/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAiger
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for `fd_init_ctx` (`Cec/FrontDoor/Proofs/InitCtx.lean`)

Proves `fd_init_ctx_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

private theorem parseAigerHdr_bounds {bs : List UInt8} {hdr : AigerHdr} {pos : Nat}
    (h : parseAigerHdr bs = some (hdr, pos)) : hdr.O < 2 ^ 32 ∧ pos ≤ bs.length := by
  unfold parseAigerHdr at h
  simp only [bind, Option.bind] at h
  rcases h1 : parseCh bs 0 97 with _ | p1; · simp [h1] at h
  simp only [h1] at h
  rcases h2 : parseCh bs p1 105 with _ | p2; · simp [h2] at h
  simp only [h2] at h
  rcases h3 : parseCh bs p2 103 with _ | p3; · simp [h3] at h
  simp only [h3] at h
  rcases h4 : parseCh bs p3 32 with _ | p4; · simp [h4] at h
  simp only [h4] at h
  rcases h5 : parseDec bs p4 with _ | ⟨m32, p5⟩; · simp [h5] at h
  simp only [h5] at h
  rcases h6 : parseCh bs p5 32 with _ | p6; · simp [h6] at h
  simp only [h6] at h
  rcases h7 : parseDec bs p6 with _ | ⟨i32, p7⟩; · simp [h7] at h
  simp only [h7] at h
  rcases h8 : parseCh bs p7 32 with _ | p8; · simp [h8] at h
  simp only [h8] at h
  rcases h9 : parseDec bs p8 with _ | ⟨l32, p9⟩; · simp [h9] at h
  simp only [h9] at h
  rcases h10 : parseCh bs p9 32 with _ | p10; · simp [h10] at h
  simp only [h10] at h
  rcases h11 : parseDec bs p10 with _ | ⟨o32, p11⟩; · simp [h11] at h
  simp only [h11] at h
  rcases h12 : parseCh bs p11 32 with _ | p12; · simp [h12] at h
  simp only [h12] at h
  rcases h13 : parseDec bs p12 with _ | ⟨a32, p13⟩; · simp [h13] at h
  simp only [h13] at h
  rcases h14 : parseCh bs p13 10 with _ | p14; · simp [h14] at h
  simp only [h14] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨UInt32.toNat_lt _, ?_⟩
    unfold parseCh at h14
    split at h14
    · split at h14
      · simp only [Option.some.injEq] at h14; omega
      · cases h14
    · cases h14
  · cases h

private theorem bv64_and7_eq0_mod8 {x : BitVec 64} (h : (x &&& 7#64) = 0#64) :
    x.toNat % 8 = 0 := by
  have hLsb : ∀ k < 3, x.getLsbD k = false := by
    intro k hk
    have h0 := congrArg (fun v : BitVec 64 => v.getLsbD k) h
    have h7 : (7#64 : BitVec 64).getLsbD k = true := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> decide
    simpa [BitVec.getLsbD_and, h7] using h0
  have hShr : x = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h3 : i < 3
    · have hnd : ¬ 3 ≤ i := by omega
      simp [hnd, hLsb i h3]
    · have hlt : ¬ i < 3 := h3
      have hi' : 3 + (i - 3) = i := by omega
      simp [hlt, hi, hi']
  have hN := congrArg BitVec.toNat hShr
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (2 ^ 3 : Nat) = 8 by decide] at hN
  have hLt : (x.toNat / 8) * 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hLt] at hN
  omega

private theorem bv64_and_f8_le (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFFFF8#64).toNat ≤ x.toNat := by
  have hMask : (x &&& 0xFFFFFFFFFFFFFFF8#64) = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hM : ∀ k < 64, (0xFFFFFFFFFFFFFFF8#64 : BitVec 64).getLsbD k = decide (3 ≤ k) := by
      decide
    rw [hM i hi]
    by_cases h3 : i < 3
    · have hd : decide (3 ≤ i) = false := decide_eq_false (by omega)
      simp [hd, h3]
    · have hd : decide (3 ≤ i) = true := decide_eq_true (by omega)
      have hlt : ¬ i < 3 := h3
      have hi' : 3 + (i - 3) = i := by omega
      simp [hd, hlt, hi, hi']
  rw [hMask]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (2 ^ 3 : Nat) = 8 by decide]
  have hLt : (x.toNat / 8) * 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hLt]
  omega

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
  have hmCx : (fdCtxMem ctxPtr s ⋆ (bytesMem wPtr workPre ⋆
      region (ctxPtr + BitVec.ofNat 64 fdCtxBytesNat)
        (wPtr.toNat + wCap.toNat - (ctxPtr.toNat + fdCtxBytesNat)) ⋆ R)) m := by
    framecalc using hm
  obtain ⟨ctxBs, hCtxLen, hm1⟩ := fdCtxMem_to_bytesMem_frame
    (R := bytesMem wPtr workPre ⋆ region (ctxPtr + BitVec.ofNat 64 fdCtxBytesNat)
      (wPtr.toNat + wCap.toNat - (ctxPtr.toNat + fdCtxBytesNat)) ⋆ R) hmCx
  have hCtxPtr : ctxPtr = wPtr + BitVec.ofNat 64 workPre.length := by
    c0_bv_omega [hWle, hCtxLe, hNoWrap, hPreLen]
  have hm2 : ((bytesMem wPtr workPre ⋆ bytesMem (wPtr + BitVec.ofNat 64 workPre.length) ctxBs) ⋆
      (region (ctxPtr + BitVec.ofNat 64 fdCtxBytesNat)
        (wPtr.toNat + wCap.toNat - (ctxPtr.toNat + fdCtxBytesNat)) ⋆ R)) m := by
    rw [← hCtxPtr]; framecalc using hm1
  rw [← bytesMem_append] at hm2
  have hPreCtxLen : (workPre ++ ctxBs).length = ctxPtr.toNat - wPtr.toNat + fdCtxBytesNat := by
    simp [hPreLen, hCtxLen]
  have hTailPtr : ctxPtr + BitVec.ofNat 64 fdCtxBytesNat =
      wPtr + BitVec.ofNat 64 (workPre ++ ctxBs).length := by
    c0_bv_omega [hWle, hCtxLe, hNoWrap, hPreCtxLen]
  rw [hTailPtr] at hm2
  let tailLen := wPtr.toNat + wCap.toNat - (ctxPtr.toNat + fdCtxBytesNat)
  have hTailLe : tailLen ≤ 2 ^ 64 := by omega
  have hm3 : ((bytesMem wPtr (workPre ++ ctxBs) ⋆
      region (wPtr + BitVec.ofNat 64 (workPre ++ ctxBs).length) tailLen) ⋆ R) m := by
    dsimp only [tailLen]; framecalc using hm2
  rcases sep_iff.mp hm3 with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hm1', hm2'⟩
  obtain ⟨tailBs, hTailLen, hTailMem⟩ := region_to_bytesMem hTailLe hm2'
  have hmL' : bytesMem wPtr ((workPre ++ ctxBs) ++ tailBs) mL := by
    rw [bytesMem_append]
    exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hm1', hTailMem⟩
  exact ⟨(workPre ++ ctxBs) ++ tailBs, by simp [hTailLen]; omega,
    sep_iff.mpr ⟨mL, mR, hunLR, hdLR, hmL', hR⟩⟩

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
  have ha0p' : s5.aig0_ptr = d.aig0_ptr := by rw [ha0p, hs4Eq, hs3Eq, hs2Eq, hs1Eq]
  have ha0l' : s5.aig0_len = d.aig0_len := by rw [ha0l, hs4Eq, hs3Eq, hs2Eq, hs1Eq]
  have ha1p' : s5.aig1_ptr = d.aig1_ptr := by rw [ha1p, hs4Eq, hs3Eq, hs2Eq, hs1Eq]
  have ha1l' : s5.aig1_len = d.aig1_len := by rw [ha1l, hs4Eq, hs3Eq, hs2Eq, hs1Eq]
  have hrmp' : s5.rmap_ptr = d.rmap_ptr := by rw [hrmp, hs4Eq, hs3Eq, hs2Eq, hs1Eq]
  have hrml' : s5.rmap_len = d.rmap_len := by rw [hrml, hs4Eq, hs3Eq, hs2Eq, hs1Eq]
  have hwp' : s5.work_ptr = d.work_ptr := by rw [hwp, hs4Eq, hs3Eq, hs2Eq, hs1Eq]
  have hwc' : s5.work_cap = d.work_cap := by rw [hwc, hs4Eq, hs3Eq, hs2Eq, hs1Eq]
  rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, hM0Sum⟩
  rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, hM1Sum⟩
  have hRmWf := parseRMap_wf hRmap
  have hPiCLenLe : rm.piConsts.length ≤ hdr0.I := by
    have h1 := pairwise_lt_len_le_aux (rm.piConsts.map Prod.fst) 0 hdr0.I hRmWf.pi_sorted
      fun x hx => by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        exact ⟨Nat.zero_le _, hRmWf.pi_bd c hc⟩
    simpa [List.length_map] using h1
  unfold aigerMaxM fdCecMaxOutNat at *
  have hp0Lt : pos0 < 2 ^ 64 := by have := d.aig0_len.isLt; omega
  have hp1Lt : pos1 < 2 ^ 64 := by have := d.aig1_len.isLt; omega
  have hsP0 : s5.pos0.toNat = pos0 := by rw [hp0, hs4Eq, hs3Eq, hs2Eq]; simp
  have hsP1 : s5.pos1.toNat = pos1 := by rw [hp1, hs4Eq, hs3Eq]; simp
  have hsM0 : s5.M0.toNat = hdr0.M := by rw [hm0, hs4Eq, hs3Eq, hs2Eq]; simp
  have hsI0 : s5.I0.toNat = hdr0.I := by rw [hi0, hs4Eq, hs3Eq, hs2Eq]; simp
  have hsL0 : s5.L0.toNat = hdr0.L := by rw [hl0, hs4Eq, hs3Eq, hs2Eq]; simp
  have hsO0 : s5.O0.toNat = hdr0.O := by rw [ho0, hs4Eq, hs3Eq, hs2Eq]; simp
  have hsA0 : s5.A0.toNat = hdr0.A := by rw [ha0, hs4Eq, hs3Eq, hs2Eq]; simp
  have hsM1 : s5.M1.toNat = hdr1.M := by rw [hm1, hs4Eq, hs3Eq]; simp
  have hsI1 : s5.I1.toNat = hdr1.I := by rw [hi1, hs4Eq, hs3Eq]; simp
  have hsL1 : s5.L1.toNat = hdr1.L := by rw [hl1, hs4Eq, hs3Eq]; simp
  have hsO1 : s5.O1.toNat = hdr1.O := by rw [ho1, hs4Eq, hs3Eq]; simp
  have hsA1 : s5.A1.toNat = hdr1.A := by rw [ha1, hs4Eq, hs3Eq]; simp
  have hsNF : s5.n_free.toNat = rm.nFree := by rw [hnf, hs4Eq]; simp
  have hsNM : s5.n_mapped.toNat = fdNMapped rm := by rw [hnm, hs4Eq]; simp
  have hsNP : s5.n_pi_const.toNat = rm.piConsts.length := by rw [hnpc, hs4Eq]; simp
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
    (hO0Lt : hdr0.O < 2 ^ 32)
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
  have hs4_wp : s4.work_ptr = d.work_ptr := by rw [hs4Eq, hs3Eq, hs2Eq, hs1Eq]
  have hs4_wc : s4.work_cap = d.work_cap := by rw [hs4Eq, hs3Eq, hs2Eq, hs1Eq]
  rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, _⟩
  rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, _⟩
  unfold aigerMaxM at hM0Max hM1Max
  have hSL0 : s4.L0.toNat ≤ fdAigerMaxMNat := by
    rw [hs4Eq, hs3Eq, hs2Eq]; simp [BitVec.toNat_ofNat]; unfold fdAigerMaxMNat; omega
  have hSI0 : s4.I0.toNat ≤ fdAigerMaxMNat := by
    rw [hs4Eq, hs3Eq, hs2Eq]; simp [BitVec.toNat_ofNat]; unfold fdAigerMaxMNat; omega
  have hSA0 : s4.A0.toNat ≤ fdAigerMaxMNat := by
    rw [hs4Eq, hs3Eq, hs2Eq]; simp [BitVec.toNat_ofNat]; unfold fdAigerMaxMNat; omega
  have hSL1 : s4.L1.toNat ≤ fdAigerMaxMNat := by
    rw [hs4Eq, hs3Eq]; simp [BitVec.toNat_ofNat]; unfold fdAigerMaxMNat; omega
  have hSA1 : s4.A1.toNat ≤ fdAigerMaxMNat := by
    rw [hs4Eq, hs3Eq]; simp [BitVec.toNat_ofNat]; unfold fdAigerMaxMNat; omega
  have hSFree : s4.n_free.toNat ≤ s4.L1.toNat := by
    rw [hs4Eq, hs3Eq]; simp [BitVec.toNat_ofNat]; omega
  have hSMap : s4.n_mapped.toNat ≤ s4.L1.toNat := by
    rw [hs4Eq, hs3Eq]; simp [BitVec.toNat_ofNat]; omega
  have hSOEq : s4.O1 = s4.O0 := by rw [hs4Eq, hs3Eq, hs2Eq]; simp [hOEq]
  have hSOBd : s4.O0.toNat ≤ fdCecMaxOutNat := by
    rw [hs4Eq, hs3Eq, hs2Eq]; simp [BitVec.toNat_ofNat]; exact hOBd
  have hWle' : s4.work_ptr.toNat ≤ cxPtr.toNat := by rwa [hs4_wp]
  have hCtxLe' : cxPtr.toNat + fdCtxBytesNat ≤ s4.work_ptr.toNat + s4.work_cap.toNat := by
    rwa [hs4_wp, hs4_wc]
  have hNoWrap' : s4.work_ptr.toNat + s4.work_cap.toNat < 2 ^ 64 := by rwa [hs4_wp, hs4_wc]
  have hPreLen' : workPre.length = cxPtr.toNat - s4.work_ptr.toNat := by rwa [hs4_wp]
  rw [← hs4_wp, ← hs4_wc] at hm4
  unfold fdInitAfterScanExpr
  sym =>
    fcall hSetupLayout using hm4
    fsteps_nogrp
    · ftactic =>
        rename_i okL s5 cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m5 hOkL _hFailL
        obtain ⟨hPiM, hGM, hOM, hOBd', hMaxN, hCLen, hCBs,
          hPL, hRL, hL0L, hO0L, hL1L, hO1L, hm5, hPres, hPtrs⟩ := hOkL ‹okL = true›
        obtain ⟨hInit, hP0Eq, hP1Eq, ha0p, ha1p, hrmp', hwp', hwc'⟩ :=
          fd_init_ok_of_steps hs1Eq hs2Eq hs3Eq hs4Eq hPres hPtrs hHdr0 hHdr1 hPos0Le hPos1Le
            hRmap hFreeMap hIEq hOEq hOBd hA0Len.symm hA1Len.symm hRmLen.symm hA0Nz hA1Nz hA0Nw
            hA1Nw hRmNw hWPtrNz hWAlign hNoWrap hWle hCtxLe hPiM hGM hOM hOBd' hMaxN hCLen hCBs
            hPL hRL hL0L hO0L hL1L hO1L
        exact hQOk cxPtr s5 cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm m5 hCxNz
          hInit hP0Eq hP1Eq hwp' hwc' ha0p ha1p hrmp' (by framecalc using hm5)
    · ftactic =>
        rename_i okL _s5 _c _p _r _l0 _o0 _l1 _o1 _m5 _hOkL hFailL
        have hmF := hFailL ‹okL = false›
        rw [hs4_wp, hs4_wc] at hmF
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
  sym =>
    fcall hParseHdr using hm2
    fsteps_nogrp
    · tactic =>
        rename_i ok1 s3 m3 hSpec1
        have hm3At : (Eq ((toFdCtx s3).At cxPtr) ⋆ Eq ((toPairDesc d).At descPtr) ⋆
            bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
            bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workPre ⋆
            region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
              (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) m3 := by
          rw [← fdCtxMem_eq_At, ← hs2_a1p]; framecalc using hm
        clear hm hm2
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
              obtain ⟨hdr1, pos1, hHdr1, hs3Eq⟩ := hSpec1 ‹ok1 = true›
              simp only [show (1 == 0#32) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at hs3Eq
              rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, _⟩
              rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, _⟩
              rcases parseAigerHdr_bounds hHdr0 with ⟨hO0Lt, hPos0Le⟩
              rcases parseAigerHdr_bounds hHdr1 with ⟨hO1Lt, hPos1Le⟩
              unfold aigerMaxM at hM0Max hM1Max
              have hs3_I0 : s3.I0 = BitVec.ofNat 32 hdr0.I := by rw [hs3Eq, hs2Eq]
              have hs3_I1 : s3.I1 = BitVec.ofNat 32 hdr1.I := by rw [hs3Eq]
              have hs3_O0 : s3.O0 = BitVec.ofNat 32 hdr0.O := by rw [hs3Eq, hs2Eq]
              have hs3_O1 : s3.O1 = BitVec.ofNat 32 hdr1.O := by rw [hs3Eq]
              have hs3_L0 : s3.L0 = BitVec.ofNat 32 hdr0.L := by rw [hs3Eq, hs2Eq]
              have hs3_L1 : s3.L1 = BitVec.ofNat 32 hdr1.L := by rw [hs3Eq]
              have hs3_rmp : s3.rmap_ptr = d.rmap_ptr := by rw [hs3Eq, hs2Eq, hs1Eq]
              have hs3_rml : s3.rmap_len = d.rmap_len := by rw [hs3Eq, hs2Eq, hs1Eq]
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
              sym =>
                fcall hScanRmap using hm3At
                fsteps_nogrp
                · tactic =>
                    rename_i okR s4 m4 hSpecR
                    have hm4 : (fdCtxMem cxPtr s4 ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                        Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.work_ptr workPre ⋆
                        region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                          (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆
                        R) m4 := by
                      rw [← hs3_rmp]; framecalc using hm
                    clear hm hm3At
                    obtain ⟨rm, hRmap, hs4Eq⟩ := hSpecR ‹okR = true›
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
                      hNoWrap hWle hCtxLe hCxNz hPreLen hQFail' hQOk hm4
                · ftactic =>
                    rw [hs3_rmp] at hm
                    exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen
                      (by framecalc using hm)
    · ftactic =>
        rw [hs2_a1p] at hm
        exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen (by framecalc using hm)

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
    · ftactic => exact hQFail workBs m hWCapLen hm
    · ftactic => exact hQFail workBs m hWCapLen hm
    · ftactic => exact hQFail workBs m hWCapLen hm
    · ftactic => exact hQFail workBs m hWCapLen hm
    · ftactic => exact hQFail workBs m hWCapLen hm
    · ftactic => exact hQFail workBs m hWCapLen hm
    · ftactic => exact hQFail workBs m hWCapLen hm
    · ftactic => exact hQFail workBs m hWCapLen hm
    · ftactic => exact hQFail workBs m hWCapLen hm
    · tactic =>
        have hWPtrNz : d.work_ptr ≠ 0#64 := ‹_›
        have hWAlign : d.work_ptr.toNat % 8 = 0 := bv64_and7_eq0_mod8 ‹(d.work_ptr &&& 7#64) = 0#64›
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
          rw [← hWEndEq]; exact bv64_and_f8_le _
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
          have hPtrCx : d.work_ptr + BitVec.ofNat 64 preLen = cxPtr := by
            c0_bv_omega [hWle, hCtxLe, hNoWrap]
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
          let s1 : FdCtxState :=
            { s0 with
              aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64
              aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64
              rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len
              work_ptr := d.work_ptr, work_cap := d.work_cap }
          have hs1Eq : s1 = { s0 with
              aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64
              aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64
              rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len
              work_ptr := d.work_ptr, work_cap := d.work_cap } := rfl
          rw [fdCtxMem_eq_At] at hmCx
          sym =>
            fsteps_nogrp
            tactic =>
              rename_i m10 hm10
              have hEq1 :
                  ((((((((((toFdCtx s0).set_aig0_ptr d.aig0_ptr).set_aig0_len
                    d.aig0_len).set_pos0 0#64).set_aig1_ptr d.aig1_ptr).set_aig1_len
                      d.aig1_len).set_pos1 0#64).set_rmap_ptr d.rmap_ptr).set_rmap_len
                        d.rmap_len).set_work_ptr d.work_ptr).set_work_cap d.work_cap =
                  toFdCtx s1 := rfl
              rw [hEq1] at hm10
              have hm10' : (fdCtxMem cxPtr s1 ⋆ Eq ((toPairDesc d).At descPtr) ⋆
                  bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                  bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workPre ⋆
                  region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                    (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆
                  R) m10 := by
                rw [fdCtxMem_eq_At]; framecalc using hm10
              clear hm10
              sym =>
                fcall hParseHdr using hm10'
                fsteps_nogrp
                · tactic =>
                    rename_i ok0 s2 m2 hSpec0
                    have hm2 : (fdCtxMem cxPtr s2 ⋆ Eq ((toPairDesc d).At descPtr) ⋆
                        bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                        bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workPre ⋆
                        region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                          (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆
                        R) m2 := by
                      framecalc using hm
                    clear hm hm10'
                    obtain ⟨hdr0, pos0, hHdr0, hs2Eq⟩ := hSpec0 ‹ok0 = true›
                    simp only [show (0 == 0#32) = true from rfl, ↓reduceIte] at hs2Eq
                    exact fd_init_after_hdr0 Γ hParseHdr hScanRmap hSetupLayout
                      hs1Eq hs2Eq hHdr0 hA0Len hA1Len hRmLen hA0Nz hA1Nz hA0Nw hA1Nw hRmNw
                      hWPtrNz hWAlign hNoWrap hWle hCtxLe hCxNz hPreLen hQFail' hQOk hm2
                · ftactic =>
                    exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen
                      (by framecalc using hm)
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
