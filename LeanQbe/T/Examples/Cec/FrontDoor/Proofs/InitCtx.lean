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
# Header- & Tail-Parametric WP Soundness for `fd*_init_ctx` (`Cec/FrontDoor/Proofs/InitCtx.lean`)

Defines `fdInitCtxBodyOf` (matching both `fd_init_ctx_body` and `fd19_init_ctx_body` by `rfl`),
proves `fd_init_ctx_wp_of`, and instantiates `fd_init_ctx_wp`
(`set_option framecalc.check true`, `<= std3`).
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

public theorem parseAigerHdr_bounds {bs : List UInt8} {hdr : AigerHdr} {pos : Nat}
    (h : parseAigerHdr bs = some (hdr, pos)) : hdr.O < 2 ^ 32 ∧ pos ≤ bs.length := by
  unfold parseAigerHdr at h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, h14, h⟩ := option_bind_eq_some h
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

private theorem fd_init_base_of_steps
    {Hdr : Type} {toHdr : Hdr → AigerHdr}
    {hdrParsed : List UInt8 → Hdr → Nat → Prop}
    {d : CecPairDescState} {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {raw0 raw1 : Hdr} {rm : RMap} {pos0 pos1 : Nat} {cxPtr : BitVec 64}
    {s0 s1 s2 s3 s4 s5 : FdCtxState}
    (hs1Eq : s1 = { s0 with
      aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64
      aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64
      rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len
      work_ptr := d.work_ptr, work_cap := d.work_cap })
    (hs2Eq : s2 = { s1 with
      M0 := BitVec.ofNat 32 (toHdr raw0).M, I0 := BitVec.ofNat 32 (toHdr raw0).I,
      L0 := BitVec.ofNat 32 (toHdr raw0).L, O0 := BitVec.ofNat 32 (toHdr raw0).O,
      A0 := BitVec.ofNat 32 (toHdr raw0).A, pos0 := BitVec.ofNat 64 pos0 })
    (hs3Eq : s3 = { s2 with
      M1 := BitVec.ofNat 32 (toHdr raw1).M, I1 := BitVec.ofNat 32 (toHdr raw1).I,
      L1 := BitVec.ofNat 32 (toHdr raw1).L, O1 := BitVec.ofNat 32 (toHdr raw1).O,
      A1 := BitVec.ofNat 32 (toHdr raw1).A, pos1 := BitVec.ofNat 64 pos1 })
    (hs4Eq : s4 = { s3 with
      n_free := BitVec.ofNat 32 rm.nFree,
      n_mapped := BitVec.ofNat 32 (fdNMapped rm),
      n_pi_const := BitVec.ofNat 32 rm.piConsts.length })
    (hPres : FdSetupPreserves s5 s4) (hPtrs : FdArenaPtrs s5 cxPtr)
    (hHdr0 : hdrParsed aig0Bs raw0 pos0) (hHdr1 : hdrParsed aig1Bs raw1 pos1)
    (hM0Max : (toHdr raw0).M ≤ aigerMaxM)
    (hM0Sum : (toHdr raw0).M = (toHdr raw0).I + (toHdr raw0).L + (toHdr raw0).A)
    (hM1Max : (toHdr raw1).M ≤ aigerMaxM)
    (hM1Sum : (toHdr raw1).M = (toHdr raw1).I + (toHdr raw1).L + (toHdr raw1).A)
    (hPos0Le : pos0 ≤ aig0Bs.length) (hPos1Le : pos1 ≤ aig1Bs.length)
    (hRmap : parseRMap rmapBs (toHdr raw0).I (toHdr raw0).L (toHdr raw1).L = some rm)
    (hIEq : (toHdr raw0).I = (toHdr raw1).I) (hOEq : (toHdr raw0).O = (toHdr raw1).O)
    (hOBd : (toHdr raw0).O ≤ fdCecMaxOutNat)
    (hA0Len : d.aig0_len.toNat = aig0Bs.length)
    (hA1Len : d.aig1_len.toNat = aig1Bs.length)
    (hRmLen : d.rmap_len.toNat = rmapBs.length)
    (hA0Nz : d.aig0_ptr ≠ 0#64) (hA1Nz : d.aig1_ptr ≠ 0#64)
    (hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64)
    (hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64)
    (hRmNw : d.rmap_len ≠ 0#64 →
      d.rmap_ptr ≠ 0#64 ∧ d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64)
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
    FdInitBase s5 cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      (toHdr raw0) (toHdr raw1) rm ∧
    hdrParsed aig0Bs raw0 s5.pos0.toNat ∧
    hdrParsed aig1Bs raw1 s5.pos1.toNat ∧
    s5.aig0_ptr = d.aig0_ptr ∧ s5.aig1_ptr = d.aig1_ptr ∧
    s5.rmap_ptr = d.rmap_ptr ∧ s5.work_ptr = d.work_ptr ∧ s5.work_cap = d.work_cap := by
  let hdr0 := toHdr raw0
  let hdr1 := toHdr raw1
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
  have hRmWf := parseRMap_wf hRmap
  have hPiCLenLe : rm.piConsts.length ≤ hdr0.I := by
    have h1 := pairwise_lt_len_le_aux (rm.piConsts.map Prod.fst) 0 hdr0.I hRmWf.pi_sorted
      fun x hx => by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        exact ⟨Nat.zero_le _, hRmWf.pi_bd c hc⟩
    simpa [List.length_map] using h1
  rcases fd_aiger_hdr_bds hM0Sum hM0Max with ⟨hM0Lt, hI0Lt, hL0Lt, hA0Lt, _, _, _⟩
  rcases fd_aiger_hdr_bds hM1Sum hM1Max with ⟨hM1Lt, hI1Lt, hL1Lt, hA1Lt, _, _, _⟩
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
  refine ⟨⟨⟨hM0Max, hM0Sum⟩, ⟨hM1Max, hM1Sum⟩, hRmap, hIEq, hOEq, hOBd,
      hsM0, hsI0, hsL0, hsO0, hsA0, hsM1, hsI1, hsL1, hsO1, hsA1, hsNF, hsNM, hsNP,
      hsPiM, hsGM, hsOM, hOBd', hMaxN, hCLen, hCBs,
      by rw [hPL, ← hi0, hsI0], by rw [hRL, ← hl1, hsL1], by rw [hL0L, ← hl0, hsL0],
      by rw [hO0L, ← ho0, hsO0], by rw [hL1L, ← hl1, hsL1], by rw [hO1L, ← ho1, hsO1], ?_⟩,
    by rwa [hsP0], by rwa [hsP1], ha0p', ha1p', hrmp', hwp', hwc'⟩
  exact ⟨ha0l' ▸ hA0Len, ha1l' ▸ hA1Len, hrml' ▸ hRmLen, ha0p' ▸ hA0Nz, ha1p' ▸ hA1Nz,
    by rwa [ha0p', ha0l'], by rwa [ha1p', ha1l'], by rwa [hrmp', hrml'],
    hwp' ▸ hWPtrNz, hwp' ▸ hWAlign, by rwa [hwp', hwc'], hwp' ▸ hWle,
    ⟨by rwa [hwp', hwc'], hPtrs⟩⟩

/-- Post-`fd_setup_layout` tail expression builder parameterized explicitly by `V` and `L`. -/
public abbrev FdAfterLayoutFn : Type 1 :=
  ∀ (V : Ty → Type) (L : List Ty → Type), V i64 → Expr V L [i64]

/-- Shared HOAS IR body of `fd_init_ctx` (`v07`) and `fd19_init_ctx` (`v19`). -/
@[expose] public def fdInitCtxBodyOf (parseHdrSym : Sym)
    (afterLayout : FdAfterLayoutFn) : Func [i64] [i64] :=
  fun V L p =>
    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var p.fst) (Arg.imm 0)) fun p1 =>
    Expr.jnz (Arg.var p1.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 48)) fun p2 =>
    Expr.load i64 (Arg.var p2.fst) fun ld =>
    Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 56)) fun p3 =>
    Expr.load i64 (Arg.var p3.fst) fun ld1 =>
    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var ld) (Arg.imm 0)) fun p4 =>
    Expr.jnz (Arg.var p4.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.let_ (op2 (.and i64) (Arg.var ld) (Arg.imm 7)) fun p5 =>
    Expr.let_ (op2 (.cmp .ne i64 .bool rfl) (Arg.var p5.fst) (Arg.imm 0)) fun p6 =>
    Expr.jnz (Arg.var p6.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.let_ (op2 (.cmp .ult i64 .bool rfl) (Arg.var ld1) (Arg.imm 200)) fun p7 =>
    Expr.jnz (Arg.var p7.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.let_ (op2 (.add i64) (Arg.var ld) (Arg.var ld1)) fun p8 =>
    Expr.let_ (op2 (.cmp .ult i64 .bool rfl) (Arg.var p8.fst) (Arg.var ld)) fun p9 =>
    Expr.jnz (Arg.var p9.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.let_ (op2 (.and i64) (Arg.var p8.fst) (Arg.imm 0xFFFFFFFFFFFFFFF8)) fun p10 =>
    Expr.let_ (op2 (.add i64) (Arg.var ld) (Arg.imm 200)) fun p11 =>
    Expr.let_ (op2 (.cmp .ult i64 .bool rfl) (Arg.var p10.fst) (Arg.var p11.fst)) fun p12 =>
    Expr.jnz (Arg.var p12.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.load i64 (Arg.var p.fst) fun ld2 =>
    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var ld2) (Arg.imm 0)) fun p13 =>
    Expr.jnz (Arg.var p13.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 16)) fun p14 =>
    Expr.load i64 (Arg.var p14.fst) fun ld3 =>
    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var ld3) (Arg.imm 0)) fun p15 =>
    Expr.jnz (Arg.var p15.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.load i64 (Arg.var p.fst) fun ld4 =>
    Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 8)) fun p16 =>
    Expr.load i64 (Arg.var p16.fst) fun ld5 =>
    Expr.let_ (op2 (.add i64) (Arg.var ld4) (Arg.var ld5)) fun p17 =>
    Expr.load i64 (Arg.var p.fst) fun ld6 =>
    Expr.let_ (op2 (.cmp .ult i64 .bool rfl) (Arg.var p17.fst) (Arg.var ld6)) fun p18 =>
    Expr.jnz (Arg.var p18.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 16)) fun p19 =>
    Expr.load i64 (Arg.var p19.fst) fun ld7 =>
    Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 24)) fun p20 =>
    Expr.load i64 (Arg.var p20.fst) fun ld8 =>
    Expr.let_ (op2 (.add i64) (Arg.var ld7) (Arg.var ld8)) fun p21 =>
    Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 16)) fun p22 =>
    Expr.load i64 (Arg.var p22.fst) fun ld9 =>
    Expr.let_ (op2 (.cmp .ult i64 .bool rfl) (Arg.var p21.fst) (Arg.var ld9)) fun p23 =>
    Expr.jnz (Arg.var p23.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.let_ (op2 (.sub i64) (Arg.var p10.fst) (Arg.imm 200)) fun cx =>
      Expr.load i64 (Arg.var p.fst) fun ld10 =>
      Expr.store (Arg.var ld10) (Arg.var cx.fst) (
      Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 8)) fun p26 =>
      Expr.load i64 (Arg.var p26.fst) fun ld11 =>
      Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 8)) fun p27 =>
      Expr.store (Arg.var ld11) (Arg.var p27.fst) (
      Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 16)) fun p28 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var p28.fst) (
      Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 16)) fun p29 =>
      Expr.load i64 (Arg.var p29.fst) fun ld12 =>
      Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 24)) fun p30 =>
      Expr.store (Arg.var ld12) (Arg.var p30.fst) (
      Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 24)) fun p31 =>
      Expr.load i64 (Arg.var p31.fst) fun ld13 =>
      Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 32)) fun p32 =>
      Expr.store (Arg.var ld13) (Arg.var p32.fst) (
      Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 40)) fun p33 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var p33.fst) (
      Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 32)) fun p34 =>
      Expr.load i64 (Arg.var p34.fst) fun ld14 =>
      Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 48)) fun p35 =>
      Expr.store (Arg.var ld14) (Arg.var p35.fst) (
      Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 40)) fun p36 =>
      Expr.load i64 (Arg.var p36.fst) fun ld15 =>
      Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 56)) fun p37 =>
      Expr.store (Arg.var ld15) (Arg.var p37.fst) (
      Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 64)) fun p38 =>
      Expr.store (Arg.var ld) (Arg.var p38.fst) (
      Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 72)) fun p39 =>
      Expr.store (Arg.var ld1) (Arg.var p39.fst) (
      Expr.call parseHdrSym (as := [i64, i32]) (bs := [.bool])
        (Arg.var cx.fst, Arg.imm 0, ()) fun ph0 =>
      Expr.jnz (Arg.var ph0.fst)
        (Expr.call parseHdrSym (as := [i64, i32]) (bs := [.bool])
          (Arg.var cx.fst, Arg.imm 1, ()) fun ph1 =>
          Expr.jnz (Arg.var ph1.fst)
            (Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 140)) fun q1 =>
              Expr.load i32 (Arg.var q1.fst) fun i0 =>
              Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 160)) fun q2 =>
              Expr.load i32 (Arg.var q2.fst) fun i1 =>
              Expr.let_ (op2 (.cmp .ne i32 .bool rfl) (Arg.var i0) (Arg.var i1)) fun q3 =>
              Expr.jnz (Arg.var q3.fst) (Expr.ret (Arg.imm 0, ()))
                (Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 148)) fun q4 =>
                  Expr.load i32 (Arg.var q4.fst) fun o0 =>
                  Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 168)) fun q5 =>
                  Expr.load i32 (Arg.var q5.fst) fun o1 =>
                  Expr.let_ (op2 (.cmp .ne i32 .bool rfl) (Arg.var o0) (Arg.var o1)) fun q6 =>
                  Expr.jnz (Arg.var q6.fst) (Expr.ret (Arg.imm 0, ()))
                    (Expr.let_ (op2 (.add i64) (Arg.var cx.fst) (Arg.imm 148)) fun q7 =>
                      Expr.load i32 (Arg.var q7.fst) fun o0' =>
                      Expr.let_ (op2 (.cmp .ugt i32 .bool rfl) (Arg.var o0') (Arg.imm 65536))
                        fun q8 =>
                      Expr.jnz (Arg.var q8.fst) (Expr.ret (Arg.imm 0, ()))
                        (Expr.call "fd_scan_rmap" (as := [i64]) (bs := [.bool])
                          (Arg.var cx.fst, ()) fun qr =>
                          Expr.jnz (Arg.var qr.fst)
                            (Expr.call "fd_setup_layout" (as := [i64]) (bs := [.bool])
                              (Arg.var cx.fst, ()) fun ql =>
                              Expr.jnz (Arg.var ql.fst)
                                (afterLayout V L cx.fst) (Expr.ret (Arg.imm 0, ())))
                            (Expr.ret (Arg.imm 0, ()))))))
            (Expr.ret (Arg.imm 0, ())))
        (Expr.ret (Arg.imm 0, ()))))))))))))) Blocks.nil) fun Js =>
      Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 40)) fun r1 =>
      Expr.load i64 (Arg.var r1.fst) fun rml =>
      Expr.let_ (op2 (.cmp .ne i64 .bool rfl) (Arg.var rml) (Arg.imm 0)) fun r2 =>
      Expr.jnz (Arg.var r2.fst)
        (Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 32)) fun r3 =>
          Expr.load i64 (Arg.var r3.fst) fun rmp =>
          Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var rmp) (Arg.imm 0)) fun r4 =>
          Expr.jnz (Arg.var r4.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 32)) fun r5 =>
              Expr.load i64 (Arg.var r5.fst) fun rmp2 =>
              Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 40)) fun r6 =>
              Expr.load i64 (Arg.var r6.fst) fun rml2 =>
              Expr.let_ (op2 (.add i64) (Arg.var rmp2) (Arg.var rml2)) fun r7 =>
              Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 32)) fun r8 =>
              Expr.load i64 (Arg.var r8.fst) fun rmp3 =>
              Expr.let_ (op2 (.cmp .ult i64 .bool rfl) (Arg.var r7.fst) (Arg.var rmp3))
                fun r9 =>
              Expr.jnz (Arg.var r9.fst)
                (Expr.ret (Arg.imm 0, ())) (Expr.jump Js.fst ())))
        (Expr.jump Js.fst ())))))))))))

private def fdInitAfterScanExpr {L : List Ty → Type}
    (afterLayout : FdAfterLayoutFn)
    (cxPtr : BitVec 64) : Expr Val L [i64] :=
  Expr.call "fd_setup_layout" (as := [i64]) (bs := [.bool]) (Arg.var cxPtr, PUnit.unit) fun p =>
    Expr.jnz (Arg.var p.fst)
      (afterLayout Val L cxPtr)
      (Expr.ret (Arg.imm 0, PUnit.unit))

private def fdInitAfterHdr0Expr {L : List Ty → Type} (parseHdrSym : Sym)
    (afterLayout : FdAfterLayoutFn)
    (cxPtr : BitVec 64) : Expr Val L [i64] :=
  Expr.call parseHdrSym (as := [i64, i32]) (bs := [.bool])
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
                                          (fdInitAfterScanExpr afterLayout cxPtr)
                                          (Expr.ret (Arg.imm 0, PUnit.unit))))))
      (Expr.ret (Arg.imm 0, PUnit.unit))

/-- Post-`fd_setup_layout` obligation passed to `hAfter` in `fd_init_ctx_wp_of`. -/
public abbrev FdAfterLayoutOblig {Hdr : Type} (toHdr : Hdr → AigerHdr)
    (hdrParsed : List UInt8 → Hdr → Nat → Prop)
    (afterLayout : FdAfterLayoutFn)
    (okBranch : BitVec 64 → CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      (Mem 64 → Prop) → Post [i64] → Prop)
    (Γ : Env) : Prop :=
  ∀ (descPtr cxPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (raw0 raw1 : Hdr) (rm : RMap) (s : FdCtxState)
    (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) (m : Mem 64),
    (∀ (workBs' : List UInt8) m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m') →
    okBranch descPtr d aig0Bs aig1Bs rmapBs R Q →
    cxPtr ≠ 0#64 →
    FdInitBase s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 (toHdr raw0) (toHdr raw1) rm →
    hdrParsed aig0Bs raw0 s.pos0.toNat →
    hdrParsed aig1Bs raw1 s.pos1.toNat →
    s.work_ptr = d.work_ptr → s.work_cap = d.work_cap →
    s.aig0_ptr = d.aig0_ptr → s.aig1_ptr = d.aig1_ptr → s.rmap_ptr = d.rmap_ptr →
    (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m →
    wp Γ Q X (afterLayout Val Cont cxPtr) m

private theorem fd_init_after_scan
    {Hdr : Type} {toHdr : Hdr → AigerHdr} {hdrParsed : List UInt8 → Hdr → Nat → Prop}
    {afterLayout : FdAfterLayoutFn}
    {okBranch : BitVec 64 → CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      (Mem 64 → Prop) → Post [i64] → Prop}
    (Γ : Env) (hSetupLayout : Γ.Has "fd_setup_layout" fdSetupLayoutSpec)
    (hHdrProps : ∀ {bs raw pos}, hdrParsed bs raw pos →
      (toHdr raw).M ≤ aigerMaxM ∧
      (toHdr raw).M = (toHdr raw).I + (toHdr raw).L + (toHdr raw).A ∧
      (toHdr raw).O < 2 ^ 32 ∧ pos ≤ bs.length)
    (hAfter : FdAfterLayoutOblig toHdr hdrParsed afterLayout okBranch Γ)
    {descPtr cxPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs workPre : List UInt8} {R : Mem 64 → Prop}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {s0 s1 s2 s3 s4 : FdCtxState} {raw0 raw1 : Hdr} {rm : RMap} {pos0 pos1 : Nat}
    {m4 : Mem 64}
    (hs1Eq : s1 = { s0 with
      aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64
      aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64
      rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len
      work_ptr := d.work_ptr, work_cap := d.work_cap })
    (hs2Eq : s2 = { s1 with
      M0 := BitVec.ofNat 32 (toHdr raw0).M, I0 := BitVec.ofNat 32 (toHdr raw0).I,
      L0 := BitVec.ofNat 32 (toHdr raw0).L, O0 := BitVec.ofNat 32 (toHdr raw0).O,
      A0 := BitVec.ofNat 32 (toHdr raw0).A, pos0 := BitVec.ofNat 64 pos0 })
    (hs3Eq : s3 = { s2 with
      M1 := BitVec.ofNat 32 (toHdr raw1).M, I1 := BitVec.ofNat 32 (toHdr raw1).I,
      L1 := BitVec.ofNat 32 (toHdr raw1).L, O1 := BitVec.ofNat 32 (toHdr raw1).O,
      A1 := BitVec.ofNat 32 (toHdr raw1).A, pos1 := BitVec.ofNat 64 pos1 })
    (hs4Eq : s4 = { s3 with
      n_free := BitVec.ofNat 32 rm.nFree,
      n_mapped := BitVec.ofNat 32 (fdNMapped rm),
      n_pi_const := BitVec.ofNat 32 rm.piConsts.length })
    (hHdr0 : hdrParsed aig0Bs raw0 pos0) (hHdr1 : hdrParsed aig1Bs raw1 pos1)
    (hRmap : parseRMap rmapBs (toHdr raw0).I (toHdr raw0).L (toHdr raw1).L = some rm)
    (hFreeMap : rm.nFree + fdNMapped rm = (toHdr raw1).L)
    (hIEq : (toHdr raw0).I = (toHdr raw1).I) (hOEq : (toHdr raw0).O = (toHdr raw1).O)
    (hOBd : (toHdr raw0).O ≤ fdCecMaxOutNat)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat) (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hA0Nz : d.aig0_ptr ≠ 0#64) (hA1Nz : d.aig1_ptr ≠ 0#64)
    (hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64)
    (hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64)
    (hRmNw : d.rmap_len ≠ 0#64 →
      d.rmap_ptr ≠ 0#64 ∧ d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64)
    (hWPtrNz : d.work_ptr ≠ 0#64) (hWAlign : d.work_ptr.toNat % 8 = 0)
    (hNoWrap : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64)
    (hWle : d.work_ptr.toNat ≤ cxPtr.toNat)
    (hCtxLe : cxPtr.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat)
    (hCxNz : cxPtr ≠ 0#64) (hPreLen : workPre.length = cxPtr.toNat - d.work_ptr.toNat)
    (hQFailOrig : ∀ (workBs' : List UInt8) m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m')
    (hQFail' : ∀ (workBs' : List UInt8) m', workBs'.length = d.work_cap.toNat →
      ((Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs) ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m')
    (hQOk : okBranch descPtr d aig0Bs aig1Bs rmapBs R Q)
    (hm4 : (fdCtxMem cxPtr s4 ⋆ bytesMem d.rmap_ptr rmapBs ⋆ Eq ((toPairDesc d).At descPtr) ⋆
      bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.work_ptr workPre ⋆
      region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
        (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) m4) :
    wp Γ Q X (fdInitAfterScanExpr afterLayout cxPtr) m4 := by
  let hdr0 := toHdr raw0
  let hdr1 := toHdr raw1
  have hs4_wp : s4.work_ptr = d.work_ptr := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only; rw [hs1Eq]
  have hs4_wc : s4.work_cap = d.work_cap := by
    rw [hs4Eq]; dsimp only; rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only; rw [hs1Eq]
  rcases hHdrProps hHdr0 with ⟨hM0Max, hM0Sum, _, hPos0Le⟩
  rcases hHdrProps hHdr1 with ⟨hM1Max, hM1Sum, _, hPos1Le⟩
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
    obtain ⟨hBase, hP0Eq, hP1Eq, ha0p, ha1p, hrmp', hwp', hwc'⟩ :=
      fd_init_base_of_steps hs1Eq hs2Eq hs3Eq hs4Eq hPres hPtrs hHdr0 hHdr1
        hM0Max hM0Sum hM1Max hM1Sum hPos0Le hPos1Le
        hRmap hIEq hOEq hOBd hA0Len.symm hA1Len.symm hRmLen.symm hA0Nz hA1Nz hA0Nw
        hA1Nw hRmNw hWPtrNz hWAlign hNoWrap hWle hCtxLe hPiM hGM hOM hOBd' hMaxN hCLen hCBs
        hPL hRL hL0L hO0L hL1L hO1L
    rw [← cecPairDescMem_eq_At] at hm5
    exact hAfter descPtr cxPtr d aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 raw0 raw1 rm s5 R Q X m5
      hQFailOrig hQOk hCxNz hBase hP0Eq hP1Eq hwp' hwc' ha0p ha1p hrmp'
      (sep_perm (by ac_rfl) hm5)
  · intro hNo
    dsimp only [Arg.val] at hNo
    have hF : okL = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNo; cases hNo
    have hmF := hFailL hF
    rw [hs4_wp, hs4_wc] at hmF
    rw [wp_ret]
    exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen (by framecalc using hmF)

private theorem fd_init_after_hdr0
    {Hdr : Type} {toHdr : Hdr → AigerHdr} {parseHdrSym : Sym}
    {wrapOk : List UInt8 → Hdr → Nat → Prop → Prop}
    {hdrParsed : List UInt8 → Hdr → Nat → Prop}
    {afterLayout : FdAfterLayoutFn}
    {okBranch : BitVec 64 → CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      (Mem 64 → Prop) → Post [i64] → Prop}
    (Γ : Env)
    (hParseHdr : Γ.Has parseHdrSym (fdParseHdrSpecOf toHdr wrapOk))
    (hScanRmap : Γ.Has "fd_scan_rmap" fdScanRmapSpec)
    (hSetupLayout : Γ.Has "fd_setup_layout" fdSetupLayoutSpec)
    (hWrap : ∀ {bs raw pos tail}, wrapOk bs raw pos tail → hdrParsed bs raw pos ∧ tail)
    (hHdrProps : ∀ {bs raw pos}, hdrParsed bs raw pos →
      (toHdr raw).M ≤ aigerMaxM ∧
      (toHdr raw).M = (toHdr raw).I + (toHdr raw).L + (toHdr raw).A ∧
      (toHdr raw).O < 2 ^ 32 ∧ pos ≤ bs.length)
    (hAfter : FdAfterLayoutOblig toHdr hdrParsed afterLayout okBranch Γ)
    {descPtr cxPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs workPre : List UInt8} {R : Mem 64 → Prop}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {s0 s1 s2 : FdCtxState} {raw0 : Hdr} {pos0 : Nat} {m2 : Mem 64}
    (hs1Eq : s1 = { s0 with
      aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64
      aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64
      rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len
      work_ptr := d.work_ptr, work_cap := d.work_cap })
    (hs2Eq : s2 = { s1 with
      M0 := BitVec.ofNat 32 (toHdr raw0).M, I0 := BitVec.ofNat 32 (toHdr raw0).I,
      L0 := BitVec.ofNat 32 (toHdr raw0).L, O0 := BitVec.ofNat 32 (toHdr raw0).O,
      A0 := BitVec.ofNat 32 (toHdr raw0).A, pos0 := BitVec.ofNat 64 pos0 })
    (hHdr0 : hdrParsed aig0Bs raw0 pos0)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat) (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hA0Nz : d.aig0_ptr ≠ 0#64) (hA1Nz : d.aig1_ptr ≠ 0#64)
    (hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64)
    (hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64)
    (hRmNw : d.rmap_len ≠ 0#64 →
      d.rmap_ptr ≠ 0#64 ∧ d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64)
    (hWPtrNz : d.work_ptr ≠ 0#64) (hWAlign : d.work_ptr.toNat % 8 = 0)
    (hNoWrap : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64)
    (hWle : d.work_ptr.toNat ≤ cxPtr.toNat)
    (hCtxLe : cxPtr.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat)
    (hCxNz : cxPtr ≠ 0#64) (hPreLen : workPre.length = cxPtr.toNat - d.work_ptr.toNat)
    (hQFailOrig : ∀ (workBs' : List UInt8) m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m')
    (hQFail' : ∀ (workBs' : List UInt8) m', workBs'.length = d.work_cap.toNat →
      ((Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs) ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m')
    (hQOk : okBranch descPtr d aig0Bs aig1Bs rmapBs R Q)
    (hm2 : (fdCtxMem cxPtr s2 ⋆ Eq ((toPairDesc d).At descPtr) ⋆
      bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      bytesMem d.work_ptr workPre ⋆
      region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
        (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) m2) :
    wp Γ Q X (fdInitAfterHdr0Expr parseHdrSym afterLayout cxPtr) m2 := by
  have hs2_a1p : s2.aig1_ptr = d.aig1_ptr := by rw [hs2Eq, hs1Eq]
  have hs2_a1l : s2.aig1_len = d.aig1_len := by rw [hs2Eq, hs1Eq]
  rw [← hs2_a1p] at hm2
  have hA1Len' : aig1Bs.length = s2.aig1_len.toNat := by rwa [hs2_a1l]
  have hA1Nw' : s2.aig1_ptr.toNat + s2.aig1_len.toNat < 2 ^ 64 := by rwa [hs2_a1p, hs2_a1l]
  unfold fdInitAfterHdr0Expr
  apply wp_call_of_spec; apply hParseHdr
  dsimp only [vals, Arg.val, fdParseHdrSpecOf]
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
          (fdInitAfterScanExpr afterLayout cxPtr)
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
          obtain ⟨raw1, pos1, hWrap1⟩ := hSpec1 hOk1
          obtain ⟨hHdr1, hs3Eq⟩ := hWrap hWrap1
          rcases hHdrProps hHdr0 with ⟨hM0Max, hM0Sum, hO0Lt, _⟩
          rcases hHdrProps hHdr1 with ⟨hM1Max, hM1Sum, hO1Lt, _⟩
          unfold aigerMaxM at hM0Max hM1Max
          have hs3_I0 : s3.I0 = BitVec.ofNat 32 (toHdr raw0).I := by
            rw [hs3Eq]; dsimp only; rw [hs2Eq]
          have hs3_I1 : s3.I1 = BitVec.ofNat 32 (toHdr raw1).I := by rw [hs3Eq]
          have hs3_O0 : s3.O0 = BitVec.ofNat 32 (toHdr raw0).O := by
            rw [hs3Eq]; dsimp only; rw [hs2Eq]
          have hs3_O1 : s3.O1 = BitVec.ofNat 32 (toHdr raw1).O := by rw [hs3Eq]
          have hs3_L0 : s3.L0 = BitVec.ofNat 32 (toHdr raw0).L := by
            rw [hs3Eq]; dsimp only; rw [hs2Eq]
          have hs3_L1 : s3.L1 = BitVec.ofNat 32 (toHdr raw1).L := by rw [hs3Eq]
          have hs3_rmp : s3.rmap_ptr = d.rmap_ptr := by
            rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only; rw [hs1Eq]
          have hs3_rml : s3.rmap_len = d.rmap_len := by
            rw [hs3Eq]; dsimp only; rw [hs2Eq]; dsimp only; rw [hs1Eq]
          have hIEq : (toHdr raw0).I = (toHdr raw1).I := by
            have hs : s3.I0 = s3.I1 := ‹s3.I0 = s3.I1›
            rw [hs3_I0, hs3_I1] at hs
            have h := congrArg BitVec.toNat hs
            simpa [Nat.mod_eq_of_lt (by omega : (toHdr raw0).I < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : (toHdr raw1).I < 2 ^ 32)] using h
          have hOEq : (toHdr raw0).O = (toHdr raw1).O := by
            have hs : s3.O0 = s3.O1 := ‹s3.O0 = s3.O1›
            rw [hs3_O0, hs3_O1] at hs
            have h := congrArg BitVec.toNat hs
            simpa [Nat.mod_eq_of_lt hO0Lt, Nat.mod_eq_of_lt hO1Lt] using h
          have hOBd : (toHdr raw0).O ≤ fdCecMaxOutNat := by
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
            have hs3_I0N : s3.I0.toNat = (toHdr raw0).I := by
              rw [hs3_I0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hs3_L0N : s3.L0.toNat = (toHdr raw0).L := by
              rw [hs3_L0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hs3_L1N : s3.L1.toNat = (toHdr raw1).L := by
              rw [hs3_L1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hRmap' : parseRMap rmapBs (toHdr raw0).I (toHdr raw0).L (toHdr raw1).L = some rm :=
              by simpa [hs3_I0N, hs3_L0N, hs3_L1N] using hRmap
            have hRmWf := parseRMap_wf hRmap'
            have hFreeMap : rm.nFree + fdNMapped rm = (toHdr raw1).L := by
              have hLe : rm.nFree ≤ (toHdr raw1).L := by
                simpa [RMap.nFree, hRmWf.entries_sz] using
                  fd_countFreeBefore_le rm.entries rm.entries.size
              unfold fdNMapped
              rw [hRmWf.entries_sz]; omega
            exact fd_init_after_scan (raw0 := raw0) (raw1 := raw1)
              Γ hSetupLayout (fun h => hHdrProps h) hAfter
              hs1Eq hs2Eq hs3Eq hs4Eq hHdr0 hHdr1 hRmap' hFreeMap hIEq hOEq hOBd
              hA0Len hA1Len hRmLen hA0Nz hA1Nz hA0Nw hA1Nw hRmNw hWPtrNz hWAlign
              hNoWrap hWle hCtxLe hCxNz hPreLen hQFailOrig hQFail' hQOk
              (by framecalc using hm4)
          · intro _
            rw [hs3_rmp] at hm4
            rw [wp_ret]
            exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen
              (by framecalc using hm4)
  · intro _
    rw [hs2_a1p] at hm3
    rw [wp_ret]
    exact fd_init_fail_tail hQFail' hWle hCtxLe hNoWrap hPreLen (by framecalc using hm3)

/-- Header- & tail-parametric FrameCalc V2 WP soundness for `fdInitCtxBodyOf`. -/
public theorem fd_init_ctx_wp_of
    {Hdr : Type} (toHdr : Hdr → AigerHdr) (parseHdrSym : Sym)
    (wrapOk : List UInt8 → Hdr → Nat → Prop → Prop)
    (hdrParsed : List UInt8 → Hdr → Nat → Prop)
    (afterLayout : FdAfterLayoutFn)
    (okBranch : BitVec 64 → CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      (Mem 64 → Prop) → Post [i64] → Prop)
    (hWrap : ∀ {bs raw pos tail}, wrapOk bs raw pos tail → hdrParsed bs raw pos ∧ tail)
    (hHdrProps : ∀ {bs raw pos}, hdrParsed bs raw pos →
      (toHdr raw).M ≤ aigerMaxM ∧
      (toHdr raw).M = (toHdr raw).I + (toHdr raw).L + (toHdr raw).A ∧
      (toHdr raw).O < 2 ^ 32 ∧ pos ≤ bs.length)
    (Γ : Env)
    (hParseHdr : Γ.Has parseHdrSym (fdParseHdrSpecOf toHdr wrapOk))
    (hScanRmap : Γ.Has "fd_scan_rmap" fdScanRmapSpec)
    (hSetupLayout : Γ.Has "fd_setup_layout" fdSetupLayoutSpec)
    (hAfter : FdAfterLayoutOblig toHdr hdrParsed afterLayout okBranch Γ) :
    ∀ xs m Q X, fdInitCtxSpecOf okBranch xs m Q X →
      Func.wp Γ (fdInitCtxBodyOf parseHdrSym afterLayout) xs m Q X := by
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hm, hQFail, hQOk⟩
  have hQFailOrig := hQFail
  simp only [cecPairDescMem_eq_At] at hm hQFail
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
      have hNoWrap : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 :=
        RegionBytes.bv64_no_wrap_of_not_lt ‹_›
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
        change d.work_ptr.toNat = 0; omega
      have hA0Nz : d.aig0_ptr ≠ 0#64 := ‹_›
      have hA1Nz : d.aig1_ptr ≠ 0#64 := ‹_›
      have hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64 :=
        RegionBytes.bv64_no_wrap_of_not_lt ‹_›
      have hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64 :=
        RegionBytes.bv64_no_wrap_of_not_lt ‹_›
      refine wp_join_group (ts := [])
        (fun () m0 =>
          (d.rmap_len ≠ 0#64 →
            d.rmap_ptr ≠ 0#64 ∧ d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64) ∧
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
        have hPostLen : (workBs.drop (preLen + fdCtxBytesNat)).length =
            d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat) := by
          simp [preLen, hWCapLen]; omega
        have hmCarve := bytesMem_carve_region_frame (wPtr := d.work_ptr) (cx := cxPtr)
          (workBs := workBs) (sz := fdCtxBytesNat) (m := m0)
          (R := Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)
          hWle (by omega) (by omega) (by framecalc using hm0)
        have hmTailReg : (region cxPtr fdCtxBytesNat ⋆
            (bytesMem d.work_ptr workPre ⋆
            region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
              (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆
            Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m0 := by
          have hmSwap : (bytesMem (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
              (workBs.drop (preLen + fdCtxBytesNat)) ⋆
              (region cxPtr fdCtxBytesNat ⋆ bytesMem d.work_ptr workPre ⋆
              Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m0 := by
            framecalc using hmCarve
          have hmR : (region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                (d.work_ptr.toNat + d.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆
              (region cxPtr fdCtxBytesNat ⋆ bytesMem d.work_ptr workPre ⋆
              Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m0 :=
            sep_mono (fun _ h => bytesMem_to_region_len hPostLen (by omega) h) hmSwap
          framecalc using hmR
        obtain ⟨s0, hmCx⟩ := region_to_fdCtxMem_frame hmTailReg
        clear hm0 hmCarve hmTailReg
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
            dsimp only [vals, Arg.val, fdParseHdrSpecOf]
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
              obtain ⟨raw0, pos0, hWrap0⟩ := hSpec0 hOk0
              obtain ⟨hHdr0, hs2Eq⟩ := hWrap hWrap0
              exact fd_init_after_hdr0 Γ hParseHdr hScanRmap hSetupLayout
                (fun h => hWrap h) (fun h => hHdrProps h) hAfter
                hs1Eq hs2Eq hHdr0 hA0Len hA1Len hRmLen hA0Nz hA1Nz hA0Nw hA1Nw hRmNw
                hWPtrNz hWAlign hNoWrap hWle hCtxLe hCxNz hPreLen hQFailOrig hQFail' hQOk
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
              exact ⟨fun _ => ⟨‹_›, RegionBytes.bv64_no_wrap_of_not_lt ‹_›⟩, hm⟩
          · ftactic => exact ⟨fun hz => absurd ‹d.rmap_len = 0#64› hz, hm⟩

/-- FrameCalc V2 WP soundness for `fd_init_ctx`. -/
public theorem fd_init_ctx_wp (Γ : Env)
    (hParseHdr : Γ.Has "fd_parse_aig_hdr" fdParseAigHdrSpec)
    (hScanRmap : Γ.Has "fd_scan_rmap" fdScanRmapSpec)
    (hSetupLayout : Γ.Has "fd_setup_layout" fdSetupLayoutSpec) :
    ∀ xs m Q X, fdInitCtxSpec xs m Q X → Func.wp Γ fd_init_ctx_body xs m Q X :=
  fd_init_ctx_wp_of (fun h : AigerHdr => h) "fd_parse_aig_hdr"
    (fun bs hdr pos tail => parseAigerHdr bs = some (hdr, pos) ∧ tail)
    (fun bs hdr pos => parseAigerHdr bs = some (hdr, pos))
    (fun _ _ cx => Expr.ret (Arg.var cx, ()))
    _ (fun h => h)
    (fun h => ⟨(parseAigerHdr_props h).1, (parseAigerHdr_props h).2,
      (parseAigerHdr_bounds h).1, (parseAigerHdr_bounds h).2⟩)
    Γ hParseHdr hScanRmap hSetupLayout
    (fun _ cxPtr _ _ _ _ cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm s _ _ _ m _
        hQOk hCxNz hBase hH0 hH1 hWp hWc hA0p hA1p hRmp hm => by
      rw [wp_ret]
      exact hQOk cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm m hCxNz
        ⟨⟨_, hH0⟩, ⟨_, hH1⟩, hBase.2.2⟩ hH0 hH1 hWp hWc hA0p hA1p hRmp hm)

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
