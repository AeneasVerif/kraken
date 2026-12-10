import P384.PointAddProceed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.OrdInstrRules
open P384.AvxRules
open P384.PointCommon
open P384.PointDouble
open P384.PointAddAffine
open P384.PointAddProceed

namespace P384.PointAdd

local macro "reg64_rw" : tactic =>
  `(tactic| repeat (first | rw [get64_set64_self] | rw [get64_set64_ne _ (by decide)]))

local macro "xmm_rw" : tactic =>
  `(tactic| repeat (first | rw [get_xmm_setLegacy_self] | rw [get_xmm_setLegacy_ne _ (by decide)]))

private theorem mask128_or_mask128 (b1 b2 : Bool) :
    ((if b2 then BitVec.allOnes 128 else 0#128) ||| (if b1 then BitVec.allOnes 128 else 0#128)) =
    if (b1 || b2) then BitVec.allOnes 128 else 0#128 := by
  cases b1 <;> cases b2 <;> decide

private theorem take64_mask128 (b : Bool) :
    (if b then BitVec.allOnes 128 else 0#128).take 64 =
    if b then BitVec.allOnes 64 else 0#64 := by
  cases b <;> decide

private theorem or64_mask64_eq_zero_iff (v : BitVec 64) (b : Bool) :
    ((v ||| (if b then BitVec.allOnes 64 else 0#64)) == 0#64) =
    decide (v = 0#64 ∧ b = false) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero, and_true]
    apply Bool.eq_iff_iff.mpr; simp
  · simp only [↓reduceIte, BitVec.or_allOnes, Bool.true_eq_false, and_false, decide_false]
    decide

private theorem and64_self_eq_zero_iff (v : BitVec 64) :
    ((v &&& v) == 0#64) = decide (v = 0#64) := by
  rw [BitVec.and_self]
  apply Bool.eq_iff_iff.mpr; simp

private theorem step_or_r14 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.or (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {v14 vsrc : BitVec 64} {post : @Post MachineState}
    (h14 : s.regs.get64 .r14 = v14) (hsrc : s.regs.get64 src = vsrc)
    (hk : ∀ (g : Reg64s) (st : StatusFlags),
      g.get64 .r14 = v14 ||| vsrc →
      (∀ r : Reg64, r ≠ .r14 → g.get64 r = s.regs.get64 r) →
      g.rsp = s.regs.rsp →
      st.zf = ((v14 ||| vsrc) == 0#64) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_or_rr hd fun st hzf => ?_
  rw [h14, hsrc] at hzf ⊢
  exact hk _ st (get64_set64_self _ _ _) (fun r hr => get64_set64_ne _ hr.symm _) rfl hzf

private theorem owned624_add8_eq (sp : BitVec 64) :
    let sp_b := sp - 1016#64
    let sp_d := sp - 392#64
    Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d - 8#64) =
      Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
      Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
      Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) := by
  dsimp only
  generalize hsp_b : sp - 1016#64 = sp_b
  generalize hsp_d : sp - 392#64 = sp_d
  have hmerge : Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d - 8#64) = Owned 632 (sp_b - 8#64) := by
    have h := Owned.split 624 8 (sp_b - 8#64) (by omega)
    rw [show (sp_b - 8#64) + BitVec.ofNat 64 624 = sp_d - 8#64 by rw [← hsp_b, ← hsp_d]; bv_omega] at h
    exact h.symm
  have h0 : Owned 632 (sp_b - 8#64) = Owned 8 (sp_b - 8#64) ⋆ Owned 624 sp_b := by
    have h := Owned.split 8 624 (sp_b - 8#64) (by omega)
    rwa [show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.sub_add_cancel] at h
  have hs (m n : Nat) (hm : m = 48 + n) (hn : 48 + n ≤ 2 ^ 64) (a : BitVec 64) :
      Owned m a = Owned 48 a ⋆ Owned n (a + 48#64) := hm ▸ Owned.split 48 n a hn
  rw [hmerge, h0,
      hs 624 576 rfl (by omega) sp_b,
      hs 576 528 rfl (by omega) (sp_b + 48#64),  show sp_b + 48#64  + 48#64 = sp_b + 96#64  by rw [BitVec.add_assoc]; rfl,
      hs 528 480 rfl (by omega) (sp_b + 96#64),  show sp_b + 96#64  + 48#64 = sp_b + 144#64 by rw [BitVec.add_assoc]; rfl,
      hs 480 432 rfl (by omega) (sp_b + 144#64), show sp_b + 144#64 + 48#64 = sp_b + 192#64 by rw [BitVec.add_assoc]; rfl,
      hs 432 384 rfl (by omega) (sp_b + 192#64), show sp_b + 192#64 + 48#64 = sp_b + 240#64 by rw [BitVec.add_assoc]; rfl,
      hs 384 336 rfl (by omega) (sp_b + 240#64), show sp_b + 240#64 + 48#64 = sp_b + 288#64 by rw [BitVec.add_assoc]; rfl,
      hs 336 288 rfl (by omega) (sp_b + 288#64), show sp_b + 288#64 + 48#64 = sp_b + 336#64 by rw [BitVec.add_assoc]; rfl,
      hs 288 240 rfl (by omega) (sp_b + 336#64), show sp_b + 336#64 + 48#64 = sp_b + 384#64 by rw [BitVec.add_assoc]; rfl,
      hs 240 192 rfl (by omega) (sp_b + 384#64), show sp_b + 384#64 + 48#64 = sp_b + 432#64 by rw [BitVec.add_assoc]; rfl,
      hs 192 144 rfl (by omega) (sp_b + 432#64), show sp_b + 432#64 + 48#64 = sp_b + 480#64 by rw [BitVec.add_assoc]; rfl,
      hs 144 96  rfl (by omega) (sp_b + 480#64), show sp_b + 480#64 + 48#64 = sp_b + 528#64 by rw [BitVec.add_assoc]; rfl,
      hs 96  48  rfl (by omega) (sp_b + 528#64), show sp_b + 528#64 + 48#64 = sp_b + 576#64 by rw [BitVec.add_assoc]; rfl]
  ac_rfl

set_option maxHeartbeats 600000 in
theorem point_add_core {L : Labels} {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k k_dbl : Nat}
    {v : FieldVariant} {lp : PointAddLabels} {ld0 ld1 ld3 : Label} {lpoly llone ra : Int64}
    (hk     : (prog.drop k).take (pointAddProg v lp).length = pointAddProg v lp)
    (hk_dbl : (prog.drop k_dbl).take (pointDoubleProg v ld0 ld1 lp.dblShort ld3).length = pointDoubleProg v ld0 ld1 lp.dblShort ld3)
    (ops    : FieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    {t : MachineData} {raw1 raw2 old : RawJacobianPoint} {P Q : JacobianPoint}
    {P_io R_in1 R_in2 R_out : DataMem → Prop}
    (hrep1 : JacobianRep raw1 P) (hrep2 : JacobianRep raw2 Q)
    (haligned : EntryAligned t) (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 1024 t.regs.rsp.toBitVec ⋆ (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io)))
    (hp_in1 : ∀ m0, P_io m0 → m0 =⋆ JacAt t.regs.rsi.toBitVec raw1 ⋆ R_in1)
    (hp_in2 : ∀ m0, P_io m0 → m0 =⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R_in2)
    (hp_out : ∀ m0, P_io m0 → m0 =⋆ JacAt t.regs.rdi.toBitVec old ⋆ R_out)
    (hl_proc : L.label? lp.proceed  = prog.toExecutable.labels.label? lp.proceed  := by rfl)
    (hl_dbl  : L.label? lp.double   = prog.toExecutable.labels.label? lp.double   := by rfl)
    (hl_done : L.label? lp.done     = prog.toExecutable.labels.label? lp.done     := by rfl)
    (hl_dsh  : L.label? lp.dblShort = prog.toExecutable.labels.label? lp.dblShort := by rfl) :
    Eventually (step1 prog.toExecutable L)
      (fun st =>
        st.pc = ra ∧
        ∃ res : RawJacobianPoint,
          JacobianRep res (P + Q) ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t st.data ∧
          st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            (Reserve 1024 t.regs.rsp.toBitVec ⋆
              (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
                JacAt t.regs.rdi.toBitVec res ⋆ R_out)))
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  let sp := t.regs.rsp.toBitVec
  let sp_b := sp - 1016#64
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  have hX1c : raw1.X.Canonical := hrep1.1
  have hY1c : raw1.Y.Canonical := hrep1.2.1
  have hZ1c : raw1.Z.Canonical := hrep1.2.2.1
  have hX2c : raw2.X.Canonical := hrep2.1
  have hY2c : raw2.Y.Canonical := hrep2.2.1
  have hZ2c : raw2.Z.Canonical := hrep2.2.2.1
  have hstep := pointAddProg_get hk
  have hl_proc' : L.label? lp.proceed = some (prog.toExecutable.addrOf (k + 158)) :=
    hl_proc.trans (Kraken.label?_of_getElem? (hstep 158 (by omega)))
  have hl_dbl' : L.label? lp.double = some (prog.toExecutable.addrOf (k + 152)) :=
    hl_dbl.trans (Kraken.label?_of_getElem? (hstep 152 (by omega)))
  have hl_done' : L.label? lp.done = some (prog.toExecutable.addrOf (k + 344)) :=
    hl_done.trans (Kraken.label?_of_getElem? (hstep 344 (by omega)))
  have hl_dsh' : L.label? lp.dblShort = some (prog.toExecutable.addrOf (k_dbl + 9)) :=
    hl_dsh.trans (Kraken.label?_of_getElem? (pointDoubleProg_get hk_dbl 9 (by omega)))
  have halign_b : sp_b.toNat % 16 = 0 := aligned16_of_sub (n := 1016) haligned (by decide) (by decide)
  rw [reserve1024_eq sp] at hmem
  rw [show k = k + 0 from rfl]
  refine step_label (hstep 0 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_fragment_slice
    (sub := push6CalleeSavedProg) (k := k + 1) (k' := k + 7)
    (push6_callee_saved_spec
      (R := RetCell ra sp ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
        Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
        Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
        Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
        Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
        Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
        Owned 48 (sp_b + 816#64) ⋆ Owned 48 (sp_b + 864#64) ⋆ Owned 48 (sp_b + 912#64) ⋆
        Owned 8 (sp_b + 960#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io))
    (by dsimp only [sp, sp_b]; ecancel using hmem)
    (fun s_p h => ?_)
    (by rw [show push6CalleeSavedProg.length = 6 from rfl])
    (slice_of_slice hk (sub := push6CalleeSavedProg) (off := 1) rfl (by rw [pointAddProg_len]; decide))
  rcases h with ⟨m_p, rfl, hm_p⟩
  refine step_sub_ri (hstep 7 (by omega)) ?_; intro _
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_label (hstep 8 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hrsp_b : ((t.regs.set64 .rsp (t.regs.rsp.toBitVec - 48#64)).set64 .rsp
      ((t.regs.set64 .rsp (t.regs.rsp.toBitVec - 48#64)).get64 .rsp - (968 : Int64).toBitVec)).rsp.toBitVec = sp_b := by
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, sp_b, sp]
    rw [show (968 : Int64).toBitVec = 968#64 from rfl, BitVec.sub_sub]; rfl
  let F_hdr := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆
               Owned 48 (sp_b + 48#64) ⋆ Owned 8 (sp_b + 960#64) ⋆
               LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64)
    (R := F_hdr ⋆ Owned 48 (sp_b + 336#64) ⋆ Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆
      Owned 48 (sp_b + 480#64) ⋆ Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆
      Owned 48 (sp_b + 624#64) ⋆ Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆
      Owned 48 (sp_b + 768#64) ⋆ Owned 48 (sp_b + 816#64) ⋆ Owned 48 (sp_b + 864#64) ⋆
      Owned 48 (sp_b + 912#64) ⋆ P_io)
    (by dsimp only [F_hdr, sv, sp, sp_b]; ecancel using hm_p) with ⟨s96, s144, s192, s240, s288, hm_p1⟩
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64)
    (R := F_hdr ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ Limbs6At (sp_b + 144#64) s144 ⋆
      Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 240#64) s240 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆
      Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆ Owned 48 (sp_b + 672#64) ⋆
      Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆ Owned 48 (sp_b + 816#64) ⋆
      Owned 48 (sp_b + 864#64) ⋆ Owned 48 (sp_b + 912#64) ⋆ P_io)
    (by ecancel using hm_p1) with ⟨s336, s384, s432, s480, s528, hm_p2⟩
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64)
    (R := F_hdr ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ Limbs6At (sp_b + 144#64) s144 ⋆
      Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 240#64) s240 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆
      Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 432#64) s432 ⋆
      Limbs6At (sp_b + 480#64) s480 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆
      Owned 48 (sp_b + 816#64) ⋆ Owned 48 (sp_b + 864#64) ⋆ Owned 48 (sp_b + 912#64) ⋆ P_io)
    (by ecancel using hm_p2) with ⟨s576, s624, s672, s720, s768, hm_p3⟩
  let F_wrk := F_hdr ⋆
               Limbs6At (sp_b + 96#64) s96 ⋆ Limbs6At (sp_b + 144#64) s144 ⋆
               Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 240#64) s240 ⋆
               Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆
               Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 432#64) s432 ⋆
               Limbs6At (sp_b + 480#64) s480 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆
               Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) s624
  rcases owned48_to_limbs6 (a := sp_b + 816#64)
    (R := F_wrk ⋆ Limbs6At (sp_b + 672#64) s672 ⋆ Limbs6At (sp_b + 720#64) s720 ⋆
      Limbs6At (sp_b + 768#64) s768 ⋆ Owned 48 (sp_b + 864#64) ⋆ Owned 48 (sp_b + 912#64) ⋆ P_io)
    (by dsimp only [F_wrk]; ecancel using hm_p3) with ⟨s816, hm_p4⟩
  rcases owned48_to_limbs6 (a := sp_b + 864#64)
    (R := F_wrk ⋆ Limbs6At (sp_b + 672#64) s672 ⋆ Limbs6At (sp_b + 720#64) s720 ⋆
      Limbs6At (sp_b + 768#64) s768 ⋆ Limbs6At (sp_b + 816#64) s816 ⋆ Owned 48 (sp_b + 912#64) ⋆ P_io)
    (by ecancel using hm_p4) with ⟨s864, hm_p5⟩
  rcases owned48_to_limbs6 (a := sp_b + 912#64)
    (R := F_wrk ⋆ Limbs6At (sp_b + 672#64) s672 ⋆ Limbs6At (sp_b + 720#64) s720 ⋆
      Limbs6At (sp_b + 768#64) s768 ⋆ Limbs6At (sp_b + 816#64) s816 ⋆ Limbs6At (sp_b + 864#64) s864 ⋆ P_io)
    (by ecancel using hm_p5) with ⟨s912, hm0⟩
  refine step_copy48_u_to_a_ro (k := k + 9) (src := .rsi) (so := 0) (db := 672) (doff := 0)
    (hstep 9 (by omega)) (by rw [Nat.add_assoc]; exact hstep 10 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 11 (by omega)) (by rw [Nat.add_assoc]; exact hstep 12 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 13 (by omega)) (by rw [Nat.add_assoc]; exact hstep 14 (by omega))
    (x := raw1.X) (old := s672) (P_io := P_io)
    (R_src := Limbs6At (t.regs.rsi.toBitVec + 48#64) raw1.Y ⋆ Limbs6At (t.regs.rsi.toBitVec + 96#64) raw1.Z ⋆ R_in1)
    (R := F_wrk ⋆ Limbs6At (sp_b + 720#64) s720 ⋆ Limbs6At (sp_b + 768#64) s768 ⋆
      Limbs6At (sp_b + 816#64) s816 ⋆ Limbs6At (sp_b + 864#64) s864 ⋆ Limbs6At (sp_b + 912#64) s912)
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 0).toBitVec = 672#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 0).toBitVec = 672#64 from rfl]; ecancel using hm0)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
      have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; ecancel using h1)
    fun mc1 hmc1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((672 : Int64) + 0).toBitVec = 672#64 from rfl] at hmc1
  refine step_copy48_u_to_a_ro (k := k + 15) (src := .rsi) (so := 48) (db := 672) (doff := 48)
    (hstep 15 (by omega)) (by rw [Nat.add_assoc]; exact hstep 16 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 17 (by omega)) (by rw [Nat.add_assoc]; exact hstep 18 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 19 (by omega)) (by rw [Nat.add_assoc]; exact hstep 20 (by omega))
    (x := raw1.Y) (old := s720) (P_io := P_io)
    (R_src := Limbs6At t.regs.rsi.toBitVec raw1.X ⋆ Limbs6At (t.regs.rsi.toBitVec + 96#64) raw1.Z ⋆ R_in1)
    (R := F_wrk ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 768#64) s768 ⋆
      Limbs6At (sp_b + 816#64) s816 ⋆ Limbs6At (sp_b + 864#64) s864 ⋆ Limbs6At (sp_b + 912#64) s912)
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 48).toBitVec = 720#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 48).toBitVec = 720#64 from rfl]; ecancel using hmc1)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (48 : Int64).toBitVec = 48#64 from rfl]
      have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; ecancel using h1)
    fun mc2 hmc2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((672 : Int64) + 48).toBitVec = 720#64 from rfl] at hmc2
  refine step_copy48_u_to_a_ro (k := k + 21) (src := .rsi) (so := 96) (db := 672) (doff := 96)
    (hstep 21 (by omega)) (by rw [Nat.add_assoc]; exact hstep 22 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 23 (by omega)) (by rw [Nat.add_assoc]; exact hstep 24 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 25 (by omega)) (by rw [Nat.add_assoc]; exact hstep 26 (by omega))
    (x := raw1.Z) (old := s768) (P_io := P_io)
    (R_src := Limbs6At t.regs.rsi.toBitVec raw1.X ⋆ Limbs6At (t.regs.rsi.toBitVec + 48#64) raw1.Y ⋆ R_in1)
    (R := F_wrk ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆
      Limbs6At (sp_b + 816#64) s816 ⋆ Limbs6At (sp_b + 864#64) s864 ⋆ Limbs6At (sp_b + 912#64) s912)
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 96).toBitVec = 768#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 96).toBitVec = 768#64 from rfl]; ecancel using hmc2)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (96 : Int64).toBitVec = 96#64 from rfl]
      have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; ecancel using h1)
    fun mc3 hmc3 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((672 : Int64) + 96).toBitVec = 768#64 from rfl] at hmc3
  refine step_movdqa_rr (hstep 27 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 28 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 29 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let z1_or := ((raw1.Z.l1 ++ raw1.Z.l0) ||| (raw1.Z.l3 ++ raw1.Z.l2)) ||| (raw1.Z.l5 ++ raw1.Z.l4)
  refine abstract_zmms fun zm1 hzm1 => ?_
  have hzm1_5 : zm1.get (.xmm .mm5) = z1_or := by
    dsimp only [z1_or]; rw [hzm1]; xmm_rw
  clear hzm1
  refine step_copy48_u_to_a_ro (k := k + 30) (src := .rdx) (so := 0) (db := 816) (doff := 0)
    (hstep 30 (by omega)) (by rw [Nat.add_assoc]; exact hstep 31 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 32 (by omega)) (by rw [Nat.add_assoc]; exact hstep 33 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 34 (by omega)) (by rw [Nat.add_assoc]; exact hstep 35 (by omega))
    (x := raw2.X) (old := s816) (P_io := P_io)
    (R_src := Limbs6At (t.regs.rdx.toBitVec + 48#64) raw2.Y ⋆ Limbs6At (t.regs.rdx.toBitVec + 96#64) raw2.Z ⋆ R_in2)
    (R := F_wrk ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 864#64) s864 ⋆ Limbs6At (sp_b + 912#64) s912)
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 0).toBitVec = 816#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 0).toBitVec = 816#64 from rfl]; ecancel using hmc3)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
      have h1 := hp_in2 _ h; dsimp only [JacAt] at h1; ecancel using h1)
    fun mc4 hmc4 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((816 : Int64) + 0).toBitVec = 816#64 from rfl] at hmc4
  refine step_copy48_u_to_a_ro (k := k + 36) (src := .rdx) (so := 48) (db := 816) (doff := 48)
    (hstep 36 (by omega)) (by rw [Nat.add_assoc]; exact hstep 37 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 38 (by omega)) (by rw [Nat.add_assoc]; exact hstep 39 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 40 (by omega)) (by rw [Nat.add_assoc]; exact hstep 41 (by omega))
    (x := raw2.Y) (old := s864) (P_io := P_io)
    (R_src := Limbs6At t.regs.rdx.toBitVec raw2.X ⋆ Limbs6At (t.regs.rdx.toBitVec + 96#64) raw2.Z ⋆ R_in2)
    (R := F_wrk ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 912#64) s912)
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 48).toBitVec = 864#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 48).toBitVec = 864#64 from rfl]; ecancel using hmc4)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (48 : Int64).toBitVec = 48#64 from rfl]
      have h1 := hp_in2 _ h; dsimp only [JacAt] at h1; ecancel using h1)
    fun mc5 hmc5 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((816 : Int64) + 48).toBitVec = 864#64 from rfl] at hmc5
  refine step_copy48_u_to_a_ro (k := k + 42) (src := .rdx) (so := 96) (db := 816) (doff := 96)
    (hstep 42 (by omega)) (by rw [Nat.add_assoc]; exact hstep 43 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 44 (by omega)) (by rw [Nat.add_assoc]; exact hstep 45 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 46 (by omega)) (by rw [Nat.add_assoc]; exact hstep 47 (by omega))
    (x := raw2.Z) (old := s912) (P_io := P_io)
    (R_src := Limbs6At t.regs.rdx.toBitVec raw2.X ⋆ Limbs6At (t.regs.rdx.toBitVec + 48#64) raw2.Y ⋆ R_in2)
    (R := F_wrk ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y)
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 96).toBitVec = 912#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 96).toBitVec = 912#64 from rfl]; ecancel using hmc5)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (96 : Int64).toBitVec = 96#64 from rfl]
      have h1 := hp_in2 _ h; dsimp only [JacAt] at h1; ecancel using h1)
    fun mc6 hmc6 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((816 : Int64) + 96).toBitVec = 912#64 from rfl] at hmc6
  refine step_movdqa_rr (hstep 48 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 49 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 50 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let z2_or := ((raw2.Z.l1 ++ raw2.Z.l0) ||| (raw2.Z.l3 ++ raw2.Z.l2)) ||| (raw2.Z.l5 ++ raw2.Z.l4)
  refine abstract_zmms fun zm2 hzm2 => ?_
  have hzm2_5 : zm2.get (.xmm .mm5) = z1_or := by
    rw [hzm2]; xmm_rw; exact hzm1_5
  have hzm2_4 : zm2.get (.xmm .mm4) = z2_or := by
    dsimp only [z2_or]; rw [hzm2]; xmm_rw
  clear hzm2
  refine step_sse_is_zero_mask (k := k + 51) (Or.inr rfl)
    (hstep 51 (by omega)) (by rw [Nat.add_assoc]; exact hstep 52 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 53 (by omega)) (by rw [Nat.add_assoc]; exact hstep 54 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 55 (by omega)) (by rw [Nat.add_assoc]; exact hstep 56 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 57 (by omega))
    hzm2_5 fun zm3 hzm3_5 hzm3_o => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hzm3_4 : zm3.get (.xmm .mm4) = z2_or := (hzm3_o .mm4 (by decide) (by decide)).trans hzm2_4
  refine step_sse_is_zero_mask (k := k + 58) (Or.inl rfl)
    (hstep 58 (by omega)) (by rw [Nat.add_assoc]; exact hstep 59 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 60 (by omega)) (by rw [Nat.add_assoc]; exact hstep 61 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 62 (by omega)) (by rw [Nat.add_assoc]; exact hstep 63 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 64 (by omega))
    hzm3_4 fun zm4 hzm4_4 hzm4_o => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hzm4_5 : zm4.get (.xmm .mm5) = if (z1_or == 0#128) then BitVec.allOnes 128 else 0#128 :=
    (hzm4_o .mm5 (by decide) (by decide)).trans hzm3_5
  refine step_movq_r64_xmm (hstep 65 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_r64_xmm (hstep 66 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun zm_p hzmp => ?_
  let c1 := decide (raw1.Z = .zero)
  let c2 := decide (raw2.Z = .zero)
  have hzp0 : (zm_p.get (.xmm .mm0)).take 64 = t.regs.rdi.toBitVec := by
    rw [hzmp]; xmm_rw; rw [take64_zeroExtend64_128]; rfl
  have hzp1 : (zm_p.get (.xmm .mm1)).take 64 = t.regs.rsi.toBitVec := by
    rw [hzmp]; xmm_rw; rw [take64_zeroExtend64_128]; rfl
  have hzp5 : zm_p.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [c1]; rw [hzmp]; xmm_rw; rw [hzm4_5]
    have hiff : (z1_or == 0#128) = decide (raw1.Z = .zero) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
      exact EccAlgebra.limbs6_or_w128_eq_zero_iff raw1.Z
    rw [hiff]
  have hzp4 : zm_p.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    dsimp only [c2]; rw [hzmp]; xmm_rw; rw [hzm4_4]
    have hiff : (z2_or == 0#128) = decide (raw2.Z = .zero) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
      exact EccAlgebra.limbs6_or_w128_eq_zero_iff raw2.Z
    rw [hiff]
  clear hzmp
  let F_top := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b + 960#64) ⋆
               Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆
               Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) s624 ⋆ P_io
  refine step_load_sqr_stack_out (k := k + 67) ops.toAffineFieldOps (oa := 912) (od := 240) (oabv := 912#64) (odbv := 240#64) rfl rfl
    (hstep 67 (by omega)) (by rw [Nat.add_assoc]; exact hstep 68 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 69 (by omega)) (by rw [Nat.add_assoc]; exact hstep 70 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 71 (by omega)) (by rw [Nat.add_assoc]; exact hstep 72 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 73 (by omega)) (by rw [Nat.add_assoc]; exact hstep 74 (by omega))
    hZ2c
    (R := LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ Limbs6At (sp_b + 144#64) s144 ⋆
      Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆
      Limbs6At (sp_b + 432#64) s432 ⋆ Limbs6At (sp_b + 480#64) s480 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆
      Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ F_top)
    (by dsimp only; rw [hrsp_b]; dsimp only [F_wrk, F_hdr] at hmc6; dsimp only [F_top]; ecancel using hmc6)
    fun Z2Z2 s1 hZ2Z2c hZ2Z2m _ hs1_sp hs1_df hs1_z hm1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs1_sp_bv : s1.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs1_sp).trans hrsp_b
  rw [hrsp_b] at hm1
  refine step_load_sqr_stack_out (k := k + 75) ops.toAffineFieldOps (oa := 768) (od := 144) (oabv := 768#64) (odbv := 144#64) rfl rfl
    (hstep 75 (by omega)) (by rw [Nat.add_assoc]; exact hstep 76 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 77 (by omega)) (by rw [Nat.add_assoc]; exact hstep 78 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 79 (by omega)) (by rw [Nat.add_assoc]; exact hstep 80 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 81 (by omega)) (by rw [Nat.add_assoc]; exact hstep 82 (by omega))
    hZ1c
    (R := LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ Limbs6At (sp_b + 192#64) s192 ⋆
      Limbs6At (sp_b + 240#64) Z2Z2 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆
      Limbs6At (sp_b + 432#64) s432 ⋆ Limbs6At (sp_b + 480#64) s480 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆
      Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆
      Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_top)
    (by rw [hs1_sp_bv]; ecancel using hm1)
    fun Z1Z1 s2 hZ1Z1c hZ1Z1m _ hs2_sp hs2_df hs2_z hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs2_sp_bv : s2.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs2_sp).trans hs1_sp_bv
  rw [hs1_sp_bv] at hm2
  refine step_mul_mont_stack_out (k := k + 83) ops.toAffineFieldOps hv (oa := 240) (ob := 912) (od := 432)
    (oabv := 240#64) (obbv := 912#64) (odbv := 432#64) rfl rfl rfl
    (hstep 83 (by omega)) (by rw [Nat.add_assoc]; exact hstep 84 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 85 (by omega)) (by rw [Nat.add_assoc]; exact hstep 86 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 87 (by omega))
    hZ2Z2c hZ2c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) s96 ⋆
      Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆
      Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 480#64) s480 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆
      Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ F_top)
    (by rw [hs2_sp_bv]; ecancel using hm2)
    fun Z2Z2Z2 s3 hZ23c hZ23m _ hs3_sp _ _ hs3_df hs3_z hm3 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs3_sp_bv : s3.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs3_sp).trans hs2_sp_bv
  rw [hs2_sp_bv] at hm3
  refine step_mul_mont_stack_out (k := k + 88) ops.toAffineFieldOps hv (oa := 144) (ob := 768) (od := 480)
    (oabv := 144#64) (obbv := 768#64) (odbv := 480#64) rfl rfl rfl
    (hstep 88 (by omega)) (by rw [Nat.add_assoc]; exact hstep 89 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 90 (by omega)) (by rw [Nat.add_assoc]; exact hstep 91 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 92 (by omega))
    hZ1Z1c hZ1c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) s96 ⋆
      Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 240#64) Z2Z2 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆
      Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 432#64) Z2Z2Z2 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆
      Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆
      Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_top)
    (by rw [hs3_sp_bv]; ecancel using hm3)
    fun Z1Z1Z1 s4 hZ13c hZ13m _ hs4_sp _ _ hs4_df hs4_z hm4 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs4_sp_bv : s4.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs4_sp).trans hs3_sp_bv
  rw [hs3_sp_bv] at hm4
  refine step_mul_mont_stack_in (k := k + 93) ops.toAffineFieldOps hv (oa := 432) (ob := 720) (oabv := 432#64) (obbv := 720#64) rfl rfl
    (hstep 93 (by omega)) (by rw [Nat.add_assoc]; exact hstep 94 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 95 (by omega)) (by rw [Nat.add_assoc]; exact hstep 96 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 97 (by omega))
    hZ23c hY1c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) s96 ⋆
      Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 240#64) Z2Z2 ⋆
      Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 480#64) Z1Z1Z1 ⋆
      Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_top)
    (by rw [hs4_sp_bv]; ecancel using hm4)
    fun S1 s5 hS1c hS1m _ hs5_sp _ _ hs5_df hs5_z hm5 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs5_sp_bv : s5.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs5_sp).trans hs4_sp_bv
  rw [hs4_sp_bv] at hm5
  refine step_mul_mont_stack_in (k := k + 98) ops.toAffineFieldOps hv (oa := 480) (ob := 864) (oabv := 480#64) (obbv := 864#64) rfl rfl
    (hstep 98 (by omega)) (by rw [Nat.add_assoc]; exact hstep 99 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 100 (by omega)) (by rw [Nat.add_assoc]; exact hstep 101 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 102 (by omega))
    hZ13c hY2c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) s96 ⋆
      Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 240#64) Z2Z2 ⋆
      Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆
      Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_top)
    (by rw [hs5_sp_bv]; ecancel using hm5)
    fun S2 s6 hS2c hS2m hS2_rl hs6_sp _ _ hs6_df hs6_z hm6 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs6_sp_bv : s6.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs6_sp).trans hs5_sp_bv
  rw [hs5_sp_bv] at hm6
  refine step_sub_from_stack_out (k := k + 103) ops.toAffineFieldOps (ob := 432) (od := 192) (obbv := 432#64) (odbv := 192#64) rfl rfl
    (hstep 103 (by omega)) (by rw [Nat.add_assoc]; exact hstep 104 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 105 (by omega))
    hS2c hS1c hS2_rl
    (R := Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 96#64) s96 ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 240#64) Z2Z2 ⋆
      Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆
      Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_top)
    (by rw [hs6_sp_bv]; ecancel using hm6)
    fun R_v s7 hRc hRm hR_rl hs7_sp hs7_df hs7_z hm7 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs7_sp_bv : s7.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs7_sp).trans hs6_sp_bv
  rw [hs6_sp_bv] at hm7
  have hs7_z_eq : s7.zmms = zm_p :=
    hs7_z.trans (hs6_z.trans (hs5_z.trans (hs4_z.trans (hs3_z.trans (hs2_z.trans hs1_z)))))
  let R_or : BitVec 64 := R_v.l0 ||| R_v.l1 ||| R_v.l2 ||| R_v.l3 ||| R_v.l4 ||| R_v.l5
  have hR_l0 : s7.regs.get64 .r14 = R_v.l0 := by rw [← hR_rl]; rfl
  have hR_l1 : s7.regs.get64 .r15 = R_v.l1 := by rw [← hR_rl]; rfl
  have hR_l2 : s7.regs.get64 .r8  = R_v.l2 := by rw [← hR_rl]; rfl
  have hR_l3 : s7.regs.get64 .r9  = R_v.l3 := by rw [← hR_rl]; rfl
  have hR_l4 : s7.regs.get64 .r10 = R_v.l4 := by rw [← hR_rl]; rfl
  have hR_l5 : s7.regs.get64 .r11 = R_v.l5 := by rw [← hR_rl]; rfl
  refine step_or_r14 (hstep 106 (by omega)) hR_l0 hR_l1 fun gr1 _ hgr1_14 hgr1_o hgr1_sp _ => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqa_rr (hstep 107 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_or_r14 (hstep 108 (by omega)) hgr1_14 ((hgr1_o .r8 (by decide)).trans hR_l2) fun gr2 _ hgr2_14 hgr2_o hgr2_sp _ => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_or_r14 (hstep 109 (by omega)) hgr2_14 ((hgr2_o .r9 (by decide)).trans ((hgr1_o .r9 (by decide)).trans hR_l3)) fun gr3 _ hgr3_14 hgr3_o hgr3_sp _ => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_or_r14 (hstep 110 (by omega)) hgr3_14 ((hgr3_o .r10 (by decide)).trans ((hgr2_o .r10 (by decide)).trans ((hgr1_o .r10 (by decide)).trans hR_l4))) fun gr4 _ hgr4_14 hgr4_o hgr4_sp _ => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_or_r14 (hstep 111 (by omega)) hgr4_14 ((hgr4_o .r11 (by decide)).trans ((hgr3_o .r11 (by decide)).trans ((hgr2_o .r11 (by decide)).trans ((hgr1_o .r11 (by decide)).trans hR_l5)))) fun gr5 _ hgr5_14 _ hgr5_sp _ => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 112 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_r64_xmm (hstep 113 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hgr5_sp_bv : gr5.rsp.toBitVec = sp_b :=
    (congrArg UInt64.toBitVec (hgr5_sp.trans (hgr4_sp.trans (hgr3_sp.trans (hgr2_sp.trans hgr1_sp))))).trans hs7_sp_bv
  refine abstract_zmms fun zm_r hzmr => ?_
  have hzr0 : (zm_r.get (.xmm .mm0)).take 64 = t.regs.rdi.toBitVec := by
    rw [hzmr]; xmm_rw; rw [hs7_z_eq]; exact hzp0
  have hzr1 : (zm_r.get (.xmm .mm1)).take 64 = t.regs.rsi.toBitVec := by
    rw [hzmr]; xmm_rw; rw [hs7_z_eq]; exact hzp1
  have hzr5 : zm_r.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    rw [hzmr]; xmm_rw; rw [hs7_z_eq]; exact hzp5
  have hzr4 : zm_r.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    rw [hzmr]; xmm_rw; rw [hs7_z_eq]; exact hzp4
  have hzr2 : zm_r.get (.xmm .mm2) = if (c1 || c2) then BitVec.allOnes 128 else 0#128 := by
    rw [hzmr]; xmm_rw; rw [hs7_z_eq, hzp4, hzp5, mask128_or_mask128]
  have hzr3 : (zm_r.get (.xmm .mm3)).take 64 = R_or := by
    rw [hzmr]; xmm_rw; rw [take64_zeroExtend64_128, hgr5_14]
  clear hzmr
  refine step_mul_mont_stack_out (k := k + 114) ops.toAffineFieldOps hv (oa := 240) (ob := 672) (od := 336)
    (oabv := 240#64) (obbv := 672#64) (odbv := 336#64) rfl rfl rfl
    (hstep 114 (by omega)) (by rw [Nat.add_assoc]; exact hstep 115 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 116 (by omega)) (by rw [Nat.add_assoc]; exact hstep 117 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 118 (by omega))
    hZ2Z2c hX1c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) s96 ⋆
      Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆ Limbs6At (sp_b + 384#64) s384 ⋆
      Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆
      Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_top)
    (by dsimp only; rw [hgr5_sp_bv]; ecancel using hm7)
    fun U1 s8 hU1c hU1m _ hs8_sp _ _ hs8_df hs8_z hm8 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs8_sp_bv : s8.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs8_sp).trans hgr5_sp_bv
  dsimp only at hm8; rw [hgr5_sp_bv] at hm8
  refine step_mul_mont_stack_out (k := k + 119) ops.toAffineFieldOps hv (oa := 144) (ob := 816) (od := 384)
    (oabv := 144#64) (obbv := 816#64) (odbv := 384#64) rfl rfl rfl
    (hstep 119 (by omega)) (by rw [Nat.add_assoc]; exact hstep 120 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 121 (by omega)) (by rw [Nat.add_assoc]; exact hstep 122 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 123 (by omega))
    hZ1Z1c hX2c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) s96 ⋆
      Limbs6At (sp_b + 192#64) R_v ⋆ Limbs6At (sp_b + 240#64) Z2Z2 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆
      Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆
      Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_top)
    (by rw [hs8_sp_bv]; ecancel using hm8)
    fun U2 s9 hU2c hU2m hU2_rl hs9_sp _ _ hs9_df hs9_z hm9 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs9_sp_bv : s9.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs9_sp).trans hs8_sp_bv
  rw [hs8_sp_bv] at hm9
  refine step_sub_from_stack_out (k := k + 124) ops.toAffineFieldOps (ob := 336) (od := 96) (obbv := 336#64) (odbv := 96#64) rfl rfl
    (hstep 124 (by omega)) (by rw [Nat.add_assoc]; exact hstep 125 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 126 (by omega))
    hU2c hU1c hU2_rl
    (R := Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆ Limbs6At (sp_b + 240#64) Z2Z2 ⋆
      Limbs6At (sp_b + 384#64) U2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆
      Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_top)
    (by rw [hs9_sp_bv]; ecancel using hm9)
    fun H s10 hHc hHm hH_rl hs10_sp hs10_df hs10_z hm10 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs10_sp_bv : s10.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs10_sp).trans hs9_sp_bv
  rw [hs9_sp_bv] at hm10
  have hs10_z_eq : s10.zmms = zm_r := hs10_z.trans (hs9_z.trans hs8_z)
  have hs10_df_eq : s10.df = false :=
    hs10_df.trans (hs9_df.trans (hs8_df.trans (hs7_df.trans (hs6_df.trans
      (hs5_df.trans (hs4_df.trans (hs3_df.trans (hs2_df.trans (hs1_df.trans hdf)))))))))
  let H_or : BitVec 64 := H.l0 ||| H.l1 ||| H.l2 ||| H.l3 ||| H.l4 ||| H.l5
  have hH_l0 : s10.regs.get64 .r14 = H.l0 := by rw [← hH_rl]; rfl
  have hH_l1 : s10.regs.get64 .r15 = H.l1 := by rw [← hH_rl]; rfl
  have hH_l2 : s10.regs.get64 .r8  = H.l2 := by rw [← hH_rl]; rfl
  have hH_l3 : s10.regs.get64 .r9  = H.l3 := by rw [← hH_rl]; rfl
  have hH_l4 : s10.regs.get64 .r10 = H.l4 := by rw [← hH_rl]; rfl
  have hH_l5 : s10.regs.get64 .r11 = H.l5 := by rw [← hH_rl]; rfl
  refine step_or_r14 (hstep 127 (by omega)) hH_l0 hH_l1 fun gh1 _ hgh1_14 hgh1_o hgh1_sp _ => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_or_r14 (hstep 128 (by omega)) hgh1_14 ((hgh1_o .r8 (by decide)).trans hH_l2) fun gh2 _ hgh2_14 hgh2_o hgh2_sp _ => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_or_r14 (hstep 129 (by omega)) hgh2_14 ((hgh2_o .r9 (by decide)).trans ((hgh1_o .r9 (by decide)).trans hH_l3)) fun gh3 _ hgh3_14 hgh3_o hgh3_sp _ => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_or_r14 (hstep 130 (by omega)) hgh3_14 ((hgh3_o .r10 (by decide)).trans ((hgh2_o .r10 (by decide)).trans ((hgh1_o .r10 (by decide)).trans hH_l4))) fun gh4 _ hgh4_14 hgh4_o hgh4_sp _ => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_or_r14 (hstep 131 (by omega)) hgh4_14 ((hgh4_o .r11 (by decide)).trans ((hgh3_o .r11 (by decide)).trans ((hgh2_o .r11 (by decide)).trans ((hgh1_o .r11 (by decide)).trans hH_l5)))) fun gh5 _ hgh5_14 _ hgh5_sp _ => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_xmm_r64 (hstep 132 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_xmm_r64 (hstep 133 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_or_r14 (hstep 134 (by omega))
    (v14 := H_or) (vsrc := if (c1 || c2) then BitVec.allOnes 64 else 0#64)
    (by dsimp only; reg64_rw; exact hgh5_14)
    (by dsimp only; reg64_rw; rw [hs10_z_eq, hzr2, take64_mask128])
    fun g_br st_br _ hgbr_o hgbr_sp hzf_br => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hgbr_sp_bv : g_br.rsp.toBitVec = sp_b :=
    (congrArg UInt64.toBitVec (hgbr_sp.trans (hgh5_sp.trans (hgh4_sp.trans (hgh3_sp.trans (hgh2_sp.trans hgh1_sp)))))).trans hs10_sp_bv
  have hgbr_9 : g_br.get64 .r9 = R_or := by
    rw [hgbr_o .r9 (by decide)]; dsimp only; rw [get64_set64_self, hs10_z_eq, hzr3]
  refine step_byte_0x3e (hstep 135 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hzf_br' : st_br.zf = decide (H_or = 0#64 ∧ (c1 || c2) = false) := by
    rw [hzf_br]
    exact or64_mask64_eq_zero_iff H_or (c1 || c2)
  have hU1m' : U1.toFpMont = raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) := by
    rw [hU1m, hZ2Z2m]; ring
  have hS1m' : S1.toFpMont = raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) := by
    rw [hS1m, hZ23m, hZ2Z2m]; ring
  have hHm' : H.toFpMont = raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) - U1.toFpMont := by
    rw [hHm, hU2m, hZ1Z1m]; ring
  have hRm' : R_v.toFpMont = raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) - S1.toFpMont := by
    rw [hRm, hS2m, hZ13m, hZ1Z1m]; ring
  by_cases hcond : H_or = 0#64 ∧ (c1 || c2) = false
  ·
    have hzf_t : st_br.zf = true := by rw [hzf_br', decide_eq_true_eq]; exact hcond
    refine step_jnz_fallthrough (hstep 136 (by omega)) hzf_t ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    have hHz : H = .zero := (EccAlgebra.limbs6_or64_eq_zero_iff H).mp hcond.1
    have hZ1nz_l : raw1.Z ≠ .zero := by
      have hc1f : c1 = false := (Bool.or_eq_false_iff.mp hcond.2).1
      dsimp only [c1] at hc1f; exact of_decide_eq_false hc1f
    have hZ2nz_l : raw2.Z ≠ .zero := by
      have hc2f : c2 = false := (Bool.or_eq_false_iff.mp hcond.2).2
      dsimp only [c2] at hc2f; exact of_decide_eq_false hc2f
    have hZ1nz : raw1.Z.toFpMont ≠ 0 := fun h => hZ1nz_l ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hZ1c).mp h)
    have hZ2nz : raw2.Z.toFpMont ≠ 0 := fun h => hZ2nz_l ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hZ2c).mp h)
    have hH0_fp : raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
        raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) = 0 := by
      rw [← hU1m', ← hHm', (EccAlgebra.limbs6_toFpMont_eq_zero_iff hHc).mpr hHz]
    refine step_test_rr (hstep 137 (by omega)) ?_; intro st_t hzf_t2
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    have hzf_r : st_t.zf = decide (R_or = 0#64) := by
      rw [hzf_t2, hgbr_9]
      exact and64_self_eq_zero_iff R_or
    by_cases hR0 : R_or = 0#64
    ·
      have hRz : R_v = .zero := (EccAlgebra.limbs6_or64_eq_zero_iff R_v).mp hR0
      have hR0_fp : raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) -
          raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) = 0 := by
        rw [← hS1m', ← hRm', (EccAlgebra.limbs6_toFpMont_eq_zero_iff hRc).mpr hRz]
      have hPQ : P = Q := EccAlgebra.point_add_eq_of_H_R_zero hrep1 hrep2 hZ1nz hZ2nz hH0_fp hR0_fp
      refine step_jz_taken (hstep 138 (by omega)) hl_dbl' (by rw [hzf_r, decide_eq_true_eq]; exact hR0) ?_
      refine step_label (hstep 152 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_movq_xmm_r64 (hstep 153 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_movq_xmm_r64 (hstep 154 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_add_ri (hstep 155 (by omega)) ?_; intro _; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_jmp_lbl (hstep 156 (by omega)) hl_dsh' ?_
      let sp_d := sp - 392#64
      have hrsp_d : sp_b + 624#64 = sp_d := by dsimp only [sp_b, sp_d]; bv_omega
      have halign_d : sp_d.toNat % 16 = 0 := aligned16_of_sub (n := 392) haligned (by decide) (by decide)
      have hm_dbl : s10.dmem =⋆ RetCell ra sp ⋆ sv ⋆
          Owned 8 (sp_d - 8#64) ⋆ Owned 48 sp_d ⋆ Owned 48 (sp_d + 48#64) ⋆
          Owned 48 (sp_d + 96#64) ⋆ Owned 48 (sp_d + 144#64) ⋆ Owned 48 (sp_d + 192#64) ⋆
          Owned 48 (sp_d + 240#64) ⋆ Owned 48 (sp_d + 288#64) ⋆
          LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          (Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d + 336#64) ⋆ P_io) := by
        dsimp only [F_top] at hm10
        let F_d := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆
                   Owned 48 (sp_b + 48#64) ⋆ Owned 8 (sp_b + 960#64) ⋆
                   LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io
        have h05 := limbs6_to_owned48_5
          (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64)
          (x1 := H) (x2 := Z1Z1) (x3 := R_v) (x4 := Z2Z2) (x5 := s288)
          (R := Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆
            Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆ Limbs6At (sp_b + 576#64) s576 ⋆
            Limbs6At (sp_b + 624#64) s624 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆
            Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆
            Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_d)
          (by dsimp only [F_d]; ecancel using hm10)
        have h10 := limbs6_to_owned48_5
          (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64)
          (x1 := U1) (x2 := U2) (x3 := S1) (x4 := S2) (x5 := s528)
          (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆
            Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) s624 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆
            Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆
            Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_d)
          (by ecancel using h05)
        have h15 := limbs6_to_owned48_5
          (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64)
          (x1 := s576) (x2 := s624) (x3 := raw1.X) (x4 := raw1.Y) (x5 := raw1.Z)
          (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
            Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
            Owned 48 (sp_b + 528#64) ⋆
            Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_d)
          (by ecancel using h10)
        have h16 := limbs6_to_owned48 (a := sp_b + 816#64) (x := raw2.X)
          (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
            Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
            Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
            Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
            Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_d)
          (by ecancel using h15)
        have h17 := limbs6_to_owned48 (a := sp_b + 864#64) (x := raw2.Y)
          (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
            Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
            Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
            Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
            Owned 48 (sp_b + 816#64) ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_d)
          (by ecancel using h16)
        have h18 := limbs6_to_owned48 (a := sp_b + 912#64) (x := raw2.Z)
          (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
            Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
            Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
            Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
            Owned 48 (sp_b + 816#64) ⋆ Owned 48 (sp_b + 864#64) ⋆ F_d)
          (by ecancel using h17)
        dsimp only [F_d] at h18
        have h624 : Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d - 8#64) =
            Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
            Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
            Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
            Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) :=
          owned624_add8_eq sp
        have hoffs :
            sp_b + 624#64 = sp_d ∧ sp_b + 672#64 = sp_d + 48#64 ∧
            sp_b + 720#64 = sp_d + 96#64 ∧ sp_b + 768#64 = sp_d + 144#64 ∧
            sp_b + 816#64 = sp_d + 192#64 ∧ sp_b + 864#64 = sp_d + 240#64 ∧
            sp_b + 912#64 = sp_d + 288#64 ∧ sp_b + 960#64 = sp_d + 336#64 := by
          refine ⟨hrsp_d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [sp_b, sp_d]; bv_omega)
        rw [hoffs.1, hoffs.2.1, hoffs.2.2.1, hoffs.2.2.2.1, hoffs.2.2.2.2.1,
            hoffs.2.2.2.2.2.1, hoffs.2.2.2.2.2.2.1, hoffs.2.2.2.2.2.2.2] at h18
        have h19 : s10.dmem =⋆
            (Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
             Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
             Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
             Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
             Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64)) ⋆
            (RetCell ra sp ⋆ sv ⋆ Owned 48 sp_d ⋆ Owned 48 (sp_d + 48#64) ⋆
             Owned 48 (sp_d + 96#64) ⋆ Owned 48 (sp_d + 144#64) ⋆ Owned 48 (sp_d + 192#64) ⋆
             Owned 48 (sp_d + 240#64) ⋆ Owned 48 (sp_d + 288#64) ⋆ Owned 8 (sp_d + 336#64) ⋆
             LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io) :=
          by ecancel using h18
        rw [← h624] at h19
        ecancel using h19
      have hsi_dbl (g : Reg64s) (v_rsp : BitVec 64) :
          (((g.set64 .rsi ((s10.zmms.get (.xmm .mm1)).take 64)).set64
            .rdi ((s10.zmms.get (.xmm .mm0)).take 64)).set64 .rsp v_rsp).rsi.toBitVec = t.regs.rsi.toBitVec := by
        dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hs10_z_eq]; exact hzr1
      have hdi_dbl (g : Reg64s) (v_rsp : BitVec 64) :
          (((g.set64 .rsi ((s10.zmms.get (.xmm .mm1)).take 64)).set64
            .rdi ((s10.zmms.get (.xmm .mm0)).take 64)).set64 .rsp v_rsp).rdi.toBitVec = t.regs.rdi.toBitVec := by
        dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hs10_z_eq]; exact hzr0
      have hrsp_dbl (g : Reg64s) (hg : g.rsp.toBitVec = sp_b) :
          (((g.set64 .rsi ((s10.zmms.get (.xmm .mm1)).take 64)).set64
            .rdi ((s10.zmms.get (.xmm .mm0)).take 64)).set64 .rsp
            (((g.set64 .rsi ((s10.zmms.get (.xmm .mm1)).take 64)).set64
              .rdi ((s10.zmms.get (.xmm .mm0)).take 64)).get64 .rsp + (624 : Int64).toBitVec)).rsp.toBitVec = sp_d := by
        dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hg, show (624 : Int64).toBitVec = 624#64 from rfl]; exact hrsp_d
      refine eventually_weaken _ _ _ _ ?_
        (point_double_shortcut_core hk_dbl ops hv hrep1 (t0 := t) (ra := ra) (old := old)
          (P_io := Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d + 336#64) ⋆ P_io)
          (R_in := Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d + 336#64) ⋆ R_in1)
          (R_out := Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d + 336#64) ⋆ R_out)
          (hrsp_dbl _ hgbr_sp_bv) halign_d hs10_df_eq
          hm_dbl
          (fun _ h => by
            dsimp only; rw [hsi_dbl]
            have h' := sep_lift_right (R := Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d + 336#64)) hp_in1 (by ecancel using h)
            ecancel using h')
          (fun _ h => by
            dsimp only; rw [hdi_dbl]
            have h' := sep_lift_right (R := Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d + 336#64)) hp_out (by ecancel using h)
            ecancel using h'))
      rintro st ⟨hpc', res, hrep_2P, hrsp', hdf', hsaved', hm'⟩
      dsimp only at hm'; rw [hdi_dbl] at hm'
      refine ⟨hpc', res, by rwa [← hPQ], hrsp', hdf', hsaved', ?_⟩
      rw [reserve1024_eq_624_add_400 sp, reserve400_eq sp]
      dsimp only [sp, sp_b, sp_d]; ecancel using hm'
    ·
      have hRnz_l : R_v ≠ .zero := fun h => hR0 ((EccAlgebra.limbs6_or64_eq_zero_iff R_v).mpr h)
      have hRnz_fp : raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) -
          raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) ≠ 0 := by
        rw [← hS1m', ← hRm']; exact fun h => hRnz_l ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hRc).mp h)
      have hPQ0 : P + Q = 0 := EccAlgebra.point_add_neg_of_H_zero_R_ne hrep1 hrep2 hZ1nz hZ2nz hH0_fp hRnz_fp
      refine step_jz_fallthrough (hstep 138 (by omega)) (by rw [hzf_r, decide_eq_false_iff_not]; exact hR0) ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_movq_xmm_r64 (hstep 139 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      have hdi_z (g : Reg64s) :
          (g.set64 .rdi ((s10.zmms.get (.xmm .mm0)).take 64)).rdi.toBitVec = t.regs.rdi.toBitVec := by
        dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hs10_z_eq]; exact hzr0
      have hrsp_z (g : Reg64s) (hg : g.rsp.toBitVec = sp_b) (v_di : BitVec 64) :
          (g.set64 .rdi v_di).rsp.toBitVec = sp_b := hg
      have hm10_out : s10.dmem =⋆ JacAt t.regs.rdi.toBitVec old ⋆
          (RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
           Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
           Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
           Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
           Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
           Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
           Owned 48 (sp_b + 816#64) ⋆ Owned 48 (sp_b + 864#64) ⋆ Owned 48 (sp_b + 912#64) ⋆
           Owned 8 (sp_b + 960#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ R_out) := by
        dsimp only [F_top] at hm10
        have h00 := sep_lift_right
          (R := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
            Owned 8 (sp_b + 960#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
            Limbs6At (sp_b + 96#64) H ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆
            Limbs6At (sp_b + 240#64) Z2Z2 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆
            Limbs6At (sp_b + 384#64) U2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆
            Limbs6At (sp_b + 528#64) s528 ⋆ Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) s624 ⋆
            Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
            Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z)
          hp_out (by ecancel using hm10)
        let F_z := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆
                   Owned 48 (sp_b + 48#64) ⋆ Owned 8 (sp_b + 960#64) ⋆
                   LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
                   JacAt t.regs.rdi.toBitVec old ⋆ R_out
        have h05 := limbs6_to_owned48_5
          (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64)
          (x1 := H) (x2 := Z1Z1) (x3 := R_v) (x4 := Z2Z2) (x5 := s288)
          (R := Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆
            Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆ Limbs6At (sp_b + 576#64) s576 ⋆
            Limbs6At (sp_b + 624#64) s624 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆
            Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆
            Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_z)
          (by dsimp only [F_z]; ecancel using h00)
        have h10 := limbs6_to_owned48_5
          (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64)
          (x1 := U1) (x2 := U2) (x3 := S1) (x4 := S2) (x5 := s528)
          (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆
            Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) s624 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆
            Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆
            Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_z)
          (by ecancel using h05)
        have h15 := limbs6_to_owned48_5
          (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64)
          (x1 := s576) (x2 := s624) (x3 := raw1.X) (x4 := raw1.Y) (x5 := raw1.Z)
          (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
            Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
            Owned 48 (sp_b + 528#64) ⋆
            Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_z)
          (by ecancel using h10)
        have h16 := limbs6_to_owned48 (a := sp_b + 816#64) (x := raw2.X)
          (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
            Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
            Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
            Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
            Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_z)
          (by ecancel using h15)
        have h17 := limbs6_to_owned48 (a := sp_b + 864#64) (x := raw2.Y)
          (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
            Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
            Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
            Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
            Owned 48 (sp_b + 816#64) ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_z)
          (by ecancel using h16)
        have h18 := limbs6_to_owned48 (a := sp_b + 912#64) (x := raw2.Z)
          (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
            Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
            Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
            Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
            Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
            Owned 48 (sp_b + 816#64) ⋆ Owned 48 (sp_b + 864#64) ⋆ F_z)
          (by ecancel using h17)
        dsimp only [F_z] at h18
        ecancel using h18
      refine step_zero_jac_rdi (k := k + 140)
        (hstep 140 (by omega)) (by rw [Nat.add_assoc]; exact hstep 141 (by omega))
        (by rw [Nat.add_assoc]; exact hstep 142 (by omega)) (by rw [Nat.add_assoc]; exact hstep 143 (by omega))
        (by rw [Nat.add_assoc]; exact hstep 144 (by omega)) (by rw [Nat.add_assoc]; exact hstep 145 (by omega))
        (by rw [Nat.add_assoc]; exact hstep 146 (by omega)) (by rw [Nat.add_assoc]; exact hstep 147 (by omega))
        (by rw [Nat.add_assoc]; exact hstep 148 (by omega)) (by rw [Nat.add_assoc]; exact hstep 149 (by omega))
        (by dsimp only; rw [hdi_z]; exact hm10_out) fun mz hmz => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]; dsimp only at hmz; rw [hdi_z] at hmz
      refine step_jmp_lbl (hstep 150 (by omega)) hl_done' ?_
      refine eventually_weaken _ _ _ _ ?_
        (point_add_done_core hk (t0 := t) (lpoly := lpoly) (llone := llone) (ra := ra) (res := .zero)
          (hrsp_z _ hgbr_sp_bv _) hs10_df_eq (by dsimp only [sv, sp, sp_b]; ecancel using hmz))
      rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
      refine ⟨hpc', .zero, ?_, hrsp', hdf', hsaved', by ecancel using hm'⟩
      rw [hPQ0]; exact jacobianRep_zero
  ·
    have hzf_f : st_br.zf = false := by rw [hzf_br', decide_eq_false_iff_not]; exact hcond
    refine step_jnz_taken (hstep 136 (by omega)) hl_proc' hzf_f ?_
    have hbr : raw1.Z = .zero ∨ raw2.Z = .zero ∨
        raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
        raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) ≠ 0 := by
      by_cases h1 : raw1.Z = .zero
      · exact Or.inl h1
      · by_cases h2 : raw2.Z = .zero
        · exact Or.inr (Or.inl h2)
        · right; right
          have hc1f : c1 = false := by dsimp only [c1]; exact decide_eq_false h1
          have hc2f : c2 = false := by dsimp only [c2]; exact decide_eq_false h2
          have hHne : H_or ≠ 0#64 := fun h => hcond ⟨h, by simp [hc1f, hc2f]⟩
          have hHnz : H ≠ .zero := fun h => hHne ((EccAlgebra.limbs6_or64_eq_zero_iff H).mpr h)
          rw [← hU1m', ← hHm']
          exact fun h => hHnz ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hHc).mp h)
    have hm10_p : s10.dmem =⋆
        RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
        Owned 8 (sp_b + 960#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At (sp_b + 96#64) H ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆
        Limbs6At (sp_b + 240#64) Z2Z2 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆
        Limbs6At (sp_b + 384#64) U2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆
        Limbs6At (sp_b + 528#64) s528 ⋆ Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) s624 ⋆
        Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
        Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆
        JacAt t.regs.rdi.toBitVec old ⋆ R_out := by
      dsimp only [F_top] at hm10
      have h1 := sep_lift_right
        (R := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
          Owned 8 (sp_b + 960#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At (sp_b + 96#64) H ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆
          Limbs6At (sp_b + 240#64) Z2Z2 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆
          Limbs6At (sp_b + 384#64) U2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆
          Limbs6At (sp_b + 528#64) s528 ⋆ Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) s624 ⋆
          Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
          Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z)
        hp_out (by ecancel using hm10)
      ecancel using h1
    refine eventually_weaken _ _ _ _ ?_
      (point_add_proceed_core hk ops.toAffineFieldOps hv (t0 := t) (ra := ra)
        hrep1 hrep2 hbr hHc hRc hU1c hS1c hU1m' hS1m' hHm' hRm'
        hgbr_sp_bv halign_b hs10_df_eq
        (by rw [hs10_z_eq]; exact hzr0)
        (by rw [hs10_z_eq]; exact hzr5)
        (by rw [hs10_z_eq]; exact hzr4)
        hm10_p)
    rintro st ⟨hpc', res, hrep', hrsp', hdf', hsaved', hm'⟩
    exact ⟨hpc', res, hrep', hrsp', hdf', hsaved', by ecancel using hm'⟩

theorem ecp_nistz384_point_add_nohw_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_nohw.length = AsmE.point_add_nohw)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_nohw.length = AsmE.point_double_nohw)
    (ops    : FieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsNohw.proceed  = prog.toExecutable.labels.label? pointAddLabelsNohw.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsNohw.double   = prog.toExecutable.labels.label? pointAddLabelsNohw.double   := by rfl)
    (hl_done : L.label? pointAddLabelsNohw.done     = prog.toExecutable.labels.label? pointAddLabelsNohw.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsNohw.dblShort = prog.toExecutable.labels.label? pointAddLabelsNohw.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core (pointAddProg_nohw_eq.symm ▸ hk) (pointDoubleProg_nohw_eq.symm ▸ hk_dbl)
      ops validMulReg_nohw
      hrep1 hrep2 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in1 := JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in2 := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_out := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (fun _ h => by ecancel using h) (fun _ h => by ecancel using h) (fun _ h => by ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_nohw_inplace_a_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_nohw.length = AsmE.point_add_nohw)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_nohw.length = AsmE.point_double_nohw)
    (ops    : FieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsNohw.proceed  = prog.toExecutable.labels.label? pointAddLabelsNohw.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsNohw.double   = prog.toExecutable.labels.label? pointAddLabelsNohw.double   := by rfl)
    (hl_done : L.label? pointAddLabelsNohw.done     = prog.toExecutable.labels.label? pointAddLabelsNohw.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsNohw.dblShort = prog.toExecutable.labels.label? pointAddLabelsNohw.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, heq, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core (pointAddProg_nohw_eq.symm ▸ hk) (pointDoubleProg_nohw_eq.symm ▸ hk_dbl)
      ops validMulReg_nohw
      hrep1 hrep2 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (R_in1 := JacAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (R_in2 := JacAt t.regs.rdi.toBitVec raw1 ⋆ R)
      (R_out := JacAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (fun _ h => by rw [← heq]; ecancel using h)
      (fun _ h => by ecancel using h) (fun _ h => by ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_nohw_inplace_b_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_nohw.length = AsmE.point_add_nohw)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_nohw.length = AsmE.point_double_nohw)
    (ops    : FieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsNohw.proceed  = prog.toExecutable.labels.label? pointAddLabelsNohw.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsNohw.double   = prog.toExecutable.labels.label? pointAddLabelsNohw.double   := by rfl)
    (hl_done : L.label? pointAddLabelsNohw.done     = prog.toExecutable.labels.label? pointAddLabelsNohw.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsNohw.dblShort = prog.toExecutable.labels.label? pointAddLabelsNohw.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, heq, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core (pointAddProg_nohw_eq.symm ▸ hk) (pointDoubleProg_nohw_eq.symm ▸ hk_dbl)
      ops validMulReg_nohw
      hrep1 hrep2 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec raw2 ⋆ R)
      (R_in1 := JacAt t.regs.rdi.toBitVec raw2 ⋆ R)
      (R_in2 := JacAt t.regs.rsi.toBitVec raw1 ⋆ R)
      (R_out := JacAt t.regs.rsi.toBitVec raw1 ⋆ R)
      (fun _ h => by ecancel using h)
      (fun _ h => by rw [← heq]; ecancel using h)
      (fun _ h => by ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_nohw_alias_ab_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_nohw.length = AsmE.point_add_nohw)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_nohw.length = AsmE.point_double_nohw)
    (ops    : FieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsNohw.proceed  = prog.toExecutable.labels.label? pointAddLabelsNohw.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsNohw.double   = prog.toExecutable.labels.label? pointAddLabelsNohw.double   := by rfl)
    (hl_done : L.label? pointAddLabelsNohw.done     = prog.toExecutable.labels.label? pointAddLabelsNohw.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsNohw.dblShort = prog.toExecutable.labels.label? pointAddLabelsNohw.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, heq, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core (pointAddProg_nohw_eq.symm ▸ hk) (pointDoubleProg_nohw_eq.symm ▸ hk_dbl)
      ops validMulReg_nohw
      hrep1 hrep1 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in1 := JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in2 := JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_out := JacAt t.regs.rsi.toBitVec raw1 ⋆ R)
      (fun _ h => by ecancel using h)
      (fun _ h => by rw [← heq]; ecancel using h)
      (fun _ h => by ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_nohw_inplace_ab_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_nohw.length = AsmE.point_add_nohw)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_nohw.length = AsmE.point_double_nohw)
    (ops    : FieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsNohw.proceed  = prog.toExecutable.labels.label? pointAddLabelsNohw.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsNohw.double   = prog.toExecutable.labels.label? pointAddLabelsNohw.double   := by rfl)
    (hl_done : L.label? pointAddLabelsNohw.done     = prog.toExecutable.labels.label? pointAddLabelsNohw.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsNohw.dblShort = prog.toExecutable.labels.label? pointAddLabelsNohw.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, heq1, heq2, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core (pointAddProg_nohw_eq.symm ▸ hk) (pointDoubleProg_nohw_eq.symm ▸ hk_dbl)
      ops validMulReg_nohw
      hrep1 hrep1 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ R)
      (R_in1 := R) (R_in2 := R) (R_out := R)
      (fun _ h => by rw [← heq1]; exact h)
      (fun _ h => by rw [← heq2]; exact h)
      (fun _ h => h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_adx_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_adx.length = AsmE.point_add_adx)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_adx.length = AsmE.point_double_adx)
    (ops    : FieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsAdx.proceed  = prog.toExecutable.labels.label? pointAddLabelsAdx.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsAdx.double   = prog.toExecutable.labels.label? pointAddLabelsAdx.double   := by rfl)
    (hl_done : L.label? pointAddLabelsAdx.done     = prog.toExecutable.labels.label? pointAddLabelsAdx.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsAdx.dblShort = prog.toExecutable.labels.label? pointAddLabelsAdx.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core (pointAddProg_adx_eq.symm ▸ hk) (pointDoubleProg_adx_eq.symm ▸ hk_dbl)
      ops validMulReg_adx
      hrep1 hrep2 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in1 := JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in2 := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_out := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (fun _ h => by ecancel using h) (fun _ h => by ecancel using h) (fun _ h => by ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_adx_inplace_a_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_adx.length = AsmE.point_add_adx)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_adx.length = AsmE.point_double_adx)
    (ops    : FieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsAdx.proceed  = prog.toExecutable.labels.label? pointAddLabelsAdx.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsAdx.double   = prog.toExecutable.labels.label? pointAddLabelsAdx.double   := by rfl)
    (hl_done : L.label? pointAddLabelsAdx.done     = prog.toExecutable.labels.label? pointAddLabelsAdx.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsAdx.dblShort = prog.toExecutable.labels.label? pointAddLabelsAdx.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, heq, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core (pointAddProg_adx_eq.symm ▸ hk) (pointDoubleProg_adx_eq.symm ▸ hk_dbl)
      ops validMulReg_adx
      hrep1 hrep2 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (R_in1 := JacAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (R_in2 := JacAt t.regs.rdi.toBitVec raw1 ⋆ R)
      (R_out := JacAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (fun _ h => by rw [← heq]; ecancel using h)
      (fun _ h => by ecancel using h) (fun _ h => by ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_adx_inplace_b_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_adx.length = AsmE.point_add_adx)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_adx.length = AsmE.point_double_adx)
    (ops    : FieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsAdx.proceed  = prog.toExecutable.labels.label? pointAddLabelsAdx.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsAdx.double   = prog.toExecutable.labels.label? pointAddLabelsAdx.double   := by rfl)
    (hl_done : L.label? pointAddLabelsAdx.done     = prog.toExecutable.labels.label? pointAddLabelsAdx.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsAdx.dblShort = prog.toExecutable.labels.label? pointAddLabelsAdx.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, heq, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core (pointAddProg_adx_eq.symm ▸ hk) (pointDoubleProg_adx_eq.symm ▸ hk_dbl)
      ops validMulReg_adx
      hrep1 hrep2 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec raw2 ⋆ R)
      (R_in1 := JacAt t.regs.rdi.toBitVec raw2 ⋆ R)
      (R_in2 := JacAt t.regs.rsi.toBitVec raw1 ⋆ R)
      (R_out := JacAt t.regs.rsi.toBitVec raw1 ⋆ R)
      (fun _ h => by ecancel using h)
      (fun _ h => by rw [← heq]; ecancel using h)
      (fun _ h => by ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_adx_alias_ab_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_adx.length = AsmE.point_add_adx)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_adx.length = AsmE.point_double_adx)
    (ops    : FieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsAdx.proceed  = prog.toExecutable.labels.label? pointAddLabelsAdx.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsAdx.double   = prog.toExecutable.labels.label? pointAddLabelsAdx.double   := by rfl)
    (hl_done : L.label? pointAddLabelsAdx.done     = prog.toExecutable.labels.label? pointAddLabelsAdx.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsAdx.dblShort = prog.toExecutable.labels.label? pointAddLabelsAdx.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, heq, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core (pointAddProg_adx_eq.symm ▸ hk) (pointDoubleProg_adx_eq.symm ▸ hk_dbl)
      ops validMulReg_adx
      hrep1 hrep1 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in1 := JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in2 := JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_out := JacAt t.regs.rsi.toBitVec raw1 ⋆ R)
      (fun _ h => by ecancel using h)
      (fun _ h => by rw [← heq]; ecancel using h)
      (fun _ h => by ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_adx_inplace_ab_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_adx.length = AsmE.point_add_adx)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_adx.length = AsmE.point_double_adx)
    (ops    : FieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsAdx.proceed  = prog.toExecutable.labels.label? pointAddLabelsAdx.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsAdx.double   = prog.toExecutable.labels.label? pointAddLabelsAdx.double   := by rfl)
    (hl_done : L.label? pointAddLabelsAdx.done     = prog.toExecutable.labels.label? pointAddLabelsAdx.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsAdx.dblShort = prog.toExecutable.labels.label? pointAddLabelsAdx.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, heq1, heq2, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core (pointAddProg_adx_eq.symm ▸ hk) (pointDoubleProg_adx_eq.symm ▸ hk_dbl)
      ops validMulReg_adx
      hrep1 hrep1 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ R)
      (R_in1 := R) (R_in2 := R) (R_out := R)
      (fun _ h => by rw [← heq1]; exact h)
      (fun _ h => by rw [← heq2]; exact h)
      (fun _ h => h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

end P384.PointAdd
