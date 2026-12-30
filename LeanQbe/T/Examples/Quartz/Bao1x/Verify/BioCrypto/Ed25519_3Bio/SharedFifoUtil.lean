/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulSpec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem bv32_even_and_not1)

@[expose] public section

/-! ## 1. Pure Trace Constructors for FIFO & Event Subroutines -/

noncomputable def fifoPop2xLoopTrace (lp : Nat) (fid : FifoId) :
    L32 → IoTr
  | w0 :: w1 :: rest =>
    [(w32 lp, .fifoPop fid w0),
     (w32 (lp + 2), .pure),
     (w32 (lp + 4), .fifoPop fid w1),
     (w32 (lp + 6), .pure),
     (w32 (lp + 8), .pure),
     (w32 (lp + 10), .pure),
     (w32 (lp + 12), .pure)] ++ fifoPop2xLoopTrace lp fid rest
  | _ => []

noncomputable def fifoPop2xTrace (base : Nat) (fid : FifoId) (ws : L32) :
    IoTr :=
  [(w32 base, .pure), (w32 (base + 2), .pure)] ++
  fifoPop2xLoopTrace (base + 4) fid ws ++ [(w32 (base + 18), .pure)]

noncomputable def fifoPush2xLoopTrace (lp : Nat) (fid : FifoId) :
    L32 → IoTr
  | w0 :: w1 :: rest =>
    [(w32 lp, .pure),
     (w32 (lp + 2), .fifoPush fid w0),
     (w32 (lp + 4), .pure),
     (w32 (lp + 6), .fifoPush fid w1),
     (w32 (lp + 8), .pure),
     (w32 (lp + 10), .pure),
     (w32 (lp + 12), .pure)] ++ fifoPush2xLoopTrace lp fid rest
  | _ => []

noncomputable def fifoPush2xTrace (base : Nat) (fid : FifoId) (ws : L32) :
    IoTr :=
  [(w32 base, .pure), (w32 (base + 2), .pure)] ++
  fifoPush2xLoopTrace (base + 4) fid ws ++ [(w32 (base + 18), .pure)]

noncomputable def fifoPush7f2xTrace (base : Nat) (fid : FifoId) (ws : L32) :
    IoTr :=
  [(w32 base, .pure),
   (w32 (base + 2), .fifoPush fid (ws.getD 7 0#32)),
   (w32 (base + 4), .pure),
   (w32 (base + 6), .fifoPush fid (ws.getD 0 0#32)),
   (w32 (base + 8), .pure),
   (w32 (base + 12), .pure),
   (w32 (base + 14), .pure)] ++
  fifoPush2xLoopTrace (base + 20) fid ((ws.drop 1).take 6) ++
  [(w32 (base + 34), .pure)]

noncomputable def fifoPushCLoopTrace (lp : Nat) (fid : FifoId) :
    L32 → IoTr
  | [] => []
  | w :: rest =>
    [(w32 lp, .pure),
     (w32 (lp + 2), .fifoPush fid w),
     (w32 (lp + 4), .pure),
     (w32 (lp + 6), .pure),
     (w32 (lp + 8), .pure)] ++ fifoPushCLoopTrace lp fid rest

noncomputable def fifoPushCTrace (base : Nat) (fid : FifoId) (ws : L32) :
    IoTr :=
  [(w32 base, .pure), (w32 (base + 2), .pure)] ++
  fifoPushCLoopTrace (base + 4) fid ws ++ [(w32 (base + 14), .pure)]

noncomputable def fifoPush7fCTrace (base : Nat) (fid : FifoId) (ws : L32) :
    IoTr :=
  [(w32 base, .pure),
   (w32 (base + 2), .fifoPush fid (ws.getD 7 0#32)),
   (w32 (base + 4), .pure),
   (w32 (base + 6), .pure),
   (w32 (base + 8), .pure)] ++
  fifoPushCLoopTrace (base + 14) fid (ws.take 7) ++
  [(w32 (base + 24), .pure)]

noncomputable def fifoPopCLoopTrace (lp : Nat) (fid : FifoId) :
    L32 → IoTr
  | [] => []
  | w :: rest =>
    [(w32 lp, .fifoPop fid w),
     (w32 (lp + 2), .pure),
     (w32 (lp + 4), .pure),
     (w32 (lp + 6), .pure),
     (w32 (lp + 8), .pure)] ++ fifoPopCLoopTrace lp fid rest

noncomputable def fifoPopCTrace (base : Nat) (fid : FifoId) (ws : L32) :
    IoTr :=
  [(w32 base, .pure), (w32 (base + 2), .pure)] ++
  fifoPopCLoopTrace (base + 4) fid ws ++ [(w32 (base + 14), .pure)]

noncomputable def waitEvTrace (base : Nat) (hasNop : Bool) (mask : W32) :
    IoTr :=
  let o := if hasNop then base + 2 else base
  (if hasNop then [(w32 base, .pure)] else []) ++
  [(w32 o, .pure),
   (w32 (o + 2), .evWait mask),
   (w32 (o + 4), .evClr (mask.extractLsb' 0 24)),
   (w32 (o + 6), .pure)]

noncomputable def c2TblA2Trace : IoTr :=
  [(w32 0x04c8, .pure),
   (w32 0x04cc, .pure),
   (w32 0x04d0, .pure)]

end

/-! ## 2. Generic Loop & Routine Execution Theorems -/

private theorem bv32_add_k_toNat {a : W32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + w32 k).toNat = a.toNat + k := by
  simp_bv
  omega

private theorem bv32_ofNat_dec (n : Nat) (hn : 0 < n) (hlt : n < 2 ^ 32) :
    w32 n + (-1 : Int64).toBitVec.setWidth 32 = w32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    show n + (2 ^ 32 - 1) = 2 ^ 32 + (n - 1) by omega, Nat.add_mod_left]

private theorem bv32_br_back (lp d : Nat) (ofs : Int64) (hEv : lp % 2 = 0) (hLt : lp + d < 0x1000)
    (hofs : (ofs.toBitVec.setWidth 32).toNat = 2 ^ 32 - d) (hd : 0 < d) :
    (w32 (lp + d) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = w32 lp := by
  have hsub : w32 (lp + d) + ofs.toBitVec.setWidth 32 = w32 lp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hofs, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lp + d < 2 ^ 32),
      show lp + d + (2 ^ 32 - d) = 2 ^ 32 + lp by omega, Nat.add_mod_left]
  rw [hsub]
  exact bv32_even_and_not1 hEv (by omega)

private theorem fifoPop2xLoop_exec (c : Fin 3) (lp : Nat) (fid : FifoId)
    (hdec : decodeSLBlock c lp 6 = some
      [(lp, .fifoPop .x14 fid, 2), (lp + 2, .sw .x14 .x12 0, 2),
       (lp + 4, .fifoPop .x14 fid, 2), (lp + 6, .sw .x14 .x12 4, 2),
       (lp + 8, .imm .addi .x12 .x12 8, 2), (lp + 10, .imm .addi .x11 .x11 (-1), 2)])
    (hbr : checkBranchAt c (lp + 12) 1 .x11 .x0 (-12) 2 = true)
    (hLpB : lp + 14 < 0x1000) (hLpEven : lp % 2 = 0) :
    ∀ (n : Nat) (_hn : 0 < n) (_hnLt : n < 2 ^ 32) (ws : L32)
      (_hlen : ws.length = 2 * n) (st : CSt) (im : Imem) (dst : W32),
      isCoreStackRange c dst (2 * n) →
      coreImemLoaded c im → st.trapped = false → st.pendingWb = none →
      st.pc = w32 lp →
      st.regs.X11 = w32 n → st.regs.X12 = dst →
      CoreIoExec (activeCoreId c) (fifoPop2xLoopTrace lp fid ws)
        (fun s m => s = st ∧ m = im)
        (fun s m => m = writeWords im dst ws ∧ coreImemLoaded c m ∧
          s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = w32 (lp + 14) ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = st.regs.X10 ∧
          s.regs.X11 = 0#32 ∧ s.regs.X12 = dst + w32 (8 * n)) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro _ hnLt ws hlen st im dst hdst hload hnt hnp hpc hx11 hx12
    match ws, hlen with
    | w0 :: w1 :: rest, hlen =>
      rcases hdst with ⟨hdLo, hdAl, hdLt⟩
      have hpc12 : w32 lp + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
          w32 (lp + 12) := by
        apply BitVec.eq_of_toNat_eq
        simp_bv
        omega
      have hBrTgt : (w32 (lp + 12) + (-12 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
          w32 lp :=
        bv32_br_back lp 12 (-12) hLpEven (by omega) (by decide) (by decide)
      have hBrFall : w32 (lp + 12) + 2#32 = w32 (lp + 14) := by
        apply BitVec.eq_of_toNat_eq
        simp_bv
        omega
      have hStk0 : isCoreStackAddr c (dst + (0 : Int64).toBitVec.setWidth 32) := by
        rw [i64w3 0 0#32, BitVec.add_zero]
        exact ⟨hdLo, by omega, hdAl⟩
      have hStk4 : isCoreStackAddr c (dst + (4 : Int64).toBitVec.setWidth 32) := by
        rw [i64w3 4 4#32]
        have := bv32_add_k_toNat (a := dst) (k := 4) (by omega)
        exact ⟨by omega, by omega, by omega⟩
      rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, tr, pwb⟩
      dsimp only at hnt hnp hpc hx11 hx12
      subst tr
      subst pwb
      subst hpc
      subst hx11
      subst r12
      let st0 : CSt :=
        ⟨w32 lp,
         ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, w32 (k + 1), dst, r13, r14, r15⟩,
         r26, r27, false, none⟩
      have hBlk := coreIoExec_of_slBlock c lp 6 _ st0 im [w0, w1] hdec hload rfl rfl rfl (by
        dsimp_pre [st0]
        exact ⟨by simp, hStk0, by simp, hStk4, trivial, trivial, trivial⟩)
      dsimp_sl [List.headD, List.tail] at hBlk
      have hTr : fifoPop2xLoopTrace lp fid (w0 :: w1 :: rest) =
          [(w32 lp, .fifoPop fid w0), (w32 (lp + 2), .pure),
           (w32 (lp + 4), .fifoPop fid w1), (w32 (lp + 6), .pure),
           (w32 (lp + 8), .pure), (w32 (lp + 10), .pure)] ++
          ([(w32 (lp + 12), .pure)] ++ fifoPop2xLoopTrace lp fid rest) := by
        simp only [fifoPop2xLoopTrace, List.cons_append, List.nil_append]
      rw [hTr]
      refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
      have hdec1 := bv32_ofNat_dec (k + 1) (by omega) hnLt
      have h0eq := i64w3 0 0#32
      have h4eq := i64w3 4 4#32
      have h8eq := i64w3 8 8#32
      dsimp only [st0] at hs1 hm1
      rw [hpc12, hdec1, h8eq] at hs1
      rw [h0eq, h4eq, BitVec.add_zero] at hm1
      have hBr := coreIoExec_branch c (lp + 12) 1 .x11 .x0 (-12) 2 _ _ s1 m1 hbr hBrTgt hBrFall
        hld1 hnt1 hnp1 (by rw [hs1])
      refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
      rw [hs1] at hs2
      subst m2
      cases k with
      | zero =>
        cases rest with
        | nil =>
          have hs2Eq : s2.pc = w32 (lp + 14) := by
            rw [hs2]
            simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
            rfl
          dsimp only [fifoPop2xLoopTrace]
          exact CoreIoExec.nil fun s m ⟨hs, hm⟩ => by
            subst hs
            subst hm
            rw [hs2, hm1]
            exact ⟨rfl, by rw [← hm1]; exact hld2, rfl, rfl, by rw [← hs2]; exact hs2Eq, rfl, rfl,
              rfl, rfl, rfl⟩
        | cons _ _ => simp at hlen
      | succ k' =>
        rw [Nat.add_sub_cancel] at hs2
        have hNe0 : (w32 (k' + 1) != 0#32) = true := by
          simp only [bne_iff_ne]
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        have hs2Pc : s2.pc = w32 lp := by
          rw [hs2]
          simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get, hNe0]
          rfl
        have hd8 := bv32_add_k_toNat (a := dst) (k := 8) (by omega)
        have hRec := ih (by omega) (by omega) rest (by simp at hlen; omega) s2 m1 (dst + 8#32)
          ⟨by omega, by omega, by omega⟩ hld2 hnt2 hnp2 hs2Pc (by rw [hs2]) (by rw [hs2])
        refine hRec.conseq (fun _ _ h => h) fun sE mE ⟨hmE, hldE, hntE, hnpE, hpcE, hx1E, hx2E,
            hx10E, hx11E, hx12E⟩ => ?_
        have hAdd : dst + 8#32 + w32 (8 * (k' + 1)) =
            dst + w32 (8 * (k' + 1 + 1)) := by
          rw [BitVec.add_assoc]
          exact congrArg (dst + ·)
            (BitVec.eq_of_toNat_eq (by simp_bv; omega))
        have hW : writeWords m1 (dst + 8#32) rest = writeWords im dst (w0 :: w1 :: rest) := by
          rw [hm1]
          dsimp only [writeWords]
          rw [show dst + 4#32 + 4#32 = dst + 8#32 by rw [BitVec.add_assoc]; rfl]
        have hx1' : s2.regs.X1 = r1 := by rw [hs2]
        have hx2' : s2.regs.X2 = r2 := by rw [hs2]
        have hx10' : s2.regs.X10 = r10 := by rw [hs2]
        exact ⟨by rw [hmE, hW], hldE, hntE, hnpE, hpcE, hx1E.trans hx1', hx2E.trans hx2',
          hx10E.trans hx10', hx11E, by rw [hx12E, hAdd]⟩

private theorem fifoPush2xLoop_exec (c : Fin 3) (lp : Nat) (fid : FifoId)
    (hdec : decodeSLBlock c lp 6 = some
      [(lp, .lw .x14 .x12 0, 2), (lp + 2, .fifoPush fid .x14, 2),
       (lp + 4, .lw .x14 .x12 4, 2), (lp + 6, .fifoPush fid .x14, 2),
       (lp + 8, .imm .addi .x12 .x12 8, 2), (lp + 10, .imm .addi .x11 .x11 (-1), 2)])
    (hbr : checkBranchAt c (lp + 12) 1 .x11 .x0 (-12) 2 = true)
    (hLpB : lp + 14 < 0x1000) (hLpEven : lp % 2 = 0) :
    ∀ (n : Nat) (_hn : 0 < n) (_hnLt : n < 2 ^ 32) (ws : L32)
      (st : CSt) (im : Imem) (src : W32),
      isLocalWordRange src (2 * n) → readWords im src (2 * n) = ws →
      coreImemLoaded c im → st.trapped = false → st.pendingWb = none →
      st.pc = w32 lp →
      st.regs.X11 = w32 n → st.regs.X12 = src →
      CoreIoExec (activeCoreId c) (fifoPush2xLoopTrace lp fid ws)
        (fun s m => s = st ∧ m = im)
        (fun s m => m = im ∧ coreImemLoaded c m ∧
          s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = w32 (lp + 14) ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = st.regs.X10 ∧
          s.regs.X11 = 0#32 ∧ s.regs.X12 = src + w32 (8 * n)) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro _ hnLt ws st im src hsrc hws hload hnt hnp hpc hx11 hx12
    have hlen : ws.length = 2 * (k + 1) := by rw [← hws, readWords_length]
    match ws, hlen with
    | w0 :: w1 :: rest, hlen =>
      rcases hsrc with ⟨hsAl, hsLt⟩
      have hRdSplit : readWords im src (2 * (k + 1)) =
          im.readWord (src.extractLsb' 2 10) ::
          im.readWord ((src + 4#32).extractLsb' 2 10) ::
          readWords im (src + 8#32) (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
        dsimp only [readWords]
        rw [show src + 4#32 + 4#32 = src + 8#32 by rw [BitVec.add_assoc]; rfl]
      rw [hRdSplit] at hws
      have hw0 : im.readWord (src.extractLsb' 2 10) = w0 := (List.cons.inj hws).1
      have hw1 : im.readWord ((src + 4#32).extractLsb' 2 10) = w1 :=
        (List.cons.inj (List.cons.inj hws).2).1
      have hrest : readWords im (src + 8#32) (2 * k) = rest :=
        (List.cons.inj (List.cons.inj hws).2).2
      have hpc12 : w32 lp + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
          w32 (lp + 12) := by
        apply BitVec.eq_of_toNat_eq
        simp_bv
        omega
      have hBrTgt : (w32 (lp + 12) + (-12 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
          w32 lp :=
        bv32_br_back lp 12 (-12) hLpEven (by omega) (by decide) (by decide)
      have hBrFall : w32 (lp + 12) + 2#32 = w32 (lp + 14) := by
        apply BitVec.eq_of_toNat_eq
        simp_bv
        omega
      have hLoc0 : isLocalWordAddr (src + (0 : Int64).toBitVec.setWidth 32) := by
        rw [i64w3 0 0#32, BitVec.add_zero]
        exact ⟨by omega, hsAl⟩
      have hLoc4 : isLocalWordAddr (src + (4 : Int64).toBitVec.setWidth 32) := by
        rw [i64w3 4 4#32]
        have := bv32_add_k_toNat (a := src) (k := 4) (by omega)
        exact ⟨by omega, by omega⟩
      rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, tr, pwb⟩
      dsimp only at hnt hnp hpc hx11 hx12
      subst tr
      subst pwb
      subst hpc
      subst hx11
      subst r12
      let st0 : CSt :=
        ⟨w32 lp,
         ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, w32 (k + 1), src, r13, r14, r15⟩,
         r26, r27, false, none⟩
      have hBlk := coreIoExec_of_slBlock c lp 6 _ st0 im [] hdec hload rfl rfl rfl (by
        dsimp_pre [st0]
        exact ⟨hLoc0, trivial, hLoc4, trivial, trivial, trivial, trivial⟩)
      dsimp_sl [st0] at hBlk
      have h0eq := i64w3 0 0#32
      have h4eq := i64w3 4 4#32
      have h8eq := i64w3 8 8#32
      rw [h0eq, h4eq, BitVec.add_zero, hw0, hw1] at hBlk
      have hTr : fifoPush2xLoopTrace lp fid (w0 :: w1 :: rest) =
          [(w32 lp, .pure), (w32 (lp + 2), .fifoPush fid w0),
           (w32 (lp + 4), .pure), (w32 (lp + 6), .fifoPush fid w1),
           (w32 (lp + 8), .pure), (w32 (lp + 10), .pure)] ++
          ([(w32 (lp + 12), .pure)] ++ fifoPush2xLoopTrace lp fid rest) := by
        simp only [fifoPush2xLoopTrace, List.cons_append, List.nil_append]
      rw [hTr]
      refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
      have hdec1 := bv32_ofNat_dec (k + 1) (by omega) hnLt
      rw [hpc12, hdec1, h8eq] at hs1
      subst m1
      have hBr := coreIoExec_branch c (lp + 12) 1 .x11 .x0 (-12) 2 _ _ s1 im hbr hBrTgt hBrFall
        hld1 hnt1 hnp1 (by rw [hs1])
      refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
      rw [hs1] at hs2
      subst m2
      cases k with
      | zero =>
        cases rest with
        | nil =>
          have hs2Eq : s2.pc = w32 (lp + 14) := by
            rw [hs2]
            simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
            rfl
          dsimp only [fifoPush2xLoopTrace]
          exact CoreIoExec.nil fun s m ⟨hs, hm⟩ => by
            subst hs
            subst hm
            rw [hs2]
            exact ⟨rfl, hld2, rfl, rfl, by rw [← hs2]; exact hs2Eq, rfl, rfl, rfl, rfl, rfl⟩
        | cons _ _ => simp at hlen
      | succ k' =>
        rw [Nat.add_sub_cancel] at hs2
        have hNe0 : (w32 (k' + 1) != 0#32) = true := by
          simp only [bne_iff_ne]
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        have hs2Pc : s2.pc = w32 lp := by
          rw [hs2]
          simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get, hNe0]
          rfl
        have hs8 := bv32_add_k_toNat (a := src) (k := 8) (by omega)
        have hRec := ih (by omega) (by omega) rest s2 im (src + 8#32)
          ⟨by omega, by omega⟩ hrest hld2 hnt2 hnp2 hs2Pc (by rw [hs2]) (by rw [hs2])
        refine hRec.conseq (fun _ _ h => h) fun sE mE ⟨hmE, hldE, hntE, hnpE, hpcE, hx1E, hx2E,
            hx10E, hx11E, hx12E⟩ => ?_
        have hAdd : src + 8#32 + w32 (8 * (k' + 1)) =
            src + w32 (8 * (k' + 1 + 1)) := by
          rw [BitVec.add_assoc]
          exact congrArg (src + ·)
            (BitVec.eq_of_toNat_eq (by simp_bv; omega))
        rw [hs2] at hx1E hx2E hx10E
        exact ⟨hmE, hldE, hntE, hnpE, hpcE, hx1E, hx2E, hx10E, hx11E, by rw [hx12E, hAdd]⟩

private theorem fifoPushCLoop_exec (c : Fin 3) (lp : Nat) (fid : FifoId)
    (hdec : decodeSLBlock c lp 4 = some
      [(lp, .lw .x14 .x12 0, 2), (lp + 2, .fifoPush fid .x14, 2),
       (lp + 4, .imm .addi .x12 .x12 4, 2), (lp + 6, .imm .addi .x11 .x11 (-1), 2)])
    (hbr : checkBranchAt c (lp + 8) 1 .x11 .x0 (-8) 2 = true)
    (hLpB : lp + 10 < 0x1000) (hLpEven : lp % 2 = 0) :
    ∀ (n : Nat) (_hn : 0 < n) (_hnLt : n < 2 ^ 32) (ws : L32)
      (st : CSt) (im : Imem) (src : W32),
      isLocalWordRange src n → readWords im src n = ws →
      coreImemLoaded c im → st.trapped = false → st.pendingWb = none →
      st.pc = w32 lp →
      st.regs.X11 = w32 n → st.regs.X12 = src →
      CoreIoExec (activeCoreId c) (fifoPushCLoopTrace lp fid ws)
        (fun s m => s = st ∧ m = im)
        (fun s m => m = im ∧ coreImemLoaded c m ∧
          s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = w32 (lp + 10) ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = st.regs.X10 ∧
          s.regs.X11 = 0#32 ∧ s.regs.X12 = src + w32 (4 * n)) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro _ hnLt ws st im src hsrc hws hload hnt hnp hpc hx11 hx12
    have hlen : ws.length = k + 1 := by rw [← hws, readWords_length]
    match ws, hlen with
    | w0 :: rest, hlen =>
      rcases hsrc with ⟨hsAl, hsLt⟩
      dsimp only [readWords] at hws
      have hw0 : im.readWord (src.extractLsb' 2 10) = w0 := (List.cons.inj hws).1
      have hrest : readWords im (src + 4#32) k = rest := (List.cons.inj hws).2
      have hpc8 : w32 lp + 2#32 + 2#32 + 2#32 + 2#32 = w32 (lp + 8) := by
        apply BitVec.eq_of_toNat_eq
        simp_bv
        omega
      have hBrTgt : (w32 (lp + 8) + (-8 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
          w32 lp :=
        bv32_br_back lp 8 (-8) hLpEven (by omega) (by decide) (by decide)
      have hBrFall : w32 (lp + 8) + 2#32 = w32 (lp + 10) := by
        apply BitVec.eq_of_toNat_eq
        simp_bv
        omega
      have hLoc0 : isLocalWordAddr (src + (0 : Int64).toBitVec.setWidth 32) := by
        rw [i64w3 0 0#32, BitVec.add_zero]
        exact ⟨by omega, hsAl⟩
      rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, tr, pwb⟩
      dsimp only at hnt hnp hpc hx11 hx12
      subst tr
      subst pwb
      subst hpc
      subst hx11
      subst r12
      let st0 : CSt :=
        ⟨w32 lp,
         ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, w32 (k + 1), src, r13, r14, r15⟩,
         r26, r27, false, none⟩
      have hBlk := coreIoExec_of_slBlock c lp 4 _ st0 im [] hdec hload rfl rfl rfl (by
        dsimp_pre [st0]
        exact ⟨hLoc0, trivial, trivial, trivial, trivial⟩)
      dsimp_sl [st0] at hBlk
      rw [i64w3 0 0#32, BitVec.add_zero, hw0] at hBlk
      have hTr : fifoPushCLoopTrace lp fid (w0 :: rest) =
          [(w32 lp, .pure), (w32 (lp + 2), .fifoPush fid w0),
           (w32 (lp + 4), .pure), (w32 (lp + 6), .pure)] ++
          ([(w32 (lp + 8), .pure)] ++ fifoPushCLoopTrace lp fid rest) := by
        simp only [fifoPushCLoopTrace, List.cons_append, List.nil_append]
      rw [hTr]
      refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
      rw [hpc8, bv32_ofNat_dec (k + 1) (by omega) hnLt,
        i64w3 4 4#32] at hs1
      subst m1
      have hBr := coreIoExec_branch c (lp + 8) 1 .x11 .x0 (-8) 2 _ _ s1 im hbr hBrTgt hBrFall
        hld1 hnt1 hnp1 (by rw [hs1])
      refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
      rw [hs1] at hs2
      subst m2
      cases k with
      | zero =>
        cases rest with
        | nil =>
          have hs2Eq : s2.pc = w32 (lp + 10) := by
            rw [hs2]
            simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
            rfl
          dsimp only [fifoPushCLoopTrace]
          exact CoreIoExec.nil fun s m ⟨hs, hm⟩ => by
            subst hs
            subst hm
            rw [hs2]
            exact ⟨rfl, hld2, rfl, rfl, by rw [← hs2]; exact hs2Eq, rfl, rfl, rfl, rfl, rfl⟩
        | cons _ _ => simp at hlen
      | succ k' =>
        rw [Nat.add_sub_cancel] at hs2
        have hNe0 : (w32 (k' + 1) != 0#32) = true := by
          simp only [bne_iff_ne]
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        have hs2Pc : s2.pc = w32 lp := by
          rw [hs2]
          simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get, hNe0]
          rfl
        have hs4 := bv32_add_k_toNat (a := src) (k := 4) (by omega)
        have hRec := ih (by omega) (by omega) rest s2 im (src + 4#32)
          ⟨by omega, by omega⟩ hrest hld2 hnt2 hnp2 hs2Pc (by rw [hs2]) (by rw [hs2])
        refine hRec.conseq (fun _ _ h => h) fun sE mE ⟨hmE, hldE, hntE, hnpE, hpcE, hx1E, hx2E,
            hx10E, hx11E, hx12E⟩ => ?_
        have hAdd : src + 4#32 + w32 (4 * (k' + 1)) =
            src + w32 (4 * (k' + 1 + 1)) := by
          rw [BitVec.add_assoc]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp_bv
          omega
        rw [hs2] at hx1E hx2E hx10E
        exact ⟨hmE, hldE, hntE, hnpE, hpcE, hx1E, hx2E, hx10E, hx11E, by rw [hx12E, hAdd]⟩

private theorem fifoPopCLoop_exec (c : Fin 3) (lp : Nat) (fid : FifoId)
    (hdec : decodeSLBlock c lp 4 = some
      [(lp, .fifoPop .x14 fid, 2), (lp + 2, .sw .x14 .x12 0, 2),
       (lp + 4, .imm .addi .x12 .x12 4, 2), (lp + 6, .imm .addi .x11 .x11 (-1), 2)])
    (hbr : checkBranchAt c (lp + 8) 1 .x11 .x0 (-8) 2 = true)
    (hLpB : lp + 10 < 0x1000) (hLpEven : lp % 2 = 0) :
    ∀ (n : Nat) (_hn : 0 < n) (_hnLt : n < 2 ^ 32) (ws : L32)
      (_hlen : ws.length = n) (st : CSt) (im : Imem) (dst : W32),
      isCoreStackRange c dst n →
      coreImemLoaded c im → st.trapped = false → st.pendingWb = none →
      st.pc = w32 lp →
      st.regs.X11 = w32 n → st.regs.X12 = dst →
      CoreIoExec (activeCoreId c) (fifoPopCLoopTrace lp fid ws)
        (fun s m => s = st ∧ m = im)
        (fun s m => m = writeWords im dst ws ∧ coreImemLoaded c m ∧
          s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = w32 (lp + 10) ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = st.regs.X10 ∧
          s.regs.X11 = 0#32 ∧ s.regs.X12 = dst + w32 (4 * n)) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro _ hnLt ws hlen st im dst hdst hload hnt hnp hpc hx11 hx12
    match ws, hlen with
    | w0 :: rest, hlen =>
      rcases hdst with ⟨hdLo, hdAl, hdLt⟩
      have hpc8 : w32 lp + 2#32 + 2#32 + 2#32 + 2#32 = w32 (lp + 8) := by
        apply BitVec.eq_of_toNat_eq
        simp_bv
        omega
      have hBrTgt : (w32 (lp + 8) + (-8 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
          w32 lp :=
        bv32_br_back lp 8 (-8) hLpEven (by omega) (by decide) (by decide)
      have hBrFall : w32 (lp + 8) + 2#32 = w32 (lp + 10) := by
        apply BitVec.eq_of_toNat_eq
        simp_bv
        omega
      have hStk0 : isCoreStackAddr c (dst + (0 : Int64).toBitVec.setWidth 32) := by
        rw [i64w3 0 0#32, BitVec.add_zero]
        exact ⟨hdLo, by omega, hdAl⟩
      rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, tr, pwb⟩
      dsimp only at hnt hnp hpc hx11 hx12
      subst tr
      subst pwb
      subst hpc
      subst hx11
      subst r12
      let st0 : CSt :=
        ⟨w32 lp,
         ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, w32 (k + 1), dst, r13, r14, r15⟩,
         r26, r27, false, none⟩
      have hBlk := coreIoExec_of_slBlock c lp 4 _ st0 im [w0] hdec hload rfl rfl rfl (by
        dsimp_pre [st0]
        exact ⟨by simp, hStk0, trivial, trivial, trivial⟩)
      dsimp_sl [st0, List.headD, List.tail] at hBlk
      have hTr : fifoPopCLoopTrace lp fid (w0 :: rest) =
          [(w32 lp, .fifoPop fid w0), (w32 (lp + 2), .pure),
           (w32 (lp + 4), .pure), (w32 (lp + 6), .pure)] ++
          ([(w32 (lp + 8), .pure)] ++ fifoPopCLoopTrace lp fid rest) := by
        simp only [fifoPopCLoopTrace, List.cons_append, List.nil_append]
      rw [hTr]
      refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
      rw [hpc8, bv32_ofNat_dec (k + 1) (by omega) hnLt,
        i64w3 4 4#32] at hs1
      rw [i64w3 0 0#32, BitVec.add_zero] at hm1
      have hBr := coreIoExec_branch c (lp + 8) 1 .x11 .x0 (-8) 2 _ _ s1 m1 hbr hBrTgt hBrFall
        hld1 hnt1 hnp1 (by rw [hs1])
      refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
      rw [hs1] at hs2
      subst m2
      cases k with
      | zero =>
        cases rest with
        | nil =>
          have hs2Eq : s2.pc = w32 (lp + 10) := by
            rw [hs2]
            simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
            rfl
          dsimp only [fifoPopCLoopTrace]
          exact CoreIoExec.nil fun s m ⟨hs, hm⟩ => by
            subst hs
            subst hm
            rw [hs2, hm1]
            exact ⟨rfl, by rw [← hm1]; exact hld2, rfl, rfl, by rw [← hs2]; exact hs2Eq, rfl, rfl,
              rfl, rfl, rfl⟩
        | cons _ _ => simp at hlen
      | succ k' =>
        rw [Nat.add_sub_cancel] at hs2
        have hNe0 : (w32 (k' + 1) != 0#32) = true := by
          simp only [bne_iff_ne]
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        have hs2Pc : s2.pc = w32 lp := by
          rw [hs2]
          simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get, hNe0]
          rfl
        have hd4 := bv32_add_k_toNat (a := dst) (k := 4) (by omega)
        have hRec := ih (by omega) (by omega) rest (by simp at hlen; omega) s2 m1 (dst + 4#32)
          ⟨by omega, by omega, by omega⟩ hld2 hnt2 hnp2 hs2Pc (by rw [hs2]) (by rw [hs2])
        refine hRec.conseq (fun _ _ h => h) fun sE mE ⟨hmE, hldE, hntE, hnpE, hpcE, hx1E, hx2E,
            hx10E, hx11E, hx12E⟩ => ?_
        have hAdd : dst + 4#32 + w32 (4 * (k' + 1)) =
            dst + w32 (4 * (k' + 1 + 1)) := by
          rw [BitVec.add_assoc]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp_bv
          omega
        rw [hs2] at hx1E hx2E hx10E
        exact ⟨by rw [hmE, hm1]; rfl, hldE, hntE, hnpE, hpcE, hx1E, hx2E, hx10E, hx11E,
          by rw [hx12E, hAdd]⟩

private theorem fifoPop2xHelper_exec (c : Fin 3) (base : Nat) (fid : FifoId)
    (hH : decodeSLBlock c base 2 = some
      [(base, .bin .add .x12 .x0 .x10, 2), (base + 2, .imm .addi .x11 .x0 4, 2)])
    (hL : decodeSLBlock c (base + 4) 6 = some
      [(base + 4, .fifoPop .x14 fid, 2), (base + 6, .sw .x14 .x12 0, 2),
       (base + 8, .fifoPop .x14 fid, 2), (base + 10, .sw .x14 .x12 4, 2),
       (base + 12, .imm .addi .x12 .x12 8, 2), (base + 14, .imm .addi .x11 .x11 (-1), 2)])
    (hBr : checkBranchAt c (base + 16) 1 .x11 .x0 (-12) 2 = true)
    (hRet : checkRetAt c (base + 18) = true)
    (hB : base + 18 < 0x1000) (hEv : base % 2 = 0)
    (st : CSt) (im : Imem) (dst retPc : W32) (ws : L32)
    (hlen : ws.length = 8) (hdst : isCoreStackRange c dst 8) (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 base)
    (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = dst) :
    CoreIoExec (activeCoreId c) (fifoPop2xTrace base fid ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = writeWords im dst ws ∧ coreImemLoaded c m ∧
        s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = dst) := by
  have hpc4 : w32 base + 2#32 + 2#32 = w32 (base + 4) := by
    apply BitVec.eq_of_toNat_eq
    simp_bv
    omega
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx10
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r10
  let st0 : CSt :=
    ⟨w32 base, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, dst, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have h1 := coreIoExec_of_slBlock c base 2 _ st0 im [] hH hload rfl rfl rfl
    (by dsimp_pre [st0]; exact ⟨trivial, trivial, trivial⟩)
  dsimp_sl [st0] at h1
  dsimp only [fifoPop2xTrace]
  rw [List.append_assoc]
  refine h1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  rw [hpc4, BitVec.zero_add, BitVec.zero_add] at hs1
  subst m1
  have h2 := fifoPop2xLoop_exec c (base + 4) fid hL hBr (by omega) (by omega) 4 (by decide)
    (by decide) ws hlen s1 im dst hdst hld1 hnt1 hnp1 (by rw [hs1])
    (by rw [hs1]; dsimp only; decide) (by rw [hs1])
  refine h2.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx1_2, hx2_2, hx10_2, _, _⟩ => ?_
  have h3 := coreIoExec_ret c (base + 18) s2 m2 hRet hld2 hnt2 hnp2 hpc2
  refine h3.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst hs3
  subst hm3
  rw [hs1] at hx1_2 hx2_2 hx10_2
  exact ⟨hm2, hld3, hnt3, hnp3,
    by
      dsimp only
      rw [hx1_2]
      simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt,
    hx2_2, hx10_2⟩

private theorem fifoPush2xHelper_exec (c : Fin 3) (base : Nat) (fid : FifoId)
    (hH : decodeSLBlock c base 2 = some
      [(base, .bin .add .x12 .x0 .x10, 2), (base + 2, .imm .addi .x11 .x0 4, 2)])
    (hL : decodeSLBlock c (base + 4) 6 = some
      [(base + 4, .lw .x14 .x12 0, 2), (base + 6, .fifoPush fid .x14, 2),
       (base + 8, .lw .x14 .x12 4, 2), (base + 10, .fifoPush fid .x14, 2),
       (base + 12, .imm .addi .x12 .x12 8, 2), (base + 14, .imm .addi .x11 .x11 (-1), 2)])
    (hBr : checkBranchAt c (base + 16) 1 .x11 .x0 (-12) 2 = true)
    (hRet : checkRetAt c (base + 18) = true)
    (hB : base + 18 < 0x1000) (hEv : base % 2 = 0)
    (st : CSt) (im : Imem) (src retPc : W32) (ws : L32)
    (hsrc : isLocalWordRange src 8) (hws : readWords im src 8 = ws) (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 base)
    (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = src) :
    CoreIoExec (activeCoreId c) (fifoPush2xTrace base fid ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧
        s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = src) := by
  have hpc4 : w32 base + 2#32 + 2#32 = w32 (base + 4) := by
    apply BitVec.eq_of_toNat_eq
    simp_bv
    omega
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx10
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r10
  let st0 : CSt :=
    ⟨w32 base, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, src, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have h1 := coreIoExec_of_slBlock c base 2 _ st0 im [] hH hload rfl rfl rfl
    (by dsimp_pre [st0]; exact ⟨trivial, trivial, trivial⟩)
  dsimp_sl [st0] at h1
  dsimp only [fifoPush2xTrace]
  rw [List.append_assoc]
  refine h1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  rw [hpc4, BitVec.zero_add, BitVec.zero_add] at hs1
  subst m1
  have h2 := fifoPush2xLoop_exec c (base + 4) fid hL hBr (by omega) (by omega) 4 (by decide)
    (by decide) ws s1 im src hsrc hws hld1 hnt1 hnp1 (by rw [hs1])
    (by rw [hs1]; dsimp only; decide) (by rw [hs1])
  refine h2.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx1_2, hx2_2, hx10_2, _, _⟩ => ?_
  subst m2
  have h3 := coreIoExec_ret c (base + 18) s2 im hRet hld2 hnt2 hnp2 hpc2
  refine h3.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst hs3
  subst hm3
  rw [hs1] at hx1_2 hx2_2 hx10_2
  exact ⟨rfl, hld3, hnt3, hnp3,
    by
      dsimp only
      rw [hx1_2]
      simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt,
    hx2_2, hx10_2⟩

private theorem fifoPush7f2xHelper_exec (c : Fin 3) (base : Nat) (fid : FifoId)
    (hH : decodeSLBlock c base 6 = some
      [(base, .lw .x14 .x10 28, 2), (base + 2, .fifoPush fid .x14, 2),
       (base + 4, .lw .x14 .x10 0, 2), (base + 6, .fifoPush fid .x14, 2),
       (base + 8, .imm .addi .x12 .x10 4, 4), (base + 12, .imm .addi .x11 .x0 3, 2)])
    (hJ : checkJalAt c (base + 14) .x0 6 2 = true)
    (hL : decodeSLBlock c (base + 20) 6 = some
      [(base + 20, .lw .x14 .x12 0, 2), (base + 22, .fifoPush fid .x14, 2),
       (base + 24, .lw .x14 .x12 4, 2), (base + 26, .fifoPush fid .x14, 2),
       (base + 28, .imm .addi .x12 .x12 8, 2), (base + 30, .imm .addi .x11 .x11 (-1), 2)])
    (hBr : checkBranchAt c (base + 32) 1 .x11 .x0 (-12) 2 = true)
    (hRet : checkRetAt c (base + 34) = true)
    (hB : base + 34 < 0x1000) (hEv : base % 2 = 0)
    (st : CSt) (im : Imem) (src retPc : W32) (ws : L32)
    (hsrc : isLocalWordRange src 8) (hws : readWords im src 8 = ws) (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 base)
    (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = src) :
    CoreIoExec (activeCoreId c) (fifoPush7f2xTrace base fid ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧
        s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = src) := by
  rcases hsrc with ⟨hsAl, hsLt⟩
  have hpc14 : w32 base + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 =
      w32 (base + 14) := by
    apply BitVec.eq_of_toNat_eq
    simp_bv
    omega
  have hJTgt : (w32 (base + 14) + (6 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      w32 (base + 20) := by
    have hadd : w32 (base + 14) + (6 : Int64).toBitVec.setWidth 32 =
        w32 (base + 20) := by
      have h6 : ((6 : Int64).toBitVec.setWidth 32).toNat = 6 := rfl
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, h6, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : base + 14 < 2 ^ 32), show base + 14 + 6 = base + 20 by omega]
    rw [hadd]
    exact bv32_even_and_not1 (by omega) (by omega)
  have hLoc0 : isLocalWordAddr (src + (0 : Int64).toBitVec.setWidth 32) := by
    rw [i64w3 0 0#32, BitVec.add_zero]
    exact ⟨by omega, hsAl⟩
  have hLoc28 : isLocalWordAddr (src + (28 : Int64).toBitVec.setWidth 32) := by
    rw [i64w3 28 28#32]
    have := bv32_add_k_toNat (a := src) (k := 28) (by omega)
    exact ⟨by omega, by omega⟩
  have hw0 : im.readWord (src.extractLsb' 2 10) = ws.getD 0 0#32 := by
    have h1 := congrArg (fun l => l.getD 0 0#32) hws
    simpa only [readWords, List.getD_cons_zero] using h1
  have hw7 : im.readWord ((src + 28#32).extractLsb' 2 10) = ws.getD 7 0#32 := by
    have h1 := readWords_getElem im src 8 7 (by decide) hsLt
    rw [List.getD_eq_getElem?_getD, ← hws,
      List.getElem?_eq_getElem (by rw [readWords_length]; decide), Option.getD_some, h1]
  have hmid : readWords im (src + 4#32) 6 = (ws.drop 1).take 6 := by
    rw [← hws]
    dsimp only [readWords, List.drop, List.take]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx10
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r10
  let st0 : CSt :=
    ⟨w32 base, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, src, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have h1 := coreIoExec_of_slBlock c base 6 _ st0 im [] hH hload rfl rfl rfl (by
    dsimp_pre [st0]
    exact ⟨hLoc28, trivial, hLoc0, trivial, trivial, trivial, trivial⟩)
  dsimp_sl [st0] at h1
  rw [i64w3 28 28#32,
    i64w3 0 0#32, BitVec.add_zero, hw7, hw0] at h1
  have hTr : fifoPush7f2xTrace base fid ws =
      [(w32 base, .pure), (w32 (base + 2), .fifoPush fid (ws.getD 7 0#32)),
       (w32 (base + 4), .pure),
         (w32 (base + 6), .fifoPush fid (ws.getD 0 0#32)),
       (w32 (base + 8), .pure), (w32 (base + 12), .pure)] ++
      ([(w32 (base + 14), .pure)] ++
        (fifoPush2xLoopTrace (base + 20) fid ((ws.drop 1).take 6) ++
          [(w32 (base + 34), .pure)])) := by
    simp only [fifoPush7f2xTrace, List.cons_append, List.nil_append]
  rw [hTr]
  refine h1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  rw [hpc14] at hs1
  subst m1
  have h2 :=
    coreIoExec_jal c (base + 14) .x0 6 2 _ _ s1 im hJ rfl hJTgt hld1 hnt1 hnp1 (by rw [hs1])
  refine h2.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  rw [hs1] at hs2
  dsimp only [X25519_1Bio.setSReg] at hs2
  subst m2
  have hs4 := bv32_add_k_toNat (a := src) (k := 4) (by omega)
  have h3 := fifoPush2xLoop_exec c (base + 20) fid hL hBr (by omega) (by omega) 3 (by decide)
    (by decide) ((ws.drop 1).take 6) s2 im (src + 4#32) ⟨by omega, by omega⟩ hmid
    hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; dsimp only; decide) (by rw [hs2]; rfl)
  refine h3.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx1_3, hx2_3, hx10_3, _, _⟩ => ?_
  subst m3
  have h4 := coreIoExec_ret c (base + 34) s3 im hRet hld3 hnt3 hnp3 hpc3
  refine h4.conseq (fun _ _ h => h) fun s4 m4 ⟨hs4', hm4, hld4, hnt4, hnp4⟩ => ?_
  subst hs4'
  subst hm4
  rw [hs2] at hx1_3 hx2_3 hx10_3
  exact ⟨rfl, hld4, hnt4, hnp4,
    by
      dsimp only
      rw [hx1_3]
      simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt,
    hx2_3, hx10_3⟩

private theorem waitEvHelper_exec (c : Fin 3) (base : Nat) (hasNop : Bool)
    (hNop : if hasNop then decodeSLBlock c base 1 = some [(base, .nop, 2)] else True)
    (hM1 : decodeSLBlock c (if hasNop then base + 2 else base) 1 =
      some [((if hasNop then base + 2 else base), .bin .add .x27 .x0 .x10, 2)])
    (hW : checkEvWaitAt c ((if hasNop then base + 2 else base) + 2) .x11 2 = true)
    (hC : decodeSLBlock c ((if hasNop then base + 2 else base) + 4) 1 =
      some [((if hasNop then base + 2 else base) + 4, .evClr .x10, 2)])
    (hRet : checkRetAt c ((if hasNop then base + 2 else base) + 6) = true)
    (hB : base + 8 < 0x1000)
    (st : CSt) (im : Imem) (mask32 retPc : W32)
    (hMaskNe0 : mask32 ≠ 0#32) (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 base)
    (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = mask32) :
    CoreIoExec (activeCoreId c) (waitEvTrace base hasNop mask32)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧
        s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = mask32 ∧
          s.regs.X12 = st.regs.X12) := by
  let o := if hasNop then base + 2 else base
  have hoB : o + 6 < 0x1000 := by
    cases hasNop <;> simp_ite [o] <;> omega
  have hBody : ∀ (s0 : CSt), coreImemLoaded c im → s0.pc = w32 o →
      s0.trapped = false → s0.pendingWb = none →
      s0.regs.X1 = retPc → s0.regs.X2 = st.regs.X2 →
      s0.regs.X10 = mask32 → s0.regs.X12 = st.regs.X12 →
      CoreIoExec (activeCoreId c)
        [(w32 o, .pure),
         (w32 (o + 2), .evWait mask32),
         (w32 (o + 4), .evClr (mask32.extractLsb' 0 24)),
         (w32 (o + 6), .pure)]
        (fun s m => s = s0 ∧ m = im)
        (fun s m => m = im ∧ coreImemLoaded c m ∧
          s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = mask32 ∧
            s.regs.X12 = st.regs.X12) := by
    intro s0 hld0 hpc0 hnt0 hnp0 hx1_0 hx2_0 hx10_0 hx12_0
    have hpc2 : w32 o + 2#32 = w32 (o + 2) := by
      apply BitVec.eq_of_toNat_eq
      simp_bv
      omega
    have hpc4 : w32 (o + 4) + 2#32 = w32 (o + 6) := by
      apply BitVec.eq_of_toNat_eq
      simp_bv
      omega
    rcases s0 with ⟨p0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hpc0 hnt0 hnp0 hx1_0 hx2_0 hx10_0 hx12_0
    subst tr
    subst pwb
    subst hpc0
    subst r1
    subst r10
    let sa : CSt :=
      ⟨w32 o, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, mask32, r11, r12, r13, r14, r15⟩,
       r26, r27, false, none⟩
    have h1 := coreIoExec_of_slBlock c o 1 _ sa im [] hM1 hld0 rfl rfl rfl
      (by dsimp_pre [sa]; exact ⟨trivial, trivial⟩)
    dsimp_sl [sa] at h1
    change CoreIoExec (activeCoreId c)
      ([(w32 o, .pure)] ++
        ([(w32 (o + 2), .evWait mask32)] ++
          ([(w32 (o + 4), .evClr (mask32.extractLsb' 0 24))] ++
            [(w32 (o + 6), .pure)]))) _ _
    refine h1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    rw [hpc2, BitVec.zero_add] at hs1
    subst m1
    have h2 := coreIoExec_evWait c (o + 2) .x11 2 s1 im hW hld1 hnt1 hnp1 (by rw [hs1])
      (by rw [hs1]; exact hMaskNe0)
    rw [show s1.eventMask = mask32 by rw [hs1]] at h2
    refine h2.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    rcases hs2 with ⟨v, hs2⟩
    rw [hs1] at hs2
    dsimp_sreg at hs2
    rw [show o + 2 + 2 = o + 4 by omega] at hs2
    subst m2
    have h3 := coreIoExec_of_slBlock c (o + 4) 1 _ s2 im [] hC hld2 hnt2 hnp2 (by rw [hs2])
      (by dsimp_pre; exact ⟨trivial, trivial⟩)
    dsimp_sl at h3
    rw [show s2.regs.X10 = mask32 by rw [hs2]] at h3
    refine h3.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
    rw [hs2, hpc4] at hs3
    subst m3
    have h4 := coreIoExec_ret c (o + 6) s3 im hRet hld3 hnt3 hnp3 (by rw [hs3])
    refine h4.conseq (fun _ _ h => h) fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
    subst hs4
    subst hm4
    rw [hs3]
    exact ⟨rfl, hld4, rfl, rfl,
      by dsimp only; simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt,
      hx2_0, rfl, hx12_0⟩
  cases hasNop
  · dsimp only [waitEvTrace, o, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hBody ⊢
    exact hBody st hload hpc hnt hnp hx1 rfl hx10 rfl
  · dsimp only [waitEvTrace, o, ↓reduceIte] at hNop hBody ⊢
    have hpc2 : w32 base + 2#32 = w32 (base + 2) := by
      apply BitVec.eq_of_toNat_eq
      simp_bv
      omega
    have h0 := coreIoExec_of_slBlock c base 1 _ st im [] hNop hload hnt hnp hpc
      (by dsimp_pre; exact ⟨trivial, trivial⟩)
    dsimp_sl at h0
    refine h0.bind fun s0 m0 ⟨hs0, hm0, hld0, hnt0, hnp0⟩ => ?_
    subst m0
    exact hBody s0 hld0 (by rw [hs0]; dsimp only; rw [hpc, hpc2]; rfl) hnt0 hnp0
      (by rw [hs0]; exact hx1)
      (by rw [hs0]) (by rw [hs0]; exact hx10) (by rw [hs0])

@[expose] public section

/-! ## 3. Concrete Certified Executors for All Core 0, Core 1, & Core 2 Helpers -/

theorem c0_pop_x16_exec (st : CSt) (im : Imem) (dst retPc : W32)
    (ws : L32) (hlen : ws.length = 8) (hdst : isCoreStackRange 0 dst 8)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 0 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x055e) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = dst) :
    CoreIoExec (activeCoreId 0) (fifoPop2xTrace 0x055e ⟨0, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = writeWords im dst ws ∧ coreImemLoaded 0 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = dst) :=
  fifoPop2xHelper_exec 0 0x055e ⟨0, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    st im dst retPc ws hlen hdst hretEven hload hnt hnp hpc hx1 hx10

theorem c0_push_x17_exec (st : CSt) (im : Imem) (src retPc : W32)
    (ws : L32) (hsrc : isLocalWordRange src 8) (hws : readWords im src 8 = ws)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 0 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x0572) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = src) :
    CoreIoExec (activeCoreId 0) (fifoPush2xTrace 0x0572 ⟨1, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 0 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = src) :=
  fifoPush2xHelper_exec 0 0x0572 ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    st im src retPc ws hsrc hws hretEven hload hnt hnp hpc hx1 hx10

theorem c0_push_x18_7f_exec (st : CSt) (im : Imem) (src retPc : W32)
    (ws : L32) (hsrc : isLocalWordRange src 8) (hws : readWords im src 8 = ws)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 0 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x0586) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = src) :
    CoreIoExec (activeCoreId 0) (fifoPush7f2xTrace 0x0586 ⟨2, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 0 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = src) :=
  fifoPush7f2xHelper_exec 0 0x0586 ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    st im src retPc ws hsrc hws hretEven hload hnt hnp hpc hx1 hx10

theorem c0_push_x18_exec (st : CSt) (im : Imem) (src retPc : W32)
    (ws : L32) (hsrc : isLocalWordRange src 8) (hws : readWords im src 8 = ws)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 0 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x0596) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = src) :
    CoreIoExec (activeCoreId 0) (fifoPush2xTrace 0x0596 ⟨2, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 0 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = src) :=
  fifoPush2xHelper_exec 0 0x0596 ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    st im src retPc ws hsrc hws hretEven hload hnt hnp hpc hx1 hx10

theorem c0_pop_x18_exec (st : CSt) (im : Imem) (dst retPc : W32)
    (ws : L32) (hlen : ws.length = 8) (hdst : isCoreStackRange 0 dst 8)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 0 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x05aa) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = dst) :
    CoreIoExec (activeCoreId 0) (fifoPop2xTrace 0x05aa ⟨2, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = writeWords im dst ws ∧ coreImemLoaded 0 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = dst) :=
  fifoPop2xHelper_exec 0 0x05aa ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    st im dst retPc ws hlen hdst hretEven hload hnt hnp hpc hx1 hx10

theorem c0_wait_ev_exec (st : CSt) (im : Imem) (mask32 retPc : W32)
    (hMaskNe0 : mask32 ≠ 0#32) (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 0 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x05be) (hx1 : st.regs.X1 = retPc)
      (hx10 : st.regs.X10 = mask32) :
    CoreIoExec (activeCoreId 0) (waitEvTrace 0x05be false mask32)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 0 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = mask32 ∧ s.regs.X12 = st.regs.X12) :=
  waitEvHelper_exec 0 0x05be false trivial (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide)
    st im mask32 retPc hMaskNe0 hretEven hload hnt hnp hpc hx1 hx10

theorem c1_pop_x17_exec (st : CSt) (im : Imem) (dst retPc : W32)
    (ws : L32) (hlen : ws.length = 8) (hdst : isCoreStackRange 1 dst 8)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 1 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x04aa) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = dst) :
    CoreIoExec (activeCoreId 1) (fifoPop2xTrace 0x04aa ⟨1, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = writeWords im dst ws ∧ coreImemLoaded 1 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = dst) :=
  fifoPop2xHelper_exec 1 0x04aa ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    st im dst retPc ws hlen hdst hretEven hload hnt hnp hpc hx1 hx10

theorem c1_push_x19_7f_exec (st : CSt) (im : Imem) (src retPc : W32)
    (ws : L32) (hsrc : isLocalWordRange src 8) (hws : readWords im src 8 = ws)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 1 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x04be) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = src) :
    CoreIoExec (activeCoreId 1) (fifoPush7f2xTrace 0x04be ⟨3, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 1 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = src) :=
  fifoPush7f2xHelper_exec 1 0x04be ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    st im src retPc ws hsrc hws hretEven hload hnt hnp hpc hx1 hx10

theorem c1_push_x19_exec (st : CSt) (im : Imem) (src retPc : W32)
    (ws : L32) (hsrc : isLocalWordRange src 8) (hws : readWords im src 8 = ws)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 1 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x04ce) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = src) :
    CoreIoExec (activeCoreId 1) (fifoPush2xTrace 0x04ce ⟨3, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 1 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = src) :=
  fifoPush2xHelper_exec 1 0x04ce ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    st im src retPc ws hsrc hws hretEven hload hnt hnp hpc hx1 hx10

theorem c1_pop_x19_exec (st : CSt) (im : Imem) (dst retPc : W32)
    (ws : L32) (hlen : ws.length = 8) (hdst : isCoreStackRange 1 dst 8)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 1 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x04e2) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = dst) :
    CoreIoExec (activeCoreId 1) (fifoPop2xTrace 0x04e2 ⟨3, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = writeWords im dst ws ∧ coreImemLoaded 1 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = dst) :=
  fifoPop2xHelper_exec 1 0x04e2 ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    st im dst retPc ws hlen hdst hretEven hload hnt hnp hpc hx1 hx10

theorem c1_wait_ev_exec (st : CSt) (im : Imem) (mask32 retPc : W32)
    (hMaskNe0 : mask32 ≠ 0#32) (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 1 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x04f6) (hx1 : st.regs.X1 = retPc)
      (hx10 : st.regs.X10 = mask32) :
    CoreIoExec (activeCoreId 1) (waitEvTrace 0x04f6 true mask32)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 1 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = mask32 ∧ s.regs.X12 = st.regs.X12) :=
  waitEvHelper_exec 1 0x04f6 true (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide)
    st im mask32 retPc hMaskNe0 hretEven hload hnt hnp hpc hx1 hx10

theorem c2_push_x18_exec (st : CSt) (im : Imem) (src retPc : W32)
    (ws : L32) (hsrc : isLocalWordRange src 8) (hws : readWords im src 8 = ws)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 2 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x0490) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = src) :
    CoreIoExec (activeCoreId 2) (fifoPushCTrace 0x0490 ⟨2, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 2 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = src) := by
  have hpc4 : w32 0x0490 + 2#32 + 2#32 = w32 0x0494 := by decide
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx10
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r10
  let st0 : CSt :=
    ⟨w32 0x0490, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, src, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have h1 := coreIoExec_of_slBlock 2 0x0490 2
    [(0x0490, .bin .add .x12 .x0 .x10, 2), (0x0492, .imm .addi .x11 .x0 8, 2)]
    st0 im [] (by decide +kernel) hload rfl rfl rfl
    (by dsimp_pre [st0]; exact ⟨trivial, trivial, trivial⟩)
  dsimp_sl [st0] at h1
  dsimp only [fifoPushCTrace]
  rw [List.append_assoc]
  refine h1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  rw [hpc4, BitVec.zero_add, BitVec.zero_add] at hs1
  subst m1
  have h2 := fifoPushCLoop_exec 2 0x0494 ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) 8 (by decide) (by decide) ws s1 im src hsrc hws hld1 hnt1 hnp1
    (by rw [hs1]) (by rw [hs1]; dsimp only; decide) (by rw [hs1])
  refine h2.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx1_2, hx2_2, hx10_2, _, _⟩ => ?_
  subst m2
  have h3 := coreIoExec_ret 2 0x049e s2 im (by decide +kernel) hld2 hnt2 hnp2 hpc2
  refine h3.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst hs3
  subst hm3
  rw [hs1] at hx1_2 hx2_2 hx10_2
  exact ⟨rfl, hld3, hnt3, hnp3,
    by
      dsimp only
      rw [hx1_2]
      simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt,
    hx2_2, hx10_2⟩

theorem c2_push_x18_7f_exec (st : CSt) (im : Imem) (src retPc : W32)
    (ws : L32) (hsrc : isLocalWordRange src 8) (hws : readWords im src 8 = ws)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 2 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x0486) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = src) :
    CoreIoExec (activeCoreId 2) (fifoPush7fCTrace 0x0486 ⟨2, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 2 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = src) := by
  rcases hsrc with ⟨hsAl, hsLt⟩
  have hLoc28 : isLocalWordAddr (src + (28 : Int64).toBitVec.setWidth 32) := by
    rw [i64w3 28 28#32]
    have := bv32_add_k_toNat (a := src) (k := 28) (by omega)
    exact ⟨by omega, by omega⟩
  have hw7 : im.readWord ((src + 28#32).extractLsb' 2 10) = ws.getD 7 0#32 := by
    have h1 := readWords_getElem im src 8 7 (by decide) hsLt
    rw [List.getD_eq_getElem?_getD, ← hws,
      List.getElem?_eq_getElem (by rw [readWords_length]; decide), Option.getD_some, h1]
  have hlo7 : readWords im src 7 = ws.take 7 := by
    rw [← hws]
    dsimp only [readWords, List.take]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx10
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r10
  let st0 : CSt :=
    ⟨w32 0x0486, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, src, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have h1 := coreIoExec_of_slBlock 2 0x0486 4
    [(0x0486, .lw .x14 .x10 28, 2), (0x0488, .fifoPush ⟨2, by decide⟩ .x14, 2),
     (0x048a, .bin .add .x12 .x0 .x10, 2), (0x048c, .imm .addi .x11 .x0 7, 2)]
    st0 im [] (by decide +kernel) hload rfl rfl rfl (by
    dsimp_pre [st0]
    exact ⟨hLoc28, trivial, trivial, trivial, trivial⟩)
  dsimp_sl [st0] at h1
  rw [i64w3 28 28#32, hw7, BitVec.zero_add,
    BitVec.zero_add] at h1
  have hTr : fifoPush7fCTrace 0x0486 ⟨2, by decide⟩ ws =
      [(w32 0x0486, .pure),
        (w32 0x0488, .fifoPush ⟨2, by decide⟩ (ws.getD 7 0#32)),
       (w32 0x048a, .pure), (w32 0x048c, .pure)] ++
      ([(w32 0x048e, .pure)] ++
        (fifoPushCLoopTrace 0x0494 ⟨2, by decide⟩ (ws.take 7) ++
          [(w32 0x049e, .pure)])) := by
    simp only [fifoPush7fCTrace, List.cons_append, List.nil_append]
  rw [hTr]
  refine h1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have h2 := coreIoExec_jal 2 0x048e .x0 6 2 (w32 0x0490) (w32 0x0494)
    s1 im (by decide +kernel) (by decide) (by decide) hld1 hnt1 hnp1
      (by rw [hs1]; dsimp only; decide)
  refine h2.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  rw [hs1] at hs2
  dsimp only [X25519_1Bio.setSReg] at hs2
  subst m2
  have h3 := fifoPushCLoop_exec 2 0x0494 ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) 7 (by decide) (by decide) (ws.take 7) s2 im src ⟨hsAl, by omega⟩ hlo7
    hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; dsimp only; decide) (by rw [hs2])
  refine h3.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx1_3, hx2_3, hx10_3, _, _⟩ => ?_
  subst m3
  have h4 := coreIoExec_ret 2 0x049e s3 im (by decide +kernel) hld3 hnt3 hnp3 hpc3
  refine h4.conseq (fun _ _ h => h) fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst hs4
  subst hm4
  rw [hs2] at hx1_3 hx2_3 hx10_3
  exact ⟨rfl, hld4, hnt4, hnp4,
    by
      dsimp only
      rw [hx1_3]
      simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt,
    hx2_3, hx10_3⟩

theorem c2_pop_x19_exec (st : CSt) (im : Imem) (dst retPc : W32)
    (ws : L32) (hlen : ws.length = 8) (hdst : isCoreStackRange 2 dst 8)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 2 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x04a0) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = dst) :
    CoreIoExec (activeCoreId 2) (fifoPopCTrace 0x04a0 ⟨3, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = writeWords im dst ws ∧ coreImemLoaded 2 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = dst) := by
  have hpc4 : w32 0x04a0 + 2#32 + 2#32 = w32 0x04a4 := by decide
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx10
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r10
  let st0 : CSt :=
    ⟨w32 0x04a0, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, dst, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have h1 := coreIoExec_of_slBlock 2 0x04a0 2
    [(0x04a0, .bin .add .x12 .x0 .x10, 2), (0x04a2, .imm .addi .x11 .x0 8, 2)]
    st0 im [] (by decide +kernel) hload rfl rfl rfl
    (by dsimp_pre [st0]; exact ⟨trivial, trivial, trivial⟩)
  dsimp_sl [st0] at h1
  dsimp only [fifoPopCTrace]
  rw [List.append_assoc]
  refine h1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  rw [hpc4, BitVec.zero_add, BitVec.zero_add] at hs1
  subst m1
  have h2 := fifoPopCLoop_exec 2 0x04a4 ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) 8 (by decide) (by decide) ws hlen s1 im dst hdst hld1 hnt1 hnp1
    (by rw [hs1]) (by rw [hs1]; dsimp only; decide) (by rw [hs1])
  refine h2.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx1_2, hx2_2, hx10_2, _, _⟩ => ?_
  have h3 := coreIoExec_ret 2 0x04ae s2 m2 (by decide +kernel) hld2 hnt2 hnp2 hpc2
  refine h3.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst hs3
  subst hm3
  rw [hs1] at hx1_2 hx2_2 hx10_2
  exact ⟨hm2, hld3, hnt3, hnp3,
    by
      dsimp only
      rw [hx1_2]
      simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt,
    hx2_2, hx10_2⟩

theorem c2_push_x19_exec (st : CSt) (im : Imem) (src retPc : W32)
    (ws : L32) (hsrc : isLocalWordRange src 8) (hws : readWords im src 8 = ws)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 2 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x04b0) (hx1 : st.regs.X1 = retPc) (hx10 : st.regs.X10 = src) :
    CoreIoExec (activeCoreId 2) (fifoPushCTrace 0x04b0 ⟨3, by decide⟩ ws)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 2 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧ s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X10 = src) := by
  have hpc4 : w32 0x04b0 + 2#32 + 2#32 = w32 0x04b4 := by decide
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx10
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r10
  let st0 : CSt :=
    ⟨w32 0x04b0, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, src, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have h1 := coreIoExec_of_slBlock 2 0x04b0 2
    [(0x04b0, .bin .add .x12 .x0 .x10, 2), (0x04b2, .imm .addi .x11 .x0 8, 2)]
    st0 im [] (by decide +kernel) hload rfl rfl rfl
    (by dsimp_pre [st0]; exact ⟨trivial, trivial, trivial⟩)
  dsimp_sl [st0] at h1
  dsimp only [fifoPushCTrace]
  rw [List.append_assoc]
  refine h1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  rw [hpc4, BitVec.zero_add, BitVec.zero_add] at hs1
  subst m1
  have h2 := fifoPushCLoop_exec 2 0x04b4 ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) 8 (by decide) (by decide) ws s1 im src hsrc hws hld1 hnt1 hnp1
    (by rw [hs1]) (by rw [hs1]; dsimp only; decide) (by rw [hs1])
  refine h2.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx1_2, hx2_2, hx10_2, _, _⟩ => ?_
  subst m2
  have h3 := coreIoExec_ret 2 0x04be s2 im (by decide +kernel) hld2 hnt2 hnp2 hpc2
  refine h3.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst hs3
  subst hm3
  rw [hs1] at hx1_2 hx2_2 hx10_2
  exact ⟨rfl, hld3, hnt3, hnp3,
    by
      dsimp only
      rw [hx1_2]
      simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt,
    hx2_2, hx10_2⟩

theorem c2_wait_ev_exec (st : CSt) (im : Imem) (mask32 retPc : W32)
    (hMaskNe0 : mask32 ≠ 0#32) (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 2 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x04c0) (hx1 : st.regs.X1 = retPc)
      (hx10 : st.regs.X10 = mask32) :
    CoreIoExec (activeCoreId 2) (waitEvTrace 0x04c0 false mask32)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 2 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = mask32 ∧ s.regs.X12 = st.regs.X12) :=
  waitEvHelper_exec 2 0x04c0 false trivial (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide)
    st im mask32 retPc hMaskNe0 hretEven hload hnt hnp hpc hx1 hx10

theorem c2_tbl_a2_exec (st : CSt) (im : Imem) (cmd retPc : W32)
    (hretEven : retPc.toNat % 2 = 0) (hload : coreImemLoaded 2 im)
    (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = w32 0x04c8) (hx1 : st.regs.X1 = retPc) (hx14 : st.regs.X14 = cmd) :
    CoreIoExec (activeCoreId 2) c2TblA2Trace
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 2 m ∧
        s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧
        s.regs.X12 = (cmd &&& 0x7ff#32) + 0x72c#32) := by
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx14
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r14
  let st0 : CSt :=
    ⟨w32 0x04c8, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, cmd, r15⟩,
     r26, r27, false, none⟩
  have h1 := coreIoExec_of_slBlock 2 0x04c8 2
    [(0x04c8, .imm .andi .x13 .x14 0x7ff, 4), (0x04cc, .imm .addi .x12 .x13 0x72c, 4)]
    st0 im [] (by decide +kernel) hload rfl rfl rfl
    (by dsimp_pre [st0]; exact ⟨trivial, trivial, trivial⟩)
  dsimp_sl [st0] at h1
  change CoreIoExec (activeCoreId 2)
    ([(w32 0x04c8, .pure), (w32 0x04cc, .pure)] ++
      [(w32 0x04d0, .pure)]) _ _
  refine h1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have h2 :=
    coreIoExec_ret 2 0x04d0 s1 im (by decide +kernel) hld1 hnt1 hnp1
      (by rw [hs1]; dsimp only; decide)
  refine h2.conseq (fun _ _ h => h) fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst hs2
  subst hm2
  rw [hs1]
  exact ⟨rfl, hld2, rfl, rfl,
    by dsimp only; simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt,
    rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
