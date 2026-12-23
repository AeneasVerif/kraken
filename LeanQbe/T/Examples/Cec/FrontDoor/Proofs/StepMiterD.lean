/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterCommon
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `fd_emit_latch_pairs` (`Proofs/StepMiterD.lean`)

Proves `fd_emit_latch_pairs_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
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

private theorem bv64_ptr_off_20_8_8_0 (p : BitVec 64) (a b : BitVec 32) :
    p + 20#64 + 8#64 * BitVec.setWidth 64 a + 8#64 * BitVec.setWidth 64 b =
      p + BitVec.ofNat 64 (20 + 8 * a.toNat + 8 * b.toNat + 8 * 0) := by
  rw [cec_bv64_setWidth32_eq_ofNat a, cec_bv64_setWidth32_eq_ofNat b]
  simp [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]

private theorem fdArenaMem_frame_latch (s : FdCtxState) (cx : BitVec 64)
    (rmapBs : List UInt8) (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (R : Mem 64 → Prop) :
    ∃ Rtail,
      ∀ (cec2' : List UInt8),
        cec2'.length = s.cec2_len.toNat →
        (bytesMem s.rmap_ptr rmapBs ⋆
          fdArenaMem s cx cec2' piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) =
        (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2' ⋆
          array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆
          array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail) := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  refine ⟨region (s.work_ptr + BitVec.ofNat 64 s.cec2_len.toNat) (off - s.cec2_len.toNat) ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R, ?_⟩
  intro cec2' hCL
  unfold fdArenaMem; dsimp only [off, szPi, szR1, szL0, szO0, scrEnd]
  rw [hCL, fdCtxMem_eq_At]
  sep_perm

private theorem fd_latch_sum0_facts {o0 nm : BitVec 32} {hdrO nMap : Nat} {L1 : BitVec 32}
    (hEq0 : o0 + nm = 0#32) (hO0 : o0.toNat = hdrO) (hNM : nm.toNat = nMap)
    (hOBd : hdrO ≤ fdCecMaxOutNat) (hMapLe : nMap ≤ L1.toNat) (hL1Max : L1.toNat ≤ 0x03FFFFFE) :
    hdrO = 0 ∧ nMap = 0 := by
  have hSumEq : (o0 + nm).toNat = 0 := by rw [hEq0]; rfl
  unfold fdCecMaxOutNat at hOBd
  rw [BitVec.toNat_add, hO0, hNM, Nat.mod_eq_of_lt (by omega)] at hSumEq
  exact ⟨by omega, by omega⟩

private theorem fd_rmap_off_le {i l p len : Nat} (hi : i < l) (h : len = 16 + 4 * l + 8 * p) :
    16 + 4 * i + 4 ≤ len := by omega

private theorem fd_latch_sumnz_facts {o0 nm : BitVec 32} {hdrO nMap : Nat}
    (hNe0 : ¬ o0 + nm = 0#32) (hO0 : o0.toNat = hdrO) (hNM : nm.toNat = nMap) :
    hdrO + nMap ≠ 0 := by
  intro hz
  apply hNe0; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hO0, hNM, hz]; rfl

private theorem bv64_ptr_off_20_8_8_8 (p : BitVec 64) (a b c : BitVec 32) :
    p + 20#64 + 8#64 * BitVec.setWidth 64 a + 8#64 * BitVec.setWidth 64 b +
        8#64 * BitVec.setWidth 64 c =
      p + BitVec.ofNat 64 (20 + 8 * a.toNat + 8 * b.toNat + 8 * c.toNat) := by
  rw [cec_bv64_setWidth32_eq_ofNat a, cec_bv64_setWidth32_eq_ofNat b,
    cec_bv64_setWidth32_eq_ofNat c]
  simp [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]

private def fdEmitLatchNzExpr {L : List Ty → Type} (cx : BitVec 64) (s : FdCtxState) :
    Expr Val L [] :=
  Expr.group (sig := [([i32, i32] : List Ty)])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_ (op2 (.add i64) (Arg.var cx) (Arg.imm 164)) fun p_1 =>
            Expr.load i32 (Arg.var p_1.fst) fun ld =>
              Expr.let_ (op2 (.cmp .ult i32 .bool (by rfl)) (Arg.var p.fst) (Arg.var ld))
                fun p_2 =>
                Expr.jnz (Arg.var p_2.fst)
                  (Expr.group (sig := [([i32] : List Ty)])
                    (fun Js_1 =>
                      Blocks.cons
                        (fun p_3 =>
                          Expr.group (sig := [([i32] : List Ty)])
                            (fun Js_2 =>
                              Blocks.cons
                                (fun p_4 =>
                                  Expr.let_ (op2 (.add i32) (Arg.var p.fst) (Arg.imm 1))
                                    fun p =>
                                    Expr.jump Js.fst (Arg.var p.fst, Arg.var p_4.fst, PUnit.unit))
                                Blocks.nil)
                            fun Js =>
                            Expr.let_ (op2 (.cmp .ne i32 .bool (by rfl))
                              (Arg.var p_3.fst) (Arg.imm 4294967295)) fun p_4 =>
                              Expr.jnz (Arg.var p_4.fst)
                                (Expr.group (sig := [([i32] : List Ty)])
                                  (fun Js_2 =>
                                    Blocks.cons
                                      (fun p_5 =>
                                        Expr.let_ (op1 (.zext 32 64) (Arg.var p.fst)) fun p_6 =>
                                          Expr.let_ (op2 (.mul i64) (Arg.var p_6.fst) (Arg.imm 4))
                                            fun p_7 =>
                                            Expr.let_ (op2 (.add i64) (Arg.var s.lnxt1)
                                              (Arg.var p_7.fst)) fun p_8 =>
                                              Expr.load i32 (Arg.var p_8.fst) fun ld =>
                                                Expr.call "fd_remap_impl_lit" (as := [i64, i32])
                                                  (bs := [i32]) (Arg.var cx, Arg.var ld, PUnit.unit)
                                                  fun p_9 =>
                                                  Expr.let_ (op1 (.zext 32 64) (Arg.var p.snd.fst))
                                                    fun p_10 =>
                                                    Expr.let_ (op2 (.mul i64) (Arg.imm 8)
                                                      (Arg.var p_10.fst)) fun p_11 =>
                                                      Expr.let_ (op2 (.add i64)
                                                        (Arg.var (s.work_ptr + 20#64 +
                                                          8#64 * BitVec.setWidth 64 s.n_gates_m +
                                                          8#64 * BitVec.setWidth 64 s.O0))
                                                        (Arg.var p_11.fst)) fun p_12 =>
                                                        Expr.call "fd_wr32" (as := [i64, i32])
                                                          (bs := []) (Arg.var p_12.fst,
                                                            Arg.var p_5.fst, PUnit.unit) fun p_13 =>
                                                          Expr.let_ (op2 (.add i64)
                                                            (Arg.var p_12.fst) (Arg.imm 4))
                                                            fun p_14 =>
                                                            Expr.call "fd_wr32" (as := [i64, i32])
                                                              (bs := []) (Arg.var p_14.fst,
                                                                Arg.var p_9.fst, PUnit.unit)
                                                              fun p_15 =>
                                                              Expr.let_ (op2 (.add i32)
                                                                (Arg.var p.snd.fst) (Arg.imm 1))
                                                                fun p => Expr.jump Js.fst
                                                                  (Arg.var p.fst, PUnit.unit))
                                      Blocks.nil)
                                  fun Js =>
                                  Expr.let_ (op2 (.cmp .eq i32 .bool (by rfl))
                                    (Arg.var p_3.fst) (Arg.imm 4294967294)) fun p =>
                                    Expr.jnz (Arg.var p.fst)
                                      (Expr.jump Js.fst (Arg.imm 0, PUnit.unit))
                                      (Expr.group (sig := [([i32] : List Ty)])
                                        (fun Js_2 =>
                                          Blocks.cons (fun p => Expr.jump Js.fst
                                            (Arg.var p.fst, PUnit.unit)) Blocks.nil)
                                        fun Js =>
                                        Expr.let_ (op2 (.cmp .eq i32 .bool (by rfl))
                                          (Arg.var p_3.fst) (Arg.imm 4294967293)) fun p =>
                                          Expr.jnz (Arg.var p.fst)
                                            (Expr.jump Js.fst (Arg.imm 1, PUnit.unit))
                                            (Expr.let_ (op2 (.lshr i32) (Arg.var p_3.fst)
                                              (Arg.imm 1)) fun p =>
                                              Expr.let_ (op1 (.zext 32 64) (Arg.var p.fst))
                                                fun p =>
                                                Expr.let_ (op2 (.mul i64) (Arg.var p.fst)
                                                  (Arg.imm 4)) fun p =>
                                                  Expr.let_ (op2 (.add i64) (Arg.var s.lnxt0)
                                                    (Arg.var p.fst)) fun p =>
                                                    Expr.load i32 (Arg.var p.fst) fun ld =>
                                                      Expr.call "fd_remap_gold_lit"
                                                        (as := [i64, i32]) (bs := [i32])
                                                        (Arg.var cx, Arg.var ld, PUnit.unit)
                                                        fun p =>
                                                        Expr.let_ (op2 (.and i32)
                                                          (Arg.var p_3.fst) (Arg.imm 1)) fun p_5 =>
                                                          Expr.let_ (op2 (.xor i32)
                                                            (Arg.var p.fst) (Arg.var p_5.fst))
                                                            fun p => Expr.jump Js.fst
                                                              (Arg.var p.fst, PUnit.unit))))
                                (Expr.jump Js.fst (Arg.var p.snd.fst, PUnit.unit)))
                        Blocks.nil)
                    fun Js =>
                    Expr.let_ (op2 (.add i64) (Arg.var cx) (Arg.imm 56)) fun p_3 =>
                      Expr.load i64 (Arg.var p_3.fst) fun ld =>
                        Expr.let_ (op2 (.cmp .eq i64 .bool (by rfl)) (Arg.var ld) (Arg.imm 0))
                          fun p_4 =>
                          Expr.jnz (Arg.var p_4.fst)
                            (Expr.let_ (op2 (.mul i32) (Arg.imm 2) (Arg.var p.fst)) fun p =>
                              Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
                            (Expr.let_ (op2 (.add i64) (Arg.var s.rmap_ptr) (Arg.imm 16))
                              fun p_5 =>
                              Expr.let_ (op1 (.zext 32 64) (Arg.var p.fst)) fun p =>
                                Expr.let_ (op2 (.mul i64) (Arg.imm 4) (Arg.var p.fst)) fun p =>
                                  Expr.let_ (op2 (.add i64) (Arg.var p_5.fst) (Arg.var p.fst))
                                    fun p =>
                                    Expr.call "fd_rd32" (as := [i64]) (bs := [i32])
                                      (Arg.var p.fst, PUnit.unit) fun p =>
                                      Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                  (Expr.ret PUnit.unit))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, PUnit.unit))

private theorem fd_emit_latch_pairs_nz (Γ : Env)
    (hRd32 : Γ.Has "fd_rd32" fdRd32Spec)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec)
    {cx : BitVec 64} {s : FdCtxState} {rmapBs cec2Bs : List UInt8}
    {lnxt0 lnxt1 : List (BitVec 32)} {hdr0 hdr1 : AigerHdr} {rm : RMap} {p : CecProb}
    {g0 g1 : AigerSeq} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hRmap : parseRMap rmapBs hdr0.I hdr0.L hdr1.L = some rm)
    (hRmWf : rm.Wf hdr0.I hdr0.L hdr1.L)
    (hM0 : s.M0.toNat = hdr0.M) (hI0 : s.I0.toNat = hdr0.I) (hL0 : s.L0.toNat = hdr0.L)
    (hO0 : s.O0.toNat = hdr0.O) (hA0 : s.A0.toNat = hdr0.A)
    (hM1 : s.M1.toNat = hdr1.M) (hL1 : s.L1.toNat = hdr1.L) (hA1 : s.A1.toNat = hdr1.A)
    (_hNM : s.n_mapped.toNat = fdNMapped rm)
    (hNPiM : s.n_pi_m.toNat = hdr0.I + hdr0.L + rm.nFree)
    (hNGM : s.n_gates_m.toNat = hdr0.A + hdr1.A)
    (hRmLen : s.rmap_len.toNat = rmapBs.length)
    (_hRmNw : s.rmap_len ≠ 0#64 →
      s.rmap_ptr ≠ 0#64 ∧ s.rmap_ptr.toNat + s.rmap_len.toNat < 2 ^ 64)
    (_hCec64 : cec2Bs.length < 2 ^ 64)
    (_hL0Len : lnxt0.length = hdr0.L) (hL1Len : lnxt1.length = hdr1.L)
    (hLn0Eq : lnxt0 = g0.latchNext.toList.map UInt32.toBitVec)
    (hLn1Eq : lnxt1 = g1.latchNext.toList.map UInt32.toBitVec)
    (hG0Wf : g0.Wf) (hG1Wf : g1.Wf)
    (hg0M : g0.M = hdr0.M) (hg0I : g0.I = hdr0.I) (hg0L : g0.L = hdr0.L)
    (hg0O : g0.O = hdr0.O) (hg0A : g0.A = hdr0.A)
    (hg1M : g1.M = hdr1.M) (hg1I : g1.I = hdr1.I) (hg1L : g1.L = hdr1.L) (hg1A : g1.A = hdr1.A)
    (hIEq : hdr0.I = hdr1.I)
    (hCecNzLen : cec2Bs.length = 20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O + 8 * fdNMapped rm)
    (hTakeP : cec2Bs.take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) =
      (encodeCecProbOf p).take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O))
    (hDropEnc : (encodeCecProbOf p).drop (20 + 8 * (g0.A + g1.A) + 8 * g0.O) =
      u32sLE (((List.range g1.L).filterMap
        (fdLatchPairOf g0 g1 rm (g0.I + g0.L + rm.nFree))).flatMap
          fun q => [q.1.toNat, q.2.toNat]))
    (hM1Max : hdr1.L ≤ fdAigerMaxMNat)
    (hMaxN : s.n_pi_m.toNat + 1 + s.n_gates_m.toNat < fdCecMaxNodesNat)
    (hQ : ∀ m', (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
      bytesMem s.work_ptr (encodeCecProbOf p) ⋆
      array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail) m' → Q () m')
    (hm0 : (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆
      array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail) m) :
    wp Γ Q X (fdEmitLatchNzExpr cx s) m := by
  obtain ⟨baseOff, hBaseDef⟩ : ∃ bo, bo = 20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O := ⟨_, rfl⟩
  have hCecBaseEq : cec2Bs.length = baseOff + 8 * fdNMapped rm := by
    rw [hBaseDef]; exact hCecNzLen
  have hRmWf' : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat := by simpa [hI0, hL0, hL1] using hRmWf
  have hM0Sum : s.M0.toNat = s.I0.toNat + s.L0.toNat + s.A0.toNat := by
    unfold AigerSeq.M at hg0M; rw [hM0, hI0, hL0, hA0, ← hg0M, hg0I, hg0L, hg0A]
  have hM1Sum : s.M1.toNat = s.I0.toNat + s.L1.toNat + s.A1.toNat := by
    unfold AigerSeq.M at hg1M; rw [hM1, hI0, hIEq, hL1, hA1, ← hg1M, hg1I, hg1L, hg1A]
  have hPiEq1 : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree := by
    rw [hNPiM, hI0, hL0]
  have hPiLe0 : s.I0.toNat + s.L0.toNat ≤ s.n_pi_m.toNat := by
    rw [hPiEq1]; exact Nat.le_add_right _ _
  have hMaxN1 : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat := by
    rwa [hA0, hA1, ← hNGM]
  have hMaxN0 : s.n_pi_m.toNat + 1 + s.A0.toNat < fdCecMaxNodesNat :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) hMaxN1
  have hLPFin : ((List.range hdr1.L).filterMap (fdLatchPairOf g0 g1 rm s.n_pi_m.toNat)) =
      ((List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm (g0.I + g0.L + rm.nFree))) := by
    rw [hg0I, hg0L, ← hNPiM, hg1L]
  unfold fdEmitLatchNzExpr
  sym =>
    floop (i : BitVec 32) (m_k : BitVec 32) ghost (curCec2 : List UInt8)
      inv
        (hI : i.toNat ≤ hdr1.L)
        (hMk : m_k.toNat = fdCountMapped rm.entries i.toNat)
        (hMkLe : m_k.toNat ≤ fdNMapped rm)
        (hLen : curCec2.length = cec2Bs.length)
        (hPre : curCec2.take baseOff = cec2Bs.take baseOff)
        (hPost : curCec2.drop (baseOff + 8 * fdNMapped rm) = [])
        (hEmit : (curCec2.drop baseOff).take (8 * m_k.toNat) =
          u32sLE (((List.range i.toNat).filterMap
            (fdLatchPairOf g0 g1 rm s.n_pi_m.toNat)).flatMap
              fun q => [q.1.toNat, q.2.toNat]))
      mem (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr curCec2 ⋆
        array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
        array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
        array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail)
      decreasing (hdr1.L - i.toNat)
    · fsteps_nogrp
      ftactic =>
        refine ⟨cec2Bs, Nat.zero_le _, rfl, Nat.zero_le _, rfl, rfl,
          List.drop_eq_nil_of_le (Nat.le_of_eq hCecBaseEq), by simp [u32sLE], ?_⟩
        fperm hm0
    · fsteps_nogrp
      · tactic =>
          have hiLt : i.toNat < hdr1.L := hL1 ▸ BitVec.lt_def.mp ‹i < s.L1›
          have hIAdd : (i + 1).toNat = i.toNat + 1 :=
            bv32_add1_toNat (Nat.lt_of_le_of_lt (hL1 ▸ hiLt) s.L1.isLt)
          obtain ⟨w, hwZ, hwNz, hEntryEq⟩ :=
            fd_emit_latch_rmap_word (s := s) hRmLen hRmap hRmWf hM1Max hiLt
          refine wp_join_group (ts := [i32])
            (fun (w32, ()) m' =>
              w32 = w.toBitVec ∧
              (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                bytesMem s.work_ptr curCec2 ⋆
                array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail) m')
            ?_ ?_
          · rintro _ ⟨w32, ⟨⟩⟩ m' ⟨hw32, hm'⟩
            subst w32
            refine wp_join_group (ts := [i32])
              (fun (mk', ()) m'' =>
                ∃ nextCec2 : List UInt8,
                  mk'.toNat = fdCountMapped rm.entries (i.toNat + 1) ∧
                  mk'.toNat ≤ fdNMapped rm ∧
                  nextCec2.length = cec2Bs.length ∧
                  nextCec2.take baseOff = cec2Bs.take baseOff ∧
                  nextCec2.drop (baseOff + 8 * fdNMapped rm) = [] ∧
                  (nextCec2.drop baseOff).take (8 * mk'.toNat) =
                    u32sLE (((List.range (i.toNat + 1)).filterMap
                      (fdLatchPairOf g0 g1 rm s.n_pi_m.toNat)).flatMap
                        fun q => [q.1.toNat, q.2.toNat]) ∧
                  (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                    bytesMem s.work_ptr nextCec2 ⋆
                    array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                    array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                    array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆
                    Rtail) m'')
              ?_ ?_
            · rintro _ ⟨mk', ⟨⟩⟩ m'' ⟨nextCec2, hMk', hMkLe', hLen', hPre', hPost', hEm', hm''⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ⟨nextCec2,
                    ⟨by rw [hIAdd]; exact Nat.succ_le_of_lt hiLt,
                     by rw [hIAdd]; exact hMk', hMkLe', hLen', hPre',
                     hPost', by rw [hIAdd]; exact hEm', hm''⟩,
                    by rw [hIAdd]; exact cec_sub_succ_lt hiLt⟩
            · intro Js_2 hJs_2
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hwNeF : w ≠ rmapFree := fun h => by
                      apply ‹¬ w.toBitVec = 4294967295#32›; exact congrArg UInt32.toBitVec h
                    have hbf : (w == rmapFree) = false := beq_false_of_ne hwNeF
                    have hm1 : rm.entries.getD i.toNat .free ≠ .free := by
                      unfold Array.getD; rw [hEntryEq]
                      simp only [decodeRMapWord, hbf, Bool.false_eq_true, ↓reduceIte]
                      split
                      · intro h; cases h
                      · split <;> (intro h; cases h)
                    have hMkStep : m_k.toNat + 1 = fdCountMapped rm.entries (i.toNat + 1) := by
                      rw [fdCountMapped_succ (by rw [hRmWf.entries_sz]; exact hiLt), hMk]
                      cases hE : rm.entries.getD i.toNat .free with
                      | free => exact absurd hE hm1
                      | constVal _ => simp
                      | goldBit _ _ => simp
                    have hMkLt : m_k.toNat < fdNMapped rm := by
                      have hLe := fdCountMapped_mono rm.entries (a := i.toNat + 1)
                        (b := rm.entries.size)
                        (hRmWf.entries_sz.symm ▸ Nat.succ_le_of_lt hiLt) (Nat.le_refl _)
                      rw [fdCountMapped_full, ← hMkStep] at hLe
                      exact hLe
                    have hNMapLeL1 : fdNMapped rm ≤ hdr1.L := by
                      unfold fdNMapped; rw [hRmWf.entries_sz]; exact Nat.sub_le _ _
                    have hMkAdd : (m_k + 1).toNat = m_k.toNat + 1 :=
                      bv32_add1_toNat (Nat.lt_of_le_of_lt
                        (Nat.le_trans hMkLt hNMapLeL1) (hL1 ▸ s.L1.isLt))
                    obtain ⟨pair, hPairDef⟩ :
                        ∃ pr, pr = (fdLatchPairOf g0 g1 rm s.n_pi_m.toNat i.toNat).getD (0, 0) :=
                      ⟨_, rfl⟩
                    have hPairSome : fdLatchPairOf g0 g1 rm s.n_pi_m.toNat i.toNat = some pair := by
                      rw [hPairDef]; dsimp only [fdLatchPairOf]
                      cases hE : rm.entries.getD i.toNat .free with
                      | free => exact absurd hE hm1
                      | constVal _ => rfl
                      | goldBit _ _ => rfl
                    refine wp_join_group (ts := [i32])
                      (fun (lhs32, ()) m'' =>
                        lhs32 = pair.1.toBitVec ∧
                        (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                          bytesMem s.work_ptr curCec2 ⋆
                          array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                          array (t := i32) s.remap1_latch
                            (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                          array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆
                          Rtail) m'')
                      ?_ ?_
                    · rintro _ ⟨lhs32, ⟨⟩⟩ m'' ⟨hlhsEq, hm''⟩
                      subst lhs32
                      have hBaseLeCur : baseOff + 8 * fdNMapped rm ≤ curCec2.length :=
                        Nat.le_of_eq (hLen.trans hCecBaseEq).symm
                      have hDstEq :
                          s.work_ptr + 20#64 + 8#64 * BitVec.setWidth 64 s.n_gates_m +
                            8#64 * BitVec.setWidth 64 s.O0 + 8#64 * BitVec.setWidth 64 m_k =
                          s.work_ptr + BitVec.ofNat 64 (baseOff + 8 * m_k.toNat) := by
                        rw [hBaseDef, ← hO0]; exact bv64_ptr_off_20_8_8_8 _ _ _ _
                      obtain ⟨hM0L, hM1L, hmSl⟩ := cec2_slice_for_pair
                        (R := Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                          array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                          array (t := i32) s.remap1_latch
                            (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                          array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆
                          Rtail)
                        (m := m'') (j := m_k.toNat) (total := fdNMapped rm)
                        hMkLt hBaseLeCur hDstEq (by fperm hm'')
                      have hiLn1 : i.toNat < lnxt1.length := hL1Len.symm ▸ hiLt
                      obtain ⟨⟨hl1Eq, hl1Bd⟩, hPairRhs⟩ := fd_emit_latch_rhs_eq hLn1Eq hG1Wf
                        (by rw [hM1, hg1M]) (by rw [hI0, hg0I]) (by rw [hL0, hg0L])
                        (by rw [hA0, hg0A]) hiLn1 hPairSome
                      clear hm
                      have hm := hmSl
                      clear hm'' hmSl
                      rw [← fdCtxMem_eq_At] at hm
                      sym =>
                        fstep; fsteps_nogrp
                        fcall hRI; fsteps_nogrp
                        fcall hWr32; fsteps_nogrp
                        fcall hWr32; fsteps_nogrp
                        ftactic =>
                              rename_i mPost
                              have hPairLe : baseOff + 8 * m_k.toNat + 8 ≤ curCec2.length :=
                                fd_pair_end_le hMkLt hBaseLeCur
                              have hmBack := cec2_rejoin_pair (m := mPost)
                                (m1 := pair.1.toBitVec) (m0 := pair.2.toBitVec)
                                (R := fdCtxMem cx s ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                                  array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                                  array (t := i32) s.remap1_latch
                                    (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                  array (t := i32) s.lnxt0 lnxt0 ⋆
                                  array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail)
                                hPairLe hDstEq (by rw [← hPairRhs]; fperm)
                              rw [fdCtxMem_eq_At] at hmBack
                              obtain ⟨hL', hPre', hPost', hEm'⟩ := cec2_write_pair_props
                                (baseOff := baseOff)
                                (mid := u32LE pair.1.toBitVec.toNat ++ u32LE pair.2.toBitVec.toNat)
                                (j := m_k.toNat) (total := fdNMapped rm)
                                hMkLt hBaseLeCur (by simp [u32LE_len4])
                              obtain ⟨nextCec2, hnDef⟩ : ∃ nc,
                                  nc = curCec2.take (baseOff + 8 * m_k.toNat) ++
                                    (u32LE pair.1.toBitVec.toNat ++ u32LE pair.2.toBitVec.toNat) ++
                                    curCec2.drop (baseOff + 8 * m_k.toNat + 8) := ⟨_, rfl⟩
                              rw [← hnDef] at hmBack hL' hPre' hPost' hEm'
                              have hEmNext :
                                  (nextCec2.drop baseOff).take (8 * (m_k.toNat + 1)) =
                                    u32sLE (((List.range (i.toNat + 1)).filterMap
                                      (fdLatchPairOf g0 g1 rm s.n_pi_m.toNat)).flatMap
                                        fun q => [q.1.toNat, q.2.toNat]) := by
                                rw [hEm', hEmit, fd_latchPairs_range_succ, hPairSome,
                                  List.flatMap_append, u32sLE_append]
                                simp [u32sLE, UInt32.toNat_toBitVec, List.flatMap_cons,
                                  List.flatMap_nil]
                              exact ⟨nextCec2, hMkAdd ▸ hMkStep,
                                hMkAdd ▸ Nat.succ_le_of_lt hMkLt,
                                hLen ▸ hL', hPre ▸ hPre',
                                hPost ▸ hPost', hMkAdd ▸ hEmNext, by fperm hmBack⟩
                    · intro Js_3 hJs_3
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hw0 : w = rmapConst0 := UInt32.eq_of_toBitVec_eq ‹_›
                            have hE : rm.entries.getD i.toNat .free = .constVal false := by
                              unfold Array.getD; rw [hEntryEq, hw0]
                              simp [decodeRMapWord, rmapFree, rmapConst0]
                            have hLhs0 : pair.1 = 0 := by
                              rw [hPairDef]; dsimp only [fdLatchPairOf]; simp [hE]
                            exact ⟨by rw [hLhs0]; rfl, by fperm hm'⟩
                        · tactic =>
                            have hwNe0 : w ≠ rmapConst0 := fun h => by
                              apply ‹¬ w.toBitVec = 4294967294#32›
                              exact congrArg UInt32.toBitVec h
                            have hb0 : (w == rmapConst0) = false := beq_false_of_ne hwNe0
                            refine wp_join_group (ts := [i32])
                              (fun (lhs32, ()) m'' =>
                                lhs32 = pair.1.toBitVec ∧
                                (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                                  bytesMem s.work_ptr curCec2 ⋆
                                  array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                                  array (t := i32) s.remap1_latch
                                    (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                  array (t := i32) s.lnxt0 lnxt0 ⋆
                                  array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail) m'')
                              (fun _ ⟨lhs32, ⟨⟩⟩ m'' ⟨hlhs, hm''⟩ => by
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact ⟨hlhs, hm''⟩)
                              (fun Js3 hJs3 => by
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hw1 : w = rmapConst1 := UInt32.eq_of_toBitVec_eq ‹_›
                                      have hE : rm.entries.getD i.toNat .free = .constVal true := by
                                        unfold Array.getD; rw [hEntryEq, hw1]
                                        simp [decodeRMapWord, rmapFree, rmapConst0, rmapConst1]
                                      have hLhs1 : pair.1 = 1 := by
                                        rw [hPairDef]; dsimp only [fdLatchPairOf]; simp [hE]
                                      exact ⟨by rw [hLhs1]; rfl, by fperm hm'⟩
                                  · tactic =>
                                      have hwNe1 : w ≠ rmapConst1 := fun h => by
                                        apply ‹¬ w.toBitVec = 4294967293#32›
                                        exact congrArg UInt32.toBitVec h
                                      have hb1 : (w == rmapConst1) = false := beq_false_of_ne hwNe1
                                      have hE : rm.entries.getD i.toNat .free =
                                          .goldBit (w >>> 1).toNat ((w &&& 1) != 0) := by
                                        unfold Array.getD; rw [hEntryEq]
                                        simp [decodeRMapWord, hbf, hb0, hb1]
                                      have hIdxBd : (w >>> 1).toNat < s.L0.toNat := by
                                        have hiEnt : i.toNat < rm.entries.size := by
                                          rw [hRmWf'.entries_sz, hL1]; exact hiLt
                                        have hb := hRmWf'.entries_bd i.toNat hiEnt
                                        have hEG : rm.entries[i.toNat]'hiEnt =
                                            .goldBit (w >>> 1).toNat ((w &&& 1) != 0) := by
                                          rw [← hE]; simp [Array.getD, hiEnt]
                                        rw [hEG] at hb; exact hb
                                      have hIdxBdG : (w >>> 1).toNat < g0.L := by
                                        rw [hg0L, ← hL0]; exact hIdxBd
                                      have hIdxEq :
                                          (w.toBitVec >>> (1 : Nat)).toNat = (w >>> 1).toNat := rfl
                                      obtain ⟨hiLn0, hl0Bd, hLhsEq⟩ := fd_emit_latch_gold_lhs
                                        hLn0Eq hG0Wf (by rw [hM0, hg0M]) (by rw [hI0, hg0I])
                                        (by rw [hL0, hg0L]) hIdxBdG hE hPairSome
                                      have hiLn0' :
                                          (w.toBitVec >>> (1 : Nat)).toNat < lnxt0.length := by
                                        rw [hIdxEq]; exact hiLn0
                                      have hElEq :
                                          lnxt0[(w.toBitVec >>> (1 : Nat)).toNat]'hiLn0' =
                                            lnxt0[(w >>> 1).toNat]'hiLn0 := by
                                        congr 1
                                      have hl0Bd' :
                                          (lnxt0[(w.toBitVec >>> (1 : Nat)).toNat].toNat / 2) ≤
                                            s.M0.toNat := by
                                        rw [hElEq]; exact hl0Bd
                                      have hLhsEq' : pair.1.toBitVec =
                                          (remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat
                                            rm.piConsts
                                            (UInt32.ofBitVec
                                              lnxt0[(w.toBitVec >>> (1 : Nat)).toNat])).toBitVec ^^^
                                            (w.toBitVec &&& 1#32) := by
                                        rw [hElEq]; exact hLhsEq
                                      clear hm
                                      have hm := hm'
                                      clear hm'
                                      rw [← fdCtxMem_eq_At] at hm
                                      sym =>
                                        fsteps_nogrp
                                        fcall hRG
                                        · fsteps_nogrp
                                          ftactic =>
                                            rw [fdCtxMem_eq_At] at hm
                                            refine ⟨hLhsEq'.symm, by fperm hm⟩)
                · ftactic =>
                    have hwF : w = rmapFree := UInt32.eq_of_toBitVec_eq ‹w.toBitVec = _›
                    have hFreeEnt : rm.entries.getD i.toNat .free = .free := by
                      unfold Array.getD; rw [hEntryEq, hwF]; simp [decodeRMapWord]
                    have hMkNext : m_k.toNat = fdCountMapped rm.entries (i.toNat + 1) := by
                      rw [fdCountMapped_succ (by rw [hRmWf.entries_sz]; exact hiLt),
                        hFreeEnt, hMk]
                      simp
                    have hEmNext :
                        (curCec2.drop baseOff).take (8 * m_k.toNat) =
                          u32sLE (((List.range (i.toNat + 1)).filterMap
                            (fdLatchPairOf g0 g1 rm s.n_pi_m.toNat)).flatMap
                              fun q => [q.1.toNat, q.2.toNat]) := by
                      rw [fd_latchPairs_range_succ, fdLatchPairOf, hFreeEnt]
                      simpa using hEmit
                    exact ⟨curCec2, hMkNext, hMkLe, hLen, hPre, hPost, hEmNext, hm'⟩
          · intro J hJ
            by_cases hrZ : s.rmap_len = 0#64
            · sym =>
                fsteps_nogrp
                ftactic => exact ⟨(hwZ hrZ) ▸ rfl, hm⟩
            · sym =>
                fsteps_nogrp
                tactic =>
                    have hrd := hwNz hrZ
                    have hOff : 16 + 4 * i.toNat + 4 ≤ rmapBs.length := by
                      have hNz : rmapBs.length ≠ 0 := fun hZ =>
                        hrZ (BitVec.eq_of_toNat_eq (by simp [hRmLen, hZ]))
                      exact fd_rmap_off_le hiLt (parseRMap_destruct_some hNz hRmap).1
                    have hrd' := fdRd32At_drop_zero rmapBs (16 + 4 * i.toNat) hOff
                    rw [hrd'] at hrd
                    have hW32 : fdRd32At (rmapBs.drop (16 + 4 * i.toNat)) 0 = w := by
                      cases hrd; rfl
                    have hPtr : s.rmap_ptr + 16 + 4 * BitVec.setWidth 64 i =
                        s.rmap_ptr + BitVec.ofNat 64 (16 + 4 * i.toNat) :=
                      bv64_ptr_off_16_4 _ _
                    rw [bytesMem_slice s.rmap_ptr rmapBs (off := 16 + 4 * i.toNat)
                      (len := 4) hOff, ← hPtr] at hm
                    have hLd : 4 ≤ ((rmapBs.drop (16 + 4 * i.toNat)).take 4).length := by
                      rw [List.length_take, List.length_drop,
                        Nat.min_eq_left (Nat.le_sub_of_add_le' hOff)]
                      exact Nat.le_refl 4
                    sym =>
                      fcall hRd32
                      fsteps_nogrp
                      ftactic =>
                        rw [fdRd32At_take4, hW32]
                        refine ⟨rfl, ?_⟩
                        rw [bytesMem_slice s.rmap_ptr rmapBs (off := 16 + 4 * i.toNat)
                          (len := 4) hOff, ← hPtr]
                        fperm
      · ftactic =>
          have hiEq : i.toNat = hdr1.L :=
            Nat.le_antisymm hI (Nat.le_of_not_lt
              (hL1 ▸ fun hlt => ‹¬ i < s.L1› (BitVec.lt_def.mpr hlt)))
          have hMkEq : m_k.toNat = fdNMapped rm := by
            rw [hMk, hiEq, ← hRmWf.entries_sz]; exact fdCountMapped_full
          have hNextEq : curCec2 = encodeCecProbOf p := by
            have hCurTake : curCec2.take baseOff = (encodeCecProbOf p).take baseOff := by
              rw [hPre, hBaseDef]; exact hTakeP
            have hCurDrop : curCec2.drop baseOff = (encodeCecProbOf p).drop baseOff := by
              have hAllTaken : (curCec2.drop baseOff).length ≤ 8 * fdNMapped rm := by
                rw [List.length_drop, hLen, hCecBaseEq, Nat.add_sub_cancel_left]
                exact Nat.le_refl _
              rw [← List.take_of_length_le hAllTaken, ← hMkEq, hEmit, hiEq, hLPFin]
              have hBaseG : baseOff = 20 + 8 * (g0.A + g1.A) + 8 * g0.O := by
                rw [hBaseDef, hNGM, hg0A, hg1A, hg0O]
              rw [hBaseG]
              exact hDropEnc.symm
            rw [← List.take_append_drop baseOff curCec2, hCurTake, hCurDrop, List.take_append_drop]
          rw [hNextEq] at hm
          exact hm

/-- Separated-arena FrameCalc V2 WP soundness for `fd_emit_latch_pairs` (independent of `work_cap`
and `ctxPtr` contiguity). -/
public theorem fd_emit_latch_pairs_sep_wp (Γ : Env)
    (hRd32 : Γ.Has "fd_rd32" fdRd32Spec)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec)
    (cx : BitVec 64) (m : Mem 64) (Q : Post []) (X : XPost)
    (s : FdCtxState) (rmapBs cec2Bs : List UInt8) (lnxt0 lnxt1 : List (BitVec 32))
    (hdr0 hdr1 : AigerHdr) (rm : RMap) (p : CecProb) (g0 g1 : AigerSeq) (Rtail : Mem 64 → Prop)
    (_hM0Max : hdr0.M ≤ aigerMaxM) (hM0Sum : hdr0.M = hdr0.I + hdr0.L + hdr0.A)
    (hM1Max : hdr1.M ≤ aigerMaxM) (hM1Sum : hdr1.M = hdr1.I + hdr1.L + hdr1.A)
    (hRmap : parseRMap rmapBs hdr0.I hdr0.L hdr1.L = some rm)
    (hIEq : hdr0.I = hdr1.I) (hOBd : hdr0.O ≤ fdCecMaxOutNat)
    (hM0 : s.M0.toNat = hdr0.M) (hI0 : s.I0.toNat = hdr0.I) (hL0 : s.L0.toNat = hdr0.L)
    (hO0 : s.O0.toNat = hdr0.O) (hA0 : s.A0.toNat = hdr0.A)
    (hM1 : s.M1.toNat = hdr1.M) (hL1 : s.L1.toNat = hdr1.L) (hA1 : s.A1.toNat = hdr1.A)
    (hNM : s.n_mapped.toNat = fdNMapped rm)
    (hNPiM : s.n_pi_m.toNat = hdr0.I + hdr0.L + rm.nFree)
    (hNGM : s.n_gates_m.toNat = hdr0.A + hdr1.A)
    (hNOM : s.n_out_m.toNat = (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm))
    (hMaxN : s.n_pi_m.toNat + 1 + s.n_gates_m.toNat < fdCecMaxNodesNat)
    (hCecLen : s.cec2_len.toNat = 20 + 8 * s.n_gates_m.toNat + 8 * s.n_out_m.toNat)
    (hCecBs : cec2Bs.length = s.cec2_len.toNat)
    (hL0Len : lnxt0.length = hdr0.L) (hL1Len : lnxt1.length = hdr1.L)
    (hRmLen : s.rmap_len.toNat = rmapBs.length)
    (hRmNw : s.rmap_len ≠ 0#64 → s.rmap_ptr ≠ 0#64 ∧ s.rmap_ptr.toNat + s.rmap_len.toNat < 2 ^ 64)
    (hLn0Eq : lnxt0 = g0.latchNext.toList.map UInt32.toBitVec)
    (hLn1Eq : lnxt1 = g1.latchNext.toList.map UInt32.toBitVec)
    (hG0Wf : g0.Wf) (hG1Wf : g1.Wf)
    (hg0I : g0.I = hdr0.I) (hg0L : g0.L = hdr0.L) (hg0O : g0.O = hdr0.O) (hg0A : g0.A = hdr0.A)
    (hg1I : g1.I = hdr1.I) (hg1L : g1.L = hdr1.L) (_hg1O : g1.O = hdr1.O) (hg1A : g1.A = hdr1.A)
    (hProb : buildStepMiterProb g0 g1 rm = some p)
    (hTakeP : cec2Bs.take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) =
      (encodeCecProbOf p).take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O))
    (hm0 : (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆
      array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail) m)
    (hQ : ∀ (cec2Bs' : List UInt8) m',
      cec2Bs' = encodeCecProbOf p →
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs' ⋆
        array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
        array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
        array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail) m' →
      Q () m') :
    Func.wp Γ fd_emit_latch_pairs_body (cx, ()) m Q X := by
  have hg0M : g0.M = hdr0.M := by unfold AigerSeq.M; rw [hg0I, hg0L, hg0A, hM0Sum]
  have hg1M : g1.M = hdr1.M := by unfold AigerSeq.M; rw [hg1I, hg1L, hg1A, hM1Sum]
  unfold aigerMaxM at hM1Max
  have hRmWf := parseRMap_wf hRmap
  have hRmSz' := hRmWf.entries_sz
  have hMapLeL1 : fdNMapped rm ≤ s.L1.toNat := by
    unfold fdNMapped; rw [hRmSz', ← hL1]; exact Nat.sub_le _ _
  have hL1MaxBv : s.L1.toNat ≤ 0x03FFFFFE := by
    rw [hL1]; rw [hM1Sum] at hM1Max
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hM1Max
  have hCec64 : cec2Bs.length < 2 ^ 64 := by rw [hCecBs]; exact s.cec2_len.isLt
  have hEnc := buildStepMiterProb_encode_eq hProb hG0Wf.ands_sz.symm hG1Wf.ands_sz.symm
    (hg1L ▸ hRmSz')
  dsimp only at hEnc
  have hEncLen : (encodeCecProbOf p).length = cec2Bs.length := by
    rw [hEnc.1, hCecBs, hCecLen, hNGM, hNOM, hg0A, hg1A, hg0O]
  obtain ⟨baseOff, hBaseDef⟩ : ∃ bo, bo = 20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O := ⟨_, rfl⟩
  sym =>
    fsteps_nogrp
    · tactic =>
        obtain ⟨hO0Z, hNMZ⟩ :=
          fd_latch_sum0_facts ‹s.O0 + s.n_mapped = 0#32› hO0 hNM hOBd hMapLeL1 hL1MaxBv
        have hBase20 : baseOff = 20 + 8 * s.n_gates_m.toNat := by
          rw [hBaseDef, hO0Z, Nat.mul_zero, Nat.add_zero]
        have hCecZLen : cec2Bs.length = baseOff + 8 := by
          rw [hCecBs, hCecLen, hNOM, hO0Z, hNMZ, hBase20]; simp
        have hDstEq :
            s.work_ptr + 20#64 + 8#64 * BitVec.setWidth 64 s.n_gates_m +
              8#64 * BitVec.setWidth 64 s.O0 =
            s.work_ptr + BitVec.ofNat 64 (baseOff + 8 * 0) := by
          rw [hBaseDef, ← hO0]; exact bv64_ptr_off_20_8_8_0 _ _ _
        obtain ⟨hM0L, hM1L, hmSl⟩ := cec2_slice_for_pair
          (R := Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
            array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
            array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
            array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail)
          (m := m) (j := 0) (total := 1) (by decide)
          (Nat.le_of_eq hCecZLen.symm) hDstEq (by fperm hm0)
        sym =>
          fcall hWr32; fsteps_nogrp
          fcall hWr32; fsteps_nogrp
          ftactic =>
            rename_i mPost
            have hmBack := cec2_rejoin_pair (baseOff := baseOff) (j := 0)
              (m := mPost) (m1 := 0#32) (m0 := 0#32)
              (R := Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail)
              (by rw [Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_eq hCecZLen.symm)
              hDstEq (by fperm)
            have hNextEq := fd_emit_latch_zero_next_eq hCecZLen
              (by rw [hBase20, hNGM, hg0A, hg1A])
              (by rw [hO0Z, Nat.mul_zero, Nat.add_zero, ← hBase20] at hTakeP; exact hTakeP)
              (hEnc.2.1 (by rw [hg0O, hO0Z, hNMZ]))
            simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
              Nat.mul_zero, Nat.add_zero] at hmBack
            rw [hNextEq] at hmBack
            refine hQ _ _ rfl ?_
            rw [hI0, hL0] at hmBack
            fperm hmBack
    · tactic =>
        have hSumNz := fd_latch_sumnz_facts ‹¬ s.O0 + s.n_mapped = 0#32› hO0 hNM
        have hCecNzLen : cec2Bs.length = 20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O +
            8 * fdNMapped rm := by
          rw [hCecBs, hCecLen, hNOM, ite_eq_right_iff.mpr (fun h => absurd h hSumNz),
            Nat.mul_add, ← Nat.add_assoc]
        have hL1Max' : hdr1.L ≤ fdAigerMaxMNat := by
          rw [← hL1]; exact hL1MaxBv
        sym =>
          fsteps_nogrp
          tactic =>
            refine fd_emit_latch_pairs_nz Γ hRd32 hWr32 hRG hRI hRmap hRmWf
              hM0 hI0 hL0 hO0 hA0 hM1 hL1 hA1 hNM hNPiM hNGM hRmLen hRmNw hCec64
              hL0Len hL1Len hLn0Eq hLn1Eq hG0Wf hG1Wf hg0M hg0I hg0L hg0O hg0A
              hg1M hg1I hg1L hg1A hIEq hCecNzLen hTakeP
              (hEnc.2.2 (by rwa [hg0O])) hL1Max' hMaxN ?_ hm0
            intro mPost hmPost
            refine hQ _ _ rfl ?_
            rw [hI0, hL0] at hmPost
            exact hmPost

/-- FrameCalc V2 WP soundness for `fd_emit_latch_pairs`. -/
public theorem fd_emit_latch_pairs_wp (Γ : Env)
    (hRd32 : Γ.Has "fd_rd32" fdRd32Spec)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec) :
    ∀ xs m Q X, fdEmitLatchPairsSpec xs m Q X → Func.wp Γ fd_emit_latch_pairs_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm,
      p, g0, g1, R, hInit, hLn0Eq, hLn1Eq, hG0Wf, hG1Wf,
      hg0I, hg0L, hg0O, hg0A, hg1I, hg1L, hg1O, hg1A, hProb, hTakeP, hm, hQ⟩
  rcases hInit with ⟨⟨hM0Max, hM0Sum⟩, ⟨hM1Max, hM1Sum⟩, t2⟩
  have t6 := t2.2.2.2.2
  have t11 := t6.2.2.2.2.2
  have t17 := t11.2.2.2.2.2.2
  have hCecBs := t17.2.2.2.2.2.2.2.2.1
  have t26 := t17.2.2.2.2.2.2.2.2.2
  have hLay := t26.2.2.2.2.2.2
  have hRmWf := parseRMap_wf t2.1
  have hEnc := buildStepMiterProb_encode_eq hProb hG0Wf.ands_sz.symm hG1Wf.ands_sz.symm
    (hg1L ▸ hRmWf.entries_sz)
  have hEncLen : (encodeCecProbOf p).length = cec2Bs.length := by
    rw [hEnc.1, hCecBs, t17.2.2.2.2.2.2.2.1, t17.2.2.2.1, t17.2.2.2.2.1, hg0A, hg1A, hg0O]
  obtain ⟨Rtail, hFr⟩ := fdArenaMem_frame_latch s cx rmapBs
    (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
    lnxt0 out0 lnxt1 out1 R
  refine fd_emit_latch_pairs_sep_wp Γ hRd32 hWr32 hRG hRI cx m Q X s rmapBs cec2Bs lnxt0 lnxt1
    hdr0 hdr1 rm p g0 g1 Rtail hM0Max hM0Sum hM1Max hM1Sum t2.1 t2.2.1 t2.2.2.2.1
    t6.1 t6.2.1 t6.2.2.1 t6.2.2.2.1 t6.2.2.2.2.1 t11.1 t11.2.2.1 t11.2.2.2.2.1
    t17.1 t17.2.2.1 t17.2.2.2.1 t17.2.2.2.2.1 t17.2.2.2.2.2.2.1 t17.2.2.2.2.2.2.2.1
    hCecBs t26.2.2.1 t26.2.2.2.2.1 hLay.2.2.1 hLay.2.2.2.2.2.2.2.1
    hLn0Eq hLn1Eq hG0Wf hG1Wf hg0I hg0L hg0O hg0A hg1I hg1L hg1O hg1A hProb hTakeP ?_ ?_
  · rw [hFr cec2Bs hCecBs, ← t6.2.1, ← t6.2.2.1] at hm; exact hm
  · intro cec2Bs' m' heq hm'
    subst heq
    exact hQ (encodeCecProbOf p) m' rfl
      ((hFr (encodeCecProbOf p) (hEncLen.trans hCecBs)).symm ▸ hm')

#assert_std3 fd_emit_latch_pairs_sep_wp

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
