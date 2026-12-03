/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAigerEnd
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterA
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterB
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterC
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `fd_emit_latch_pairs` (`Proofs/StepMiterD.lean`)

Proves `fd_emit_latch_pairs_wp` (`set_option framecalc.check true`, `<= std3`).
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
    (hNM : s.n_mapped.toNat = fdNMapped rm)
    (hNPiM : s.n_pi_m.toNat = hdr0.I + hdr0.L + rm.nFree)
    (hNGM : s.n_gates_m.toNat = hdr0.A + hdr1.A)
    (hRmLen : s.rmap_len.toNat = rmapBs.length)
    (hRmNw : s.rmap_len ≠ 0#64 →
      s.rmap_ptr ≠ 0#64 ∧ s.rmap_ptr.toNat + s.rmap_len.toNat < 2 ^ 64)
    (hCec64 : cec2Bs.length < 2 ^ 64)
    (hL0Len : lnxt0.length = hdr0.L) (hL1Len : lnxt1.length = hdr1.L)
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
  let baseOff := 20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O
  have hRmWf' : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat := by simpa [hI0, hL0, hL1] using hRmWf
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
          List.drop_eq_nil_of_le (by dsimp only [baseOff]; omega), by simp [u32sLE], ?_⟩
        framecalc using hm0
    · fsteps_nogrp
      · tactic =>
          have hiLt : i.toNat < hdr1.L := by
            have : i < s.L1 := ‹_›; rw [BitVec.lt_def, hL1] at this; exact this
          have hIAdd : (i + 1).toNat = i.toNat + 1 := by
            have := s.L1.isLt; c0_bv_omega [hL1, hiLt]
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
                    ⟨by rw [hIAdd]; omega, by rw [hIAdd]; exact hMk', hMkLe', hLen', hPre',
                     hPost', by rw [hIAdd]; exact hEm', hm''⟩,
                    by rw [hIAdd]; omega⟩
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
                    have hMkLt : m_k.toNat < fdNMapped rm := by
                      have hS := fdCountMapped_succ (k := i.toNat)
                        (by rw [hRmWf.entries_sz]; exact hiLt)
                      have hAdd1 : fdCountMapped rm.entries (i.toNat + 1) = m_k.toNat + 1 := by
                        rw [hS, hMk]
                        cases hE : rm.entries.getD i.toNat .free with
                        | free => exact absurd hE hm1
                        | constVal _ => simp
                        | goldBit _ _ => simp
                      have hLe := fdCountMapped_mono rm.entries (a := i.toNat + 1)
                        (b := rm.entries.size)
                        (by rw [hRmWf.entries_sz]; omega) (Nat.le_refl _)
                      rw [fdCountMapped_full, hAdd1] at hLe
                      omega
                    have hMkAdd : (m_k + 1).toNat = m_k.toNat + 1 := by
                      have := m_k.isLt; c0_bv_omega [hMkLt, hNM]
                    let pair := (fdLatchPairOf g0 g1 rm s.n_pi_m.toNat i.toNat).getD (0, 0)
                    have hPairSome : fdLatchPairOf g0 g1 rm s.n_pi_m.toNat i.toNat = some pair := by
                      dsimp only [pair, fdLatchPairOf]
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
                      let dst := s.work_ptr + 20#64 + 8#64 * BitVec.setWidth 64 s.n_gates_m +
                        8#64 * BitVec.setWidth 64 s.O0 + 8#64 * BitVec.setWidth 64 m_k
                      have hDstEq : dst =
                          s.work_ptr + BitVec.ofNat 64 (baseOff + 8 * m_k.toNat) := by
                        dsimp only [dst, baseOff]
                        have := s.O0.isLt; have := s.n_gates_m.isLt; have := m_k.isLt
                        c0_bv_omega [hO0, hLen, hCec64, hCecNzLen, hMkLt]
                      have hSl := cec2_slice_for_pair (dst := dst)
                        (R := Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                          array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                          array (t := i32) s.remap1_latch
                            (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                          array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆
                          Rtail)
                        (m := m'') (j := m_k.toNat) (total := fdNMapped rm)
                        hMkLt
                        (by
                          rw [hLen]; dsimp only [baseOff] at hCecNzLen ⊢
                          rw [hCecNzLen]; omega)
                          hDstEq (by framecalc using hm'')
                      rcases hSl with ⟨hM0L, hM1L, hmSl⟩
                      have hiLn1 : i.toNat < lnxt1.length := by omega
                      obtain ⟨⟨hl1Eq, hl1Bd⟩, hPairRhs⟩ := fd_emit_latch_rhs_eq hLn1Eq hG1Wf
                        (by rw [hM1, hg1M]) (by rw [hI0, hg0I]) (by rw [hL0, hg0L])
                        (by rw [hA0, hg0A]) hiLn1 hPairSome
                      have hM1Sum : s.M1.toNat = s.I0.toNat + s.L1.toNat + s.A1.toNat := by
                        unfold AigerSeq.M at hg1M; omega
                      have hPiEq1 : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree := by
                        omega
                      have hMaxN1 :
                          s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat := by
                        omega
                      clear hm
                      have hm := hmSl
                      clear hm'' hmSl
                      rw [← fdCtxMem_eq_At] at hm
                      sym =>
                        fstep
                        fsteps_nogrp
                        fcall hRI
                        fsteps_nogrp
                        fcall hWr32
                        fsteps_nogrp
                        fcall hWr32
                        fsteps_nogrp
                        ftactic =>
                              rename_i mPost
                              have hmBack := cec2_rejoin_pair (m := mPost)
                                (m1 := pair.1.toBitVec) (m0 := pair.2.toBitVec)
                                (R := fdCtxMem cx s ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                                  array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                                  array (t := i32) s.remap1_latch
                                    (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                  array (t := i32) s.lnxt0 lnxt0 ⋆
                                  array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail)
                                (by dsimp only [baseOff]; omega :
                                  baseOff + 8 * m_k.toNat + 8 ≤ curCec2.length)
                                hDstEq (by rw [← hPairRhs]; framecalc)
                              rw [fdCtxMem_eq_At] at hmBack
                              have hProps := cec2_write_pair_props
                                (baseOff := baseOff)
                                (mid := u32LE pair.1.toBitVec.toNat ++ u32LE pair.2.toBitVec.toNat)
                                (j := m_k.toNat) (total := fdNMapped rm)
                                hMkLt (by dsimp only [baseOff]; rw [hLen, hCecNzLen]; omega)
                                (by simp [u32LE_len4])
                              rcases hProps with ⟨hL', hPre', hPost', hEm'⟩
                              let nextCec2 := curCec2.take (baseOff + 8 * m_k.toNat) ++
                                (u32LE pair.1.toBitVec.toNat ++ u32LE pair.2.toBitVec.toNat) ++
                                curCec2.drop (baseOff + 8 * m_k.toNat + 8)
                              have hMkStep :
                                  m_k.toNat + 1 = fdCountMapped rm.entries (i.toNat + 1) := by
                                rw [fdCountMapped_succ (by rw [hRmWf.entries_sz]; exact hiLt), hMk]
                                cases hE : rm.entries.getD i.toNat .free with
                                | free => exact absurd hE hm1
                                | constVal _ => simp
                                | goldBit _ _ => simp
                              have hEmNext :
                                  (nextCec2.drop baseOff).take (8 * (m_k.toNat + 1)) =
                                    u32sLE (((List.range (i.toNat + 1)).filterMap
                                      (fdLatchPairOf g0 g1 rm s.n_pi_m.toNat)).flatMap
                                        fun q => [q.1.toNat, q.2.toNat]) := by
                                rw [hEm', hEmit, fd_latchPairs_range_succ, hPairSome,
                                  List.flatMap_append, u32sLE_append]
                                simp [u32sLE, UInt32.toNat_toBitVec, List.flatMap_cons,
                                  List.flatMap_nil]
                              exact ⟨nextCec2, hMkAdd ▸ hMkStep, by omega, hLen ▸ hL', hPre ▸ hPre',
                                hPost ▸ hPost', hMkAdd ▸ hEmNext, by framecalc using hmBack⟩
                    · intro Js_3 hJs_3
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hw0 : w = rmapConst0 := UInt32.eq_of_toBitVec_eq ‹_›
                            have hE : rm.entries.getD i.toNat .free = .constVal false := by
                              unfold Array.getD; rw [hEntryEq, hw0]
                              simp [decodeRMapWord, rmapFree, rmapConst0]
                            have hLhs0 : pair.1 = 0 := by
                              dsimp only [pair, fdLatchPairOf]; simp [hE]
                            exact ⟨by rw [hLhs0]; rfl, by framecalc using hm'⟩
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
                                        dsimp only [pair, fdLatchPairOf]; simp [hE]
                                      exact ⟨by rw [hLhs1]; rfl, by framecalc using hm'⟩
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
                                      have hM0Sum :
                                          s.M0.toNat = s.I0.toNat + s.L0.toNat + s.A0.toNat := by
                                        unfold AigerSeq.M at hg0M; omega
                                      have hPiLe0 : s.I0.toNat + s.L0.toNat ≤ s.n_pi_m.toNat := by
                                        omega
                                      have hMaxN0 :
                                          s.n_pi_m.toNat + 1 + s.A0.toNat < fdCecMaxNodesNat := by
                                        omega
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
                                            refine ⟨hLhsEq'.symm, by framecalc using hm⟩)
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
                      have hNz : rmapBs.length ≠ 0 := by
                        intro hZ; apply hrZ; apply BitVec.eq_of_toNat_eq; simp [hRmLen, hZ]
                      have hEq := (parseRMap_destruct_some hNz hRmap).1
                      omega
                    have hrd' := fdRd32At_drop_zero rmapBs (16 + 4 * i.toNat) hOff
                    rw [hrd'] at hrd
                    have hW32 : fdRd32At (rmapBs.drop (16 + 4 * i.toNat)) 0 = w := by
                      cases hrd; rfl
                    have hPtr : s.rmap_ptr + 16 + 4 * BitVec.setWidth 64 i =
                        s.rmap_ptr + BitVec.ofNat 64 (16 + 4 * i.toNat) := by
                      have := i.isLt
                      have hRmNw' := hRmNw hrZ
                      c0_bv_omega [hRmLen, hOff, hRmNw'.2]
                    rw [bytesMem_slice s.rmap_ptr rmapBs (off := 16 + 4 * i.toNat)
                      (len := 4) hOff, ← hPtr] at hm
                    have hLd : 4 ≤ ((rmapBs.drop (16 + 4 * i.toNat)).take 4).length := by
                      rw [List.length_take, List.length_drop]; omega
                    sym =>
                      fcall hRd32
                      fsteps_nogrp
                      ftactic =>
                        rw [fdRd32At_take4, hW32]
                        refine ⟨rfl, ?_⟩
                        rw [bytesMem_slice s.rmap_ptr rmapBs (off := 16 + 4 * i.toNat)
                          (len := 4) hOff, ← hPtr]
                        framecalc
      · ftactic =>
          have hiEq : i.toNat = hdr1.L := by
            have : ¬ i.toNat < hdr1.L := by
              intro hlt; apply ‹¬ i < s.L1›; exact BitVec.lt_def.mpr (by omega)
            omega
          have hMkEq : m_k.toNat = fdNMapped rm := by
            rw [hMk, hiEq, ← hRmWf.entries_sz]; exact fdCountMapped_full
          have hNextEq : curCec2 = encodeCecProbOf p := by
            have hCurTake : curCec2.take baseOff = (encodeCecProbOf p).take baseOff := by
              rw [hPre]; exact hTakeP
            have hCurDrop : curCec2.drop baseOff = (encodeCecProbOf p).drop baseOff := by
              have hAllTaken : (curCec2.drop baseOff).length ≤ 8 * fdNMapped rm := by
                rw [List.length_drop]; omega
              rw [← List.take_of_length_le hAllTaken, ← hMkEq, hEmit, hiEq, hLPFin]
              have hBaseG : baseOff = 20 + 8 * (g0.A + g1.A) + 8 * g0.O := by
                dsimp only [baseOff]; rw [hNGM, hg0A, hg1A, hg0O]
              rw [hBaseG]
              exact hDropEnc.symm
            rw [← List.take_append_drop baseOff curCec2, hCurTake, hCurDrop, List.take_append_drop]
          rw [hNextEq] at hm
          exact hm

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
  rcases hInit with
    ⟨⟨_, hHdr0⟩, ⟨_, hHdr1⟩, hRmap, hIEq, hOEq, _hOBd, hM0, hI0, hL0, hO0, hA0,
     hM1, hI1, hL1, hO1, hA1, _hNF, hNM, _hNP, hNPiM, hNGM, hNOM, _hNOBd, hMaxN,
     hCecLen, hCecBs, _hPiLen, _hR1Len, hL0Len, _hO0Len, hL1Len, _hO1Len, hLay⟩
  rcases hLay with ⟨_, _, hRmLen, _, _, _, _, hRmNw, _⟩
  rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, hM0Sum⟩
  rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, hM1Sum⟩
  have hg0M : g0.M = hdr0.M := by unfold AigerSeq.M; rw [hg0I, hg0L, hg0A, hM0Sum]
  have hg1M : g1.M = hdr1.M := by unfold AigerSeq.M; rw [hg1I, hg1L, hg1A, hM1Sum]
  unfold aigerMaxM at hM0Max hM1Max
  have hRmWf := parseRMap_wf hRmap
  have hRmSz' := hRmWf.entries_sz
  have hCec64 : cec2Bs.length < 2 ^ 64 := by rw [hCecBs]; exact s.cec2_len.isLt
  have hEnc := buildStepMiterProb_encode_eq hProb hG0Wf.ands_sz.symm hG1Wf.ands_sz.symm
    (hg1L ▸ hRmSz')
  dsimp only at hEnc
  have hEncLen : (encodeCecProbOf p).length = cec2Bs.length := by
    rw [hEnc.1, hCecBs, hCecLen, hNGM, hNOM, hg0A, hg1A, hg0O]
  let baseOff := 20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O
  let Rtail := fdEmitLatchRtail s cx cec2Bs out0 out1 R
  unfold fdArenaMem at hm; dsimp only at hm
  rw [fdCtxMem_eq_At, ← hI0, ← hL0] at hm
  have hm0 : (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs ⋆
      array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail) m := by
    dsimp only [Rtail, fdEmitLatchRtail]; framecalc using hm
  clear hm
  sym =>
    fsteps_nogrp
    · tactic =>
        have hSum0 : s.O0.toNat + s.n_mapped.toNat = 0 := by
          have hSumEq : (s.O0 + s.n_mapped).toNat = 0 := by
            rw [‹s.O0 + s.n_mapped = 0#32›]; rfl
          rw [BitVec.toNat_add] at hSumEq
          have hOBd' : s.O0.toNat ≤ fdCecMaxOutNat := by omega
          have hNMd' : s.n_mapped.toNat ≤ fdAigerMaxMNat := by
            rw [hNM]; unfold fdNMapped; unfold fdAigerMaxMNat; omega
          have hSumSmall : s.O0.toNat + s.n_mapped.toNat < 2 ^ 32 := by
            unfold fdCecMaxOutNat fdAigerMaxMNat at *; omega
          rwa [Nat.mod_eq_of_lt hSumSmall] at hSumEq
        have hO0Z : hdr0.O = 0 := by omega
        have hNMZ : fdNMapped rm = 0 := by omega
        have hBase20 : baseOff = 20 + 8 * s.n_gates_m.toNat := by dsimp only [baseOff]; omega
        have hCecZLen : cec2Bs.length = baseOff + 8 := by
          rw [hCecBs, hCecLen, hNOM, hO0Z, hNMZ]; dsimp only [baseOff]
          rw [hO0Z]; simp
        let dst := s.work_ptr + 20#64 + 8#64 * BitVec.setWidth 64 s.n_gates_m +
          8#64 * BitVec.setWidth 64 s.O0
        have hDstEq : dst = s.work_ptr + BitVec.ofNat 64 (baseOff + 8 * 0) := by
          dsimp only [dst, baseOff]; have := s.n_gates_m.isLt
          c0_bv_omega [hO0, hO0Z, hCec64, hCecZLen]
        have hSl := cec2_slice_for_pair (dst := dst)
          (R := Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
            array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
            array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
            array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail)
          (m := m) (j := 0) (total := 1) (by decide) (by rw [hCecZLen]; omega) hDstEq
          (by framecalc using hm0)
        rcases hSl with ⟨hM0L, hM1L, hmSl⟩
        sym =>
          fcall hWr32
          fsteps_nogrp
          fcall hWr32
          fsteps_nogrp
          ftactic =>
            rename_i mPost
            have hmBack := cec2_rejoin_pair (m := mPost) (m1 := 0#32) (m0 := 0#32)
              (R := Eq ((toFdCtx s).At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆ Rtail)
              (by rw [hCecZLen]; omega : baseOff + 8 * 0 + 8 ≤ cec2Bs.length)
              hDstEq (by framecalc)
            have hNextEq := fd_emit_latch_zero_next_eq hCecZLen
              (by rw [hBase20, hNGM, hg0A, hg1A])
              hTakeP (hEnc.2.1 (by omega))
            have h0z : (0#32).toNat = 0 := rfl
            dsimp only [baseOff] at hNextEq
            rw [h0z, hNextEq] at hmBack
            refine hQ _ _ rfl ?_
            rw [← fdCtxMem_eq_At, hI0, hL0] at hmBack
            dsimp only [Rtail, fdEmitLatchRtail] at hmBack
            rw [← hEncLen] at hmBack
            unfold fdArenaMem; dsimp only
            framecalc using hmBack
    · tactic =>
        have hSumNz : hdr0.O + fdNMapped rm ≠ 0 := by
          intro hz
          apply ‹¬ s.O0 + s.n_mapped = 0#32›
          apply BitVec.eq_of_toNat_eq
          have hSumSmall : s.O0.toNat + s.n_mapped.toNat < 2 ^ 32 := by
            have : s.O0.toNat ≤ fdCecMaxOutNat := by omega
            have : s.n_mapped.toNat ≤ fdAigerMaxMNat := by
              rw [hNM]; unfold fdNMapped fdAigerMaxMNat; omega
            unfold fdCecMaxOutNat fdAigerMaxMNat at *; omega
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt hSumSmall]
          simp [hO0, hNM, hz]
        have hCecNzLen : cec2Bs.length = baseOff + 8 * fdNMapped rm := by
          rw [hCecBs, hCecLen, hNOM]
          simp only [hSumNz, ↓reduceIte]
          dsimp only [baseOff]; omega
        sym =>
          fsteps_nogrp
          tactic =>
            refine fd_emit_latch_pairs_nz Γ hRd32 hWr32 hRG hRI hRmap hRmWf
              hM0 hI0 hL0 hO0 hA0 hM1 hL1 hA1 hNM hNPiM hNGM hRmLen hRmNw hCec64
              hL0Len hL1Len hLn0Eq hLn1Eq hG0Wf hG1Wf hg0M hg0I hg0L hg0O hg0A
              hg1M hg1I hg1L hg1A hIEq hCecNzLen hTakeP (hEnc.2.2 (by omega))
              (by unfold fdAigerMaxMNat; omega) hMaxN ?_ hm0
            intro mPost hmPost
            refine hQ _ _ rfl ?_
            rw [← fdCtxMem_eq_At, hI0, hL0] at hmPost
            dsimp only [Rtail, fdEmitLatchRtail] at hmPost
            rw [← hEncLen] at hmPost
            unfold fdArenaMem; dsimp only
            framecalc using hmPost

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
