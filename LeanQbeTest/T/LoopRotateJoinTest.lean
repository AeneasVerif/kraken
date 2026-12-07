module

import LeanQbe.T.LoopRotateLemmas
import LeanQbe.T.OptFlatLoopLemmas
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Examples.LratBytes
import LeanQbe.T.Examples.Kissat.Plain
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.LoopRotate
meta import LeanQbe.T.OptFlatLoop
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbe.T.Native.Std3Guard

/-!
# Targeted Multi-Test `&&`-Join Loop Rotation Tests (`LoopRotateJoinTest`)

Covers X3 generalized multi-test (`HdrStep.test`) and single-exit-join
(`RotPlan.groupRotJoin`) rotation across PHOAS (`LeanQbe.T.LoopRotate`) and
native `TFlat` (`LeanQbe.T.OptFlatLoop`):

1. `andScanJoinInline`: `while (j > 0 && a[j - 1] > x) { acc += a[j - 1]; j--; }`
   with `.test true` + `.load i64` header, non-trivial `joinMask = [false, true]`,
   `ExitMode.inline`, `t_kernel_rfl` plan + `checkTFlat` + `loopRotateFlat` parity,
   `Func.loopRotate_wf`, and full array-backed `Func.loopRotate_spec`.
2. `wrapJoinAndLoop`: `dir = false` multi-test `&&` loop with `ExitMode.wrap`,
   `joinMask = [true, true]`, and `.call "bump"`, testing `Func.loopRotate_wf`,
   `Func.loopRotate_callsOk`, `checkTFlat`, and `OptFlatLoop.denoteFunc_loopRotateFlat`.
3. `partialJoinAndLoop`: multi-test `&&` join loop with partial tail-edge mode
   (`isPartialMasks hdr contMasks = true`), `t_kernel_rfl`, `Func.loopRotate_wf`,
   `Func.loopRotate_spec`, and `OptFlatLoop.denoteFunc_loopRotateFlat`.
4. Negative & adversarial validator guards: top-level `.store` blocked, mid-header
   `.store` truncates header (`hdrTests = 0`), `> maxJoinHdrTests` capped at `6`,
   and malformed `.groupRotJoin` (`maskSubset` violation) rejected cleanly.
5. Real-corpus `LratBytes` / `Kissat.Plain` sanity and `#assert_std3`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LoopRotateJoinTest

open LeanQbe.T
open LeanQbe.T.LoopRotate
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Plain

mutual
private def firstJoinInfo? :
    RotPlan → Option (Bool × HdrPlan × List (List Bool) × ExitMode × List Bool)
  | .leaf => none
  | .groupRotJoin dir hdr c exitMode jmask _ _ _ _ => some (dir, hdr, c, exitMode, jmask)
  | .letP p | .loadP p | .storeP p | .callP p => firstJoinInfo? p
  | .jnzP t e => firstJoinInfo? t <|> firstJoinInfo? e
  | .groupKeep bs k => firstJoinInfoList? bs <|> firstJoinInfo? k
  | .groupRot _ _ _ _ c e k => firstJoinInfo? c <|> firstJoinInfo? e <|> firstJoinInfo? k

private def firstJoinInfoList? :
    List RotPlan → Option (Bool × HdrPlan × List (List Bool) × ExitMode × List Bool)
  | [] => none
  | p :: ps => firstJoinInfo? p <|> firstJoinInfoList? ps
end

private def hdrTestCount : HdrPlan → Nat
  | [] => 0
  | .test _ :: ss => 1 + hdrTestCount ss
  | _ :: ss => hdrTestCount ss

private theorem toInt_ofNat64 (n : Nat) (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega

private theorem slt_zero_ofNat64 (n : Nat) (hn : n < 2 ^ 63) :
    BitVec.slt 0#64 (BitVec.ofNat 64 n) = decide (0 < n) := by
  by_cases h0 : n = 0
  · subst h0; decide
  · rw [BitVec.slt, show (0#64 : BitVec 64).toInt = 0 by rfl, toInt_ofNat64 n hn]
    have hpos : 0 < n := Nat.pos_of_ne_zero h0
    rw [decide_eq_true hpos, decide_eq_true (by omega)]

/-! ## 1. `andScanJoinInline`: `while (j > 0 && a[j - 1] > x)` (`ExitMode.inline`) -/

/-- `while (j > 0 && a[j - 1] > x) { acc += a[j - 1]; j--; }` via a single exit join. -/
def andScanJoinInline : Func [i64, i64, i64] [i64] := fun _ _ (base, x, j0, ()) =>
  loop1 (ts := [i64, i64])
    (fun loop (j, acc, ()) =>
      .group (sig := [[i64]])
        (fun (_, ()) => .cons (fun (retTag, ()) =>
          .let_ (op2 (.add i64) (.var acc) (.var retTag)) fun (res, ()) =>
          .ret (.var res, ())) .nil)
        (fun (joinExit, ()) =>
          .let_ (op2 (.sgt i64) (.var j) (.imm 0)) fun (c0, ()) =>
          .jnz (.var c0)
            (.let_ (op2 (.sub i64) (.var j) (.imm 1)) fun (jm1, ()) =>
             .let_ (op2 (.shl i64) (.var jm1) (.imm 3)) fun (off, ()) =>
             .let_ (op2 (.add i64) (.var base) (.var off)) fun (ptr, ()) =>
             .load i64 (.var ptr) fun v =>
             .let_ (op2 (.sgt i64) (.var v) (.var x)) fun (c1, ()) =>
             .jnz (.var c1)
               (.let_ (op2 (.add i64) (.var acc) (.var v)) fun (acc', ()) =>
                .jump loop (.var jm1, .var acc', ()))
               (.jump joinExit (.var j, ())))
            (.jump joinExit (.imm 0, ()))))
    (fun loop => .jump loop (.var j0, .imm 0, ()))

theorem andScanJoinInline_plan_check :
    firstJoinInfo? (buildRotPlan (as := [i64, i64, i64]) defaultRotConfig
      (reifyFunc andScanJoinInline)) =
      some (true,
        [.let_ [.bool], .test true, .let_ [i64], .let_ [i64], .let_ [i64],
         .load i64, .let_ [.bool]],
        [[false], [], [true], [false], [false], [true], [false]],
        .inline, [false, true]) := by
  t_kernel_rfl

theorem andScanJoinInline_wf : andScanJoinInline.Wf := by t_wf_reify

theorem andScanJoinInline_rot_wf : (Func.loopRotate andScanJoinInline).Wf :=
  Func.loopRotate_wf andScanJoinInline_wf

theorem andScanJoinInline_rot_checkTFlat :
    Func.checkTFlat (Func.loopRotate andScanJoinInline) = true := by
  t_kernel_rfl

theorem andScanJoinInline_flat_parity :
    OptFlatLoop.loopRotateFlat [i64, i64, i64] (reifyFunc andScanJoinInline) =
      reifyFunc (Func.loopRotate andScanJoinInline) := by
  t_kernel_rfl

theorem andScanJoinInline_flat_denote_eq :
    denoteFunc (as := [i64, i64, i64])
      (OptFlatLoop.loopRotateFlat [i64, i64, i64] (reifyFunc andScanJoinInline)) =
      Func.loopRotate andScanJoinInline := by
  rw [OptFlatLoop.denoteFunc_loopRotateFlat _ defaultRotConfig
      (PassFlatKit.reifyFunc_wfCheck andScanJoinInline_wf)]
  change Func.loopRotate (Func.renorm andScanJoinInline) = Func.loopRotate andScanJoinInline
  rw [Func.renorm_eq_self andScanJoinInline_wf]

/-- Reference specification for `andScanJoinInline`. -/
def andScanModel (xs : List (BitVec 64)) (x : BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc =>
    let v := xs.getD n 0#64
    if BitVec.slt x v then andScanModel xs x n (acc + v) else acc + BitVec.ofNat 64 (n + 1)

theorem andScanJoinInline_src_spec (Γ : Env) (base x : BitVec 64)
    (xs : List (BitVec 64)) (n0 : Nat) (hn0 : n0 ≤ xs.length) (hbig : n0 < 2 ^ 63)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (array (t := i64) base xs ⋆ R) m) (X : XPost) :
    Func.spec Γ andScanJoinInline (base, x, BitVec.ofNat 64 n0, ()) m
      (fun (r, ()) m' => r = andScanModel xs x n0 0#64 ∧ m' = m) X := by
  dsimp only [Func.spec, Func.wp, andScanJoinInline]
  refine wp_loop1 _ _
    (fun k (p : Tup Val [i64, i64]) m' =>
      ∃ j, j ≤ xs.length ∧ j < 2 ^ 63 ∧ k = j ∧ p.1 = BitVec.ofNat 64 j ∧ m' = m ∧
        andScanModel xs x j p.2.1 = andScanModel xs x n0 0#64) ?_ ?_
  · rintro J k ⟨jv, acc, ⟨⟩⟩ m' hJ ⟨j, hjlen, hjbig, hk, hjv, rfl, hinv⟩
    dsimp only at hjv hinv
    subst hjv
    refine wp_join_group (fun (retTag, ()) m'' =>
        m'' = m' ∧ acc + retTag = andScanModel xs x n0 0#64) ?_ ?_
    · rintro _ ⟨retTag, ⟨⟩⟩ m'' ⟨rfl, hret⟩
      dsimp only [Blocks.get, wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64, Closed]
      exact ⟨hret, rfl⟩
    · intro joinJ hjoin
      dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, CmpOp.evalBool, Ty.hasFloat, i64, Closed]
      cases j with
      | zero =>
        have hirr : BitVec.slt 0#64 0#64 = false := by decide
        simp only [show (0 : BitVec 64) = 0#64 from rfl, hirr,
          Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro _
          refine hjoin (0#64, ()) m' ⟨rfl, ?_⟩
          simpa [andScanModel] using hinv
      | succ n =>
        have hpos : BitVec.slt 0#64 (BitVec.ofNat 64 (n + 1)) = true := by
          rw [slt_zero_ofNat64 (n + 1) hjbig]; exact decide_eq_true (Nat.succ_pos n)
        constructor
        · intro _
          have hn_len : n < xs.length := by omega
          have hsub : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
            apply BitVec.eq_of_toNat_eq
            have h1 : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by
              simp [BitVec.toNat_ofNat]; omega
            have hle : 1#64 ≤ BitVec.ofNat 64 (n + 1) := by
              rw [BitVec.le_def]; simp [h1]
            rw [BitVec.toNat_sub_of_le hle, h1]
            simp [BitVec.toNat_ofNat]; omega
          have h3 : (3 : BitVec 64).toNat % 64 = 3 := by decide
          have hshift : BitVec.ofNat 64 n <<< ((3 : BitVec 64).toNat % 64) =
              BitVec.ofNat 64 (8 * n) := by
            rw [h3]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_shiftLeft]; simp only [BitVec.toNat_ofNat]
            rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm,
              Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have hld : loadVal m' i64
              (base + (BitVec.ofNat 64 (n + 1) - 1#64) <<< ((3 : BitVec 64).toNat % 64)) =
              some xs[n] := by
            rw [hsub, hshift]
            exact loadVal_array (t := i64) (by decide) hn_len hm
          refine ⟨xs[n], hld, ?_⟩
          have hgetD : xs[n]?.getD 0#64 = xs[n] := by
            simp [List.getElem?_eq_getElem hn_len]
          by_cases hgt : BitVec.slt x xs[n]
          · constructor
            · intro _
              rw [show (1 : BitVec 64) = 1#64 from rfl, hsub]
              refine hJ n (BitVec.ofNat 64 n, acc + xs[n], ()) m' (by omega)
                ⟨n, by omega, by omega, rfl, rfl, rfl, ?_⟩
              simpa [andScanModel, hgetD, hgt] using hinv
            · intro hf
              rw [hgt] at hf; cases hf
          · have hgtF : BitVec.slt x xs[n] = false := Bool.eq_false_iff.mpr hgt
            constructor
            · intro ht
              rw [hgtF] at ht; cases ht
            · intro _
              refine hjoin (BitVec.ofNat 64 (n + 1), ()) m' ⟨rfl, ?_⟩
              simpa [andScanModel, hgetD, hgtF] using hinv
        · intro hf
          change BitVec.slt 0#64 (BitVec.ofNat 64 (n + 1)) = false at hf
          rw [hpos] at hf; cases hf
  · intro J hJ
    dsimp only [wp, vals, Arg.val, Closed]
    exact hJ n0 (BitVec.ofNat 64 n0, 0#64, ()) m ⟨n0, hn0, hbig, rfl, rfl, rfl, rfl⟩

theorem andScanJoinInline_rot_spec (Γ : Env) (base x : BitVec 64)
    (xs : List (BitVec 64)) (n0 : Nat) (hn0 : n0 ≤ xs.length) (hbig : n0 < 2 ^ 63)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (array (t := i64) base xs ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.loopRotate andScanJoinInline) (base, x, BitVec.ofNat 64 n0, ()) m
      (fun (r, ()) m' => r = andScanModel xs x n0 0#64 ∧ m' = m) X :=
  Func.loopRotate_spec andScanJoinInline_wf defaultRotConfig
    (andScanJoinInline_src_spec Γ base x xs n0 hn0 hbig R m hm X)

/-! ## 2. `wrapJoinAndLoop`: `dir = false` `ExitMode.wrap` + non-empty `joinMask` + `.call` -/

/-- `dir = false` multi-test `&&` loop with `ExitMode.wrap`, `joinMask = [true, true]`,
and an external `.call "bump"` in the shared exit join block. -/
def wrapJoinAndLoop : Func [i64, i64, i64] [i64] := fun _ _ (n, acc0, k, ()) =>
  loop1 (ts := [i64, i64])
    (fun loop (i, acc, ()) =>
      .group (sig := [[i64]])
        (fun (_, ()) => .cons (fun (tag, ()) =>
          .let_ (op2 (.add i64) (.var i) (.var tag)) fun (t1, ()) =>
          .let_ (op2 (.mul i64) (.var t1) (.imm 3)) fun (t2, ()) =>
          .let_ (op2 (.add i64) (.var acc) (.var t2)) fun (t3, ()) =>
          .call (as := [i64]) (bs := [i64]) "bump" (.var t3, ()) fun (r, ()) =>
          .ret (.var r, ())) .nil)
        (fun (joinExit, ()) =>
          .let_ (op2 (.ne i64) (.var i) (.imm 0)) fun (c0, ()) =>
          .jnz (.var c0)
            (.let_ (op2 (.eq i64) (.var i) (.var k)) fun (c1, ()) =>
             .jnz (.var c1)
               (.let_ (op2 (.add i64) (.var acc) (.imm 1)) fun (e1, ()) =>
                .let_ (op2 (.add i64) (.var e1) (.imm 2)) fun (e2, ()) =>
                .let_ (op2 (.add i64) (.var e2) (.imm 3)) fun (e3, ()) =>
                .let_ (op2 (.add i64) (.var e3) (.imm 4)) fun (e4, ()) =>
                .jump joinExit (.var e4, ()))
               (.let_ (op2 (.add i64) (.var acc) (.var i)) fun (acc', ()) =>
                .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
                .jump loop (.var i', .var acc', ())))
            (.jump joinExit (.imm 0, ()))))
    (fun loop => .jump loop (.var n, .var acc0, ()))

theorem wrapJoinAndLoop_plan_check :
    firstJoinInfo? (buildRotPlan (as := [i64, i64, i64]) defaultRotConfig
      (reifyFunc wrapJoinAndLoop)) =
      some (false, [.let_ [.bool], .test true, .let_ [.bool]],
        [[false], [], [false]], .wrap [true, true] [[false], [], [false]], [true, true]) := by
  t_kernel_rfl

theorem wrapJoinAndLoop_wf : wrapJoinAndLoop.Wf := by t_wf_reify

theorem wrapJoinAndLoop_rot_wf : (Func.loopRotate wrapJoinAndLoop).Wf :=
  Func.loopRotate_wf wrapJoinAndLoop_wf

theorem wrapJoinAndLoop_rot_checkTFlat :
    Func.checkTFlat (Func.loopRotate wrapJoinAndLoop) = true := by
  t_kernel_rfl

theorem wrapJoinAndLoop_flat_parity :
    OptFlatLoop.loopRotateFlat [i64, i64, i64] (reifyFunc wrapJoinAndLoop) =
      reifyFunc (Func.loopRotate wrapJoinAndLoop) := by
  t_kernel_rfl

theorem wrapJoinAndLoop_flat_denote_eq :
    denoteFunc (as := [i64, i64, i64])
      (OptFlatLoop.loopRotateFlat [i64, i64, i64] (reifyFunc wrapJoinAndLoop)) =
      Func.loopRotate wrapJoinAndLoop := by
  rw [OptFlatLoop.denoteFunc_loopRotateFlat _ defaultRotConfig
      (PassFlatKit.reifyFunc_wfCheck wrapJoinAndLoop_wf)]
  change Func.loopRotate (Func.renorm wrapJoinAndLoop) = Func.loopRotate wrapJoinAndLoop
  rw [Func.renorm_eq_self wrapJoinAndLoop_wf]

theorem wrapJoinAndLoop_rot_callsOk :
    ((Func.loopRotate wrapJoinAndLoop) (fun _ => Unit) (fun _ => Unit)
      (Tup.units [i64, i64, i64])).callsOk [⟨"bump", [i64], [i64]⟩] [] :=
  Func.loopRotate_callsOk wrapJoinAndLoop_wf defaultRotConfig (by
    simp [wrapJoinAndLoop, loop1, Expr.callsOk, Blocks.callsOk])

/-! ## 3. `partialJoinAndLoop`: partial tail-edge mode (`isPartialMasks = true`) -/

/-- Multi-test `&&` join loop whose body has a direct early-continue arm (`Keep`)
plus a straight-line tail back-edge (`Expand`), triggering `isPartialMasks = true`. -/
def partialJoinAndLoop : Func [i64, i64, i64] [i64] := fun _ _ (n, acc0, bound, ()) =>
  loop1 (ts := [i64, i64])
    (fun loop (i, acc, ()) =>
      .group (sig := [[i64]])
        (fun (_, ()) => .cons (fun (tag, ()) =>
          .let_ (op2 (.add i64) (.var acc) (.var tag)) fun (r, ()) =>
          .ret (.var r, ())) .nil)
        (fun (joinExit, ()) =>
          .let_ (op2 (.sgt i64) (.var i) (.imm 0)) fun (c0, ()) =>
          .jnz (.var c0)
            (.let_ (op2 (.slt i64) (.var i) (.var bound)) fun (c1, ()) =>
             .jnz (.var c1)
               (.let_ (op2 (.eq i64) (.var i) (.imm 1)) fun (isOne, ()) =>
                .jnz (.var isOne)
                  (.jump loop (.imm 0, .var acc, ()))
                  (.let_ (op2 (.add i64) (.var acc) (.var i)) fun (acc', ()) =>
                   .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
                   .jump loop (.var i', .var acc', ())))
               (.jump joinExit (.var i, ())))
            (.jump joinExit (.imm 0, ()))))
    (fun loop => .jump loop (.var n, .var acc0, ()))

mutual
private def isPartialJoin : RotPlan → Bool
  | .groupRotJoin _ hdr c _ _ _ _ _ _ => isPartialMasks hdr c
  | .letP p | .loadP p | .storeP p | .callP p => isPartialJoin p
  | .jnzP t e => isPartialJoin t || isPartialJoin e
  | .groupKeep bs k => isPartialJoinList bs || isPartialJoin k
  | .groupRot _ _ _ _ c e k => isPartialJoin c || isPartialJoin e || isPartialJoin k
  | .leaf => false

private def isPartialJoinList : List RotPlan → Bool
  | [] => false
  | p :: ps => isPartialJoin p || isPartialJoinList ps
end

theorem partialJoinAndLoop_plan_check :
    isPartialJoin (buildRotPlan (as := [i64, i64, i64]) defaultRotConfig
      (reifyFunc partialJoinAndLoop)) = true := by
  t_kernel_rfl

theorem partialJoinAndLoop_wf : partialJoinAndLoop.Wf := by t_wf_reify

theorem partialJoinAndLoop_rot_wf : (Func.loopRotate partialJoinAndLoop).Wf :=
  Func.loopRotate_wf partialJoinAndLoop_wf

theorem partialJoinAndLoop_rot_checkTFlat :
    Func.checkTFlat (Func.loopRotate partialJoinAndLoop) = true := by
  t_kernel_rfl

theorem partialJoinAndLoop_flat_parity :
    OptFlatLoop.loopRotateFlat [i64, i64, i64] (reifyFunc partialJoinAndLoop) =
      reifyFunc (Func.loopRotate partialJoinAndLoop) := by
  t_kernel_rfl

theorem partialJoinAndLoop_flat_denote_eq :
    denoteFunc (as := [i64, i64, i64])
      (OptFlatLoop.loopRotateFlat [i64, i64, i64] (reifyFunc partialJoinAndLoop)) =
      Func.loopRotate partialJoinAndLoop := by
  rw [OptFlatLoop.denoteFunc_loopRotateFlat _ defaultRotConfig
      (PassFlatKit.reifyFunc_wfCheck partialJoinAndLoop_wf)]
  change Func.loopRotate (Func.renorm partialJoinAndLoop) = Func.loopRotate partialJoinAndLoop
  rw [Func.renorm_eq_self partialJoinAndLoop_wf]

/-- Reference specification for `partialJoinAndLoop`. -/
def partialJoinModel (bound : BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc =>
    let iv := BitVec.ofNat 64 (n + 1)
    if BitVec.slt iv bound then
      if iv = 1#64 then acc else partialJoinModel bound n (acc + iv)
    else acc + iv

theorem partialJoinAndLoop_src_spec (Γ : Env) (bound acc0 : BitVec 64)
    (n0 : Nat) (hn0 : n0 < 2 ^ 63) (m : Mem 64) (X : XPost) :
    Func.spec Γ partialJoinAndLoop (BitVec.ofNat 64 n0, acc0, bound, ()) m
      (fun (r, ()) m' => r = partialJoinModel bound n0 acc0 ∧ m' = m) X := by
  dsimp only [Func.spec, Func.wp, partialJoinAndLoop]
  refine wp_loop1 _ _
    (fun k (p : Tup Val [i64, i64]) m' =>
      ∃ i, i < 2 ^ 63 ∧ k = i ∧ p.1 = BitVec.ofNat 64 i ∧ m' = m ∧
        partialJoinModel bound i p.2.1 = partialJoinModel bound n0 acc0) ?_ ?_
  · rintro J k ⟨iv, acc, ⟨⟩⟩ m' hJ ⟨i, hibig, hk, hiv, rfl, hinv⟩
    dsimp only at hiv hinv
    subst hiv
    refine wp_join_group (fun (tag, ()) m'' =>
        m'' = m' ∧ acc + tag = partialJoinModel bound n0 acc0) ?_ ?_
    · rintro _ ⟨tag, ⟨⟩⟩ m'' ⟨rfl, hret⟩
      dsimp only [Blocks.get, wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64, Closed]
      exact ⟨hret, rfl⟩
    · intro joinJ hjoin
      dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, CmpOp.evalBool, Ty.hasFloat, i64, Closed]
      cases i with
      | zero =>
        have hirr : BitVec.slt 0#64 0#64 = false := by decide
        simp only [show (0 : BitVec 64) = 0#64 from rfl, hirr,
          Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro _
          refine hjoin (0#64, ()) m' ⟨rfl, ?_⟩
          simpa [partialJoinModel] using hinv
      | succ n =>
        have hpos : BitVec.slt 0#64 (BitVec.ofNat 64 (n + 1)) = true := by
          rw [slt_zero_ofNat64 (n + 1) hibig]; exact decide_eq_true (Nat.succ_pos n)
        constructor
        · intro _
          by_cases hlt : BitVec.slt (BitVec.ofNat 64 (n + 1)) bound
          · constructor
            · intro _
              by_cases h1 : BitVec.ofNat 64 (n + 1) = 1#64
              · constructor
                · intro _
                  refine hJ 0 (0#64, acc, ()) m' (by omega)
                    ⟨0, by decide, rfl, rfl, rfl, ?_⟩
                  have hlt1 : BitVec.slt 1#64 bound = true := h1 ▸ hlt
                  simpa [partialJoinModel, h1, hlt1] using hinv
                · intro hf; simp [h1] at hf
              · have hsub : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
                  apply BitVec.eq_of_toNat_eq
                  have hto : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by
                    simp [BitVec.toNat_ofNat]; omega
                  have hle : 1#64 ≤ BitVec.ofNat 64 (n + 1) := by
                    rw [BitVec.le_def]; simp [hto]
                  rw [BitVec.toNat_sub_of_le hle, hto]
                  simp [BitVec.toNat_ofNat]; omega
                constructor
                · intro ht; simp [h1] at ht
                · intro _
                  rw [show (1 : BitVec 64) = 1#64 from rfl, hsub]
                  refine hJ n (BitVec.ofNat 64 n, acc + BitVec.ofNat 64 (n + 1), ()) m'
                    (by omega) ⟨n, by omega, rfl, rfl, rfl, ?_⟩
                  simpa [partialJoinModel, hlt, h1] using hinv
            · intro hf; rw [hlt] at hf; cases hf
          · have hltF : BitVec.slt (BitVec.ofNat 64 (n + 1)) bound = false :=
              Bool.eq_false_iff.mpr hlt
            constructor
            · intro ht; rw [hltF] at ht; cases ht
            · intro _
              refine hjoin (BitVec.ofNat 64 (n + 1), ()) m' ⟨rfl, ?_⟩
              simpa [partialJoinModel, hltF] using hinv
        · intro hf
          change BitVec.slt 0#64 (BitVec.ofNat 64 (n + 1)) = false at hf
          rw [hpos] at hf; cases hf
  · intro J hJ
    dsimp only [wp, vals, Arg.val, Closed]
    exact hJ n0 (BitVec.ofNat 64 n0, acc0, ()) m ⟨n0, hn0, rfl, rfl, rfl, rfl⟩

theorem partialJoinAndLoop_rot_spec (Γ : Env) (bound acc0 : BitVec 64)
    (n0 : Nat) (hn0 : n0 < 2 ^ 63) (m : Mem 64) (X : XPost) :
    Func.spec Γ (Func.loopRotate partialJoinAndLoop)
      (BitVec.ofNat 64 n0, acc0, bound, ()) m
      (fun (r, ()) m' => r = partialJoinModel bound n0 acc0 ∧ m' = m) X :=
  Func.loopRotate_spec partialJoinAndLoop_wf defaultRotConfig
    (partialJoinAndLoop_src_spec Γ bound acc0 n0 hn0 m X)

/-! ## 4. Negative & Adversarial Validator Guards -/

/-- A `.store` at the top of the loop body prevents join rotation (`hasRot = false`). -/
def storeTopBlockedJoinLoop : Func [i64, i64] [i64] := fun _ _ (p, n0, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .group (sig := [[i64]])
        (fun (_, ()) => .cons (fun (r, ()) => .ret (.var r, ())) .nil)
        (fun (joinExit, ()) =>
          .store (.var i) (.var p)
          (.let_ (op2 (.sgt i64) (.var i) (.imm 0)) fun (c0, ()) =>
           .jnz (.var c0)
             (.let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
              .jump loop (.var i', ()))
             (.jump joinExit (.imm 0, ())))))
    (fun loop => .jump loop (.var n0, ()))

theorem storeTopBlockedJoinLoop_noRot :
    (buildRotPlan (as := [i64, i64]) defaultRotConfig
      (reifyFunc storeTopBlockedJoinLoop)).hasRot = false := by
  t_kernel_rfl

/-- A `.store` after the first `.jnz` truncates the header (`hdrTests = 0`), never pulling `.store`
into `HdrPlan`. -/
def storeMidTruncJoinLoop : Func [i64, i64] [i64] := fun _ _ (p, n0, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .group (sig := [[i64]])
        (fun (_, ()) => .cons (fun (r, ()) => .ret (.var r, ())) .nil)
        (fun (joinExit, ()) =>
          .let_ (op2 (.sgt i64) (.var i) (.imm 0)) fun (c0, ()) =>
          .jnz (.var c0)
            (.store (.var i) (.var p)
             (.let_ (op2 (.ne i64) (.var i) (.imm 5)) fun (c1, ()) =>
              .jnz (.var c1)
                (.let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
                 .jump loop (.var i', ()))
                (.jump joinExit (.var i, ()))))
            (.jump joinExit (.imm 0, ()))))
    (fun loop => .jump loop (.var n0, ()))

theorem storeMidTruncJoinLoop_truncates :
    (firstJoinInfo? (buildRotPlan (as := [i64, i64]) defaultRotConfig
      (reifyFunc storeMidTruncJoinLoop))).map (fun i => hdrTestCount i.2.1) = some 0 := by
  t_kernel_rfl

/-- `7` chained header tests are capped at `maxJoinHdrTests = 6`. -/
def overTestBudgetJoinLoop : Func [i64] [i64] := fun _ _ (n0, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .group (sig := [[i64]])
        (fun (_, ()) => .cons (fun (r, ()) => .ret (.var r, ())) .nil)
        (fun (joinExit, ()) =>
          .let_ (op2 (.sgt i64) (.var i) (.imm 0)) fun (c0, ()) =>
          .jnz (.var c0) (.let_ (op2 (.ne i64) (.var i) (.imm 1)) fun (c1, ()) =>
          .jnz (.var c1) (.let_ (op2 (.ne i64) (.var i) (.imm 2)) fun (c2, ()) =>
          .jnz (.var c2) (.let_ (op2 (.ne i64) (.var i) (.imm 3)) fun (c3, ()) =>
          .jnz (.var c3) (.let_ (op2 (.ne i64) (.var i) (.imm 4)) fun (c4, ()) =>
          .jnz (.var c4) (.let_ (op2 (.ne i64) (.var i) (.imm 5)) fun (c5, ()) =>
          .jnz (.var c5) (.let_ (op2 (.ne i64) (.var i) (.imm 6)) fun (c6, ()) =>
          .jnz (.var c6)
            (.let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
             .let_ (op2 (.add i64) (.var i') (.imm 1)) fun (i'', ()) =>
             .jump loop (.var i'', ()))
            (.jump joinExit (.imm 6, ())))
            (.jump joinExit (.imm 5, ())))
            (.jump joinExit (.imm 4, ())))
            (.jump joinExit (.imm 3, ())))
            (.jump joinExit (.imm 2, ())))
            (.jump joinExit (.imm 1, ())))
            (.jump joinExit (.imm 0, ()))))
    (fun loop => .jump loop (.var n0, ()))

theorem overTestBudgetJoinLoop_capped :
    (firstJoinInfo? (buildRotPlan (as := [i64]) defaultRotConfig
      (reifyFunc overTestBudgetJoinLoop))).map (fun i => hdrTestCount i.2.1) =
      some defaultRotConfig.maxJoinHdrTests := by
  t_kernel_rfl

/-- Adversarial validator guard: a `.groupRotJoin` `.wrap` plan whose `xsMask` drops a var live in
`joinMask` (`!maskSubset ts joinMask xsMask`) is rejected by `validateRotPlan`. -/
def badJoinSubsetPlan : RotPlan :=
  .groupRotJoin false [.let_ [.bool], .test true, .let_ [.bool]] [[false], [], [false]]
    (.wrap [false, true] [[false], [], [false]]) [true, true] .leaf .leaf .leaf .leaf

theorem advBadJoinSubset_noop :
    Func.loopRotateWithPlan badJoinSubsetPlan wrapJoinAndLoop = wrapJoinAndLoop := by
  t_kernel_rfl

/-! ## 5. Direct `.groupRot` Multi-Test `&&`-Chain & Single-Latch Multi-Block Body -/

mutual
private def firstRotInfo? :
    RotPlan → Option (Bool × HdrPlan × List (List Bool) × ExitMode)
  | .leaf => none
  | .groupRot dir hdr c exitMode _ _ _ => some (dir, hdr, c, exitMode)
  | .letP p | .loadP p | .storeP p | .callP p => firstRotInfo? p
  | .jnzP t e => firstRotInfo? t <|> firstRotInfo? e
  | .groupKeep bs k => firstRotInfoList? bs <|> firstRotInfo? k
  | .groupRotJoin _ _ _ _ _ j c e k =>
    firstRotInfo? j <|> firstRotInfo? c <|> firstRotInfo? e <|> firstRotInfo? k

private def firstRotInfoList? :
    List RotPlan → Option (Bool × HdrPlan × List (List Bool) × ExitMode)
  | [] => none
  | p :: ps => firstRotInfo? p <|> firstRotInfoList? ps
end

/-- `while (j > 0 && a[j - 1] > x) { acc += a[j - 1]; j--; } return acc;` without an exit join
group: each header test exits directly via `.ret`, exercising `.groupRot` with `HdrStep.test`. -/
def andChainDirectLoop : Func [i64, i64, i64] [i64] := fun _ _ (base, x, j0, ()) =>
  loop1 (ts := [i64, i64])
    (fun loop (j, acc, ()) =>
      .let_ (op2 (.sgt i64) (.var j) (.imm 0)) fun (c0, ()) =>
      .jnz (.var c0)
        (.let_ (op2 (.sub i64) (.var j) (.imm 1)) fun (jm1, ()) =>
         .let_ (op2 (.shl i64) (.var jm1) (.imm 3)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var base) (.var off)) fun (ptr, ()) =>
         .load i64 (.var ptr) fun v =>
         .let_ (op2 (.sgt i64) (.var v) (.var x)) fun (c1, ()) =>
         .jnz (.var c1)
           (.let_ (op2 (.add i64) (.var acc) (.var v)) fun (acc', ()) =>
            .jump loop (.var jm1, .var acc', ()))
           (.ret (.var acc, ())))
        (.ret (.var acc, ())))
    (fun loop => .jump loop (.var j0, .imm 0, ()))

theorem andChainDirectLoop_plan_check :
    firstRotInfo? (buildRotPlan (as := [i64, i64, i64]) defaultRotConfig
      (reifyFunc andChainDirectLoop)) =
      some (true,
        [.let_ [.bool], .test true, .let_ [i64], .let_ [i64], .let_ [i64],
         .load i64, .let_ [.bool]],
        [[false], [], [true], [false], [false], [true], [false]],
        .inline) := by
  t_kernel_rfl

theorem andChainDirectLoop_wf : andChainDirectLoop.Wf := by t_wf_reify

theorem andChainDirectLoop_rot_wf : (Func.loopRotate andChainDirectLoop).Wf :=
  Func.loopRotate_wf andChainDirectLoop_wf

theorem andChainDirectLoop_rot_checkTFlat :
    Func.checkTFlat (Func.loopRotate andChainDirectLoop) = true := by
  t_kernel_rfl

theorem andChainDirectLoop_flat_parity :
    OptFlatLoop.loopRotateFlat [i64, i64, i64] (reifyFunc andChainDirectLoop) =
      reifyFunc (Func.loopRotate andChainDirectLoop) := by
  t_kernel_rfl

theorem andChainDirectLoop_flat_denote_eq :
    denoteFunc (as := [i64, i64, i64])
      (OptFlatLoop.loopRotateFlat [i64, i64, i64] (reifyFunc andChainDirectLoop)) =
      Func.loopRotate andChainDirectLoop := by
  rw [OptFlatLoop.denoteFunc_loopRotateFlat _ defaultRotConfig
      (PassFlatKit.reifyFunc_wfCheck andChainDirectLoop_wf)]
  change Func.loopRotate (Func.renorm andChainDirectLoop) = Func.loopRotate andChainDirectLoop
  rw [Func.renorm_eq_self andChainDirectLoop_wf]

/-- Reference specification for `andChainDirectLoop`. -/
def andChainDirectModel (xs : List (BitVec 64)) (x : BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc =>
    let v := xs.getD n 0#64
    if BitVec.slt x v then andChainDirectModel xs x n (acc + v) else acc

theorem andChainDirectLoop_src_spec (Γ : Env) (base x : BitVec 64)
    (xs : List (BitVec 64)) (n0 : Nat) (hn0 : n0 ≤ xs.length) (hbig : n0 < 2 ^ 63)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (array (t := i64) base xs ⋆ R) m) (X : XPost) :
    Func.spec Γ andChainDirectLoop (base, x, BitVec.ofNat 64 n0, ()) m
      (fun (r, ()) m' => r = andChainDirectModel xs x n0 0#64 ∧ m' = m) X := by
  dsimp only [Func.spec, Func.wp, andChainDirectLoop]
  refine wp_loop1 _ _
    (fun k (p : Tup Val [i64, i64]) m' =>
      ∃ j, j ≤ xs.length ∧ j < 2 ^ 63 ∧ k = j ∧ p.1 = BitVec.ofNat 64 j ∧ m' = m ∧
        andChainDirectModel xs x j p.2.1 = andChainDirectModel xs x n0 0#64) ?_ ?_
  · rintro J k ⟨jv, acc, ⟨⟩⟩ m' hJ ⟨j, hjlen, hjbig, hk, hjv, rfl, hinv⟩
    dsimp only at hjv hinv
    subst hjv
    dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, liftCmp,
      CmpOp.evalBits, CmpOp.evalBool, Ty.hasFloat, i64, Closed]
    cases j with
    | zero =>
      have hirr : BitVec.slt 0#64 0#64 = false := by decide
      simp only [show (0 : BitVec 64) = 0#64 from rfl, hirr, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro _
        refine ⟨?_, trivial⟩
        simpa [andChainDirectModel] using hinv
    | succ n =>
      have hpos : BitVec.slt 0#64 (BitVec.ofNat 64 (n + 1)) = true := by
        rw [slt_zero_ofNat64 (n + 1) hjbig]; exact decide_eq_true (Nat.succ_pos n)
      refine ⟨fun _ => ?_, fun hf => by
        change BitVec.slt 0#64 (BitVec.ofNat 64 (n + 1)) = false at hf; rw [hpos] at hf; cases hf⟩
      have hn_len : n < xs.length := by omega
      have hsub : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by simp [BitVec.toNat_ofNat]; omega
        have hle : 1#64 ≤ BitVec.ofNat 64 (n + 1) := by rw [BitVec.le_def]; simp [h1]
        rw [BitVec.toNat_sub_of_le hle, h1]; simp [BitVec.toNat_ofNat]; omega
      have h3 : (3 : BitVec 64).toNat % 64 = 3 := by decide
      have hshift : BitVec.ofNat 64 n <<< ((3 : BitVec 64).toNat % 64) =
          BitVec.ofNat 64 (8 * n) := by
        rw [h3]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft]; simp only [BitVec.toNat_ofNat]
        rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm,
          Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hld : loadVal m' i64
          (base + (BitVec.ofNat 64 (n + 1) - 1#64) <<< ((3 : BitVec 64).toNat % 64)) =
          some xs[n] := by
        rw [hsub, hshift]; exact loadVal_array (t := i64) (by decide) hn_len hm
      refine ⟨xs[n], hld, ?_⟩
      have hgetD : xs[n]?.getD 0#64 = xs[n] := by simp [List.getElem?_eq_getElem hn_len]
      by_cases hgt : BitVec.slt x xs[n]
      · refine ⟨fun _ => ?_, fun hf => by rw [hgt] at hf; cases hf⟩
        rw [show (1 : BitVec 64) = 1#64 from rfl, hsub]
        refine hJ n (BitVec.ofNat 64 n, acc + xs[n], ()) m' (by omega)
          ⟨n, by omega, by omega, rfl, rfl, rfl, ?_⟩
        simpa [andChainDirectModel, hgetD, hgt] using hinv
      · have hgtF : BitVec.slt x xs[n] = false := Bool.eq_false_iff.mpr hgt
        constructor
        · intro ht; rw [hgtF] at ht; cases ht
        · intro _
          refine ⟨?_, rfl⟩
          simpa [andChainDirectModel, hgetD, hgtF] using hinv
  · intro J hJ
    dsimp only [wp, vals, Arg.val, Closed]
    exact hJ n0 (BitVec.ofNat 64 n0, 0#64, ()) m ⟨n0, hn0, hbig, rfl, rfl, rfl, rfl⟩

theorem andChainDirectLoop_rot_spec (Γ : Env) (base x : BitVec 64)
    (xs : List (BitVec 64)) (n0 : Nat) (hn0 : n0 ≤ xs.length) (hbig : n0 < 2 ^ 63)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (array (t := i64) base xs ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.loopRotate andChainDirectLoop) (base, x, BitVec.ofNat 64 n0, ()) m
      (fun (r, ()) m' => r = andChainDirectModel xs x n0 0#64 ∧ m' = m) X :=
  Func.loopRotate_spec andChainDirectLoop_wf defaultRotConfig
    (andChainDirectLoop_src_spec Γ base x xs n0 hn0 hbig R m hm X)

/-- Multi-block loop body (`!contInfo.noGroup`) with a single conditional exit latch
(`backJumps = 1`), rotated cleanly via `singleLatchBody`. -/
def multiBlockSingleLatchLoop : Func [i64, i64] [i64] := fun _ _ (n0, cap, ()) =>
  loop1 (ts := [i64, i64])
    (fun loop (i, acc, ()) =>
      .let_ (op2 (.sgt i64) (.var i) (.imm 0)) fun (c0, ()) =>
      .jnz (.var c0)
        (.group (sig := [[i64]])
          (fun (_, ()) => .cons (fun (step, ()) =>
            .let_ (op2 (.add i64) (.var acc) (.var step)) fun (acc', ()) =>
            .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
            .let_ (op2 (.slt i64) (.var acc') (.var cap)) fun (ok, ()) =>
            .jnz (.var ok)
              (.jump loop (.var i', .var acc', ()))
              (.ret (.var acc', ()))) .nil)
          (fun (joinStep, ()) =>
            .let_ (op2 (.and i64) (.var i) (.imm 1)) fun (odd, ()) =>
            .let_ (op2 (.ne i64) (.var odd) (.imm 0)) fun (isOdd, ()) =>
            .jnz (.var isOdd)
              (.jump joinStep (.var i, ()))
              (.jump joinStep (.imm 1, ()))))
        (.ret (.var acc, ())))
    (fun loop => .jump loop (.var n0, .imm 0, ()))

theorem multiBlockSingleLatch_plan_check :
    firstRotInfo? (buildRotPlan (as := [i64, i64]) defaultRotConfig
      (reifyFunc multiBlockSingleLatchLoop)) =
      some (true, [.let_ [.bool]], [[false]], .inline) := by
  t_kernel_rfl

theorem multiBlockSingleLatch_wf : multiBlockSingleLatchLoop.Wf := by t_wf_reify

theorem multiBlockSingleLatch_rot_wf : (Func.loopRotate multiBlockSingleLatchLoop).Wf :=
  Func.loopRotate_wf multiBlockSingleLatch_wf

theorem multiBlockSingleLatch_rot_checkTFlat :
    Func.checkTFlat (Func.loopRotate multiBlockSingleLatchLoop) = true := by
  t_kernel_rfl

theorem multiBlockSingleLatch_flat_parity :
    OptFlatLoop.loopRotateFlat [i64, i64] (reifyFunc multiBlockSingleLatchLoop) =
      reifyFunc (Func.loopRotate multiBlockSingleLatchLoop) := by
  t_kernel_rfl

theorem multiBlockSingleLatch_flat_denote_eq :
    denoteFunc (as := [i64, i64])
      (OptFlatLoop.loopRotateFlat [i64, i64] (reifyFunc multiBlockSingleLatchLoop)) =
      Func.loopRotate multiBlockSingleLatchLoop := by
  rw [OptFlatLoop.denoteFunc_loopRotateFlat _ defaultRotConfig
      (PassFlatKit.reifyFunc_wfCheck multiBlockSingleLatch_wf)]
  change Func.loopRotate (Func.renorm multiBlockSingleLatchLoop) =
    Func.loopRotate multiBlockSingleLatchLoop
  rw [Func.renorm_eq_self multiBlockSingleLatch_wf]

/-! ## 6. Real-Corpus Check & `#assert_std3` -/

#guard lratBytesFns.all fun fn =>
  (OptFlatLoop.loopRotateFlat fn.as
    (reifyFunc (Func.earlyCore fn.body))).wfCheck (pushTypes fn.as []) []
#guard plainFns.all fun fn =>
  (OptFlatLoop.loopRotateFlat fn.as
    (reifyFunc (Func.earlyCore fn.body))).wfCheck (pushTypes fn.as []) []

#assert_std3 LeanQbe.T.Func.loopRotate_wf
#assert_std3 LeanQbe.T.Func.loopRotate_spec
#assert_std3 LeanQbe.T.Func.loopRotate_callsOk
#assert_std3 LeanQbe.T.OptFlatLoop.loopRotateFlat_eq
#assert_std3 LeanQbe.T.OptFlatLoop.denoteFunc_loopRotateFlat
#assert_std3 LeanQbe.T.OptFlatLoop.loopRotateFlatFn_toFn
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.andScanJoinInline_rot_wf
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.andScanJoinInline_rot_spec
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.andScanJoinInline_flat_denote_eq
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.wrapJoinAndLoop_rot_wf
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.wrapJoinAndLoop_rot_callsOk
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.wrapJoinAndLoop_flat_denote_eq
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.partialJoinAndLoop_rot_wf
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.partialJoinAndLoop_rot_spec
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.partialJoinAndLoop_flat_denote_eq
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.andChainDirectLoop_rot_wf
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.andChainDirectLoop_rot_spec
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.andChainDirectLoop_flat_denote_eq
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.multiBlockSingleLatch_rot_wf
#assert_std3 LeanQbeTest.T.LoopRotateJoinTest.multiBlockSingleLatch_flat_denote_eq

end LeanQbeTest.T.LoopRotateJoinTest

end
