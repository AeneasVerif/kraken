/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Semantic Soundness & `QSeqModule` Composition for `check_mod_word_miter`
(`Quartz.Backend.WordAigNative.ModSound`)

Pure-Lean (`<= std3`, `0` ISA/FastInterp/Attest imports) bridge from `ModWordMiterRawOk`
(certified by `Cert.modWordToMiterCheckProc`) to `ModularFlatten.ModWordPkg` and
`QSeqModule.stepFn`:
- `ModWordMiterOk`, `modWordMiterRaw_sound`, `modWordMiterOk_of_rawOk`.
- `modWordMiterOk_of_post`: extracts `ModWordMiterOk` from a passing `modWordToMiterPost`.
- `qSeq_eq_origProb_left_of_modWordOk` & **`modWordPkg_eq_origProb_left_of_post`**: composes
  `ModularFlatten.flattenModQSeq_sound` + `modWordToMiterCheckProc` (`obs.rc = 1#64`) to prove
  exact bit-level equality between `QSeqModule.stepFn` and `origProb.outs[*].1`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv

public section

/-! ## 2. Exact `W2AG` v1 Parser ↔ `rdU32At` Byte-Layout Bridge -/

/-- Exact correspondence between a `ModWordOp` and its `W2AG` v1 wire record at `opOff`. -/
@[expose] def ModOpMatches (pkgBs : List UInt8) (opOff : Nat) : ModWordOp → Prop
  | .prim (.const w val) =>
      (rdU32At pkgBs opOff).toNat = 0 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = (w + 31) / 32 ∧
      ∀ j < w, val.getLsbD j =
        (((rdU32At pkgBs (opOff + 12 + 4 * (j / 32)) >>> UInt32.ofNat (j % 32)) &&& 1) != 0)
  | .prim (.not w a) =>
      (rdU32At pkgBs opOff).toNat = 1 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = a
  | .prim (.and w a b) =>
      (rdU32At pkgBs opOff).toNat = 2 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = a ∧ (rdU32At pkgBs (opOff + 12)).toNat = b
  | .prim (.or w a b) =>
      (rdU32At pkgBs opOff).toNat = 3 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = a ∧ (rdU32At pkgBs (opOff + 12)).toNat = b
  | .prim (.xor w a b) =>
      (rdU32At pkgBs opOff).toNat = 4 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = a ∧ (rdU32At pkgBs (opOff + 12)).toNat = b
  | .prim (.add w a b) =>
      (rdU32At pkgBs opOff).toNat = 5 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = a ∧ (rdU32At pkgBs (opOff + 12)).toNat = b
  | .prim (.sub w a b) =>
      (rdU32At pkgBs opOff).toNat = 6 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = a ∧ (rdU32At pkgBs (opOff + 12)).toNat = b
  | .prim (.mul w a b) =>
      (rdU32At pkgBs opOff).toNat = 7 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = a ∧ (rdU32At pkgBs (opOff + 12)).toNat = b
  | .prim (.shl w nw a sh) =>
      (rdU32At pkgBs opOff).toNat = 8 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = nw ∧ (rdU32At pkgBs (opOff + 12)).toNat = a ∧
      (rdU32At pkgBs (opOff + 16)).toNat = sh
  | .prim (.lshr w nw a sh) =>
      (rdU32At pkgBs opOff).toNat = 9 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = nw ∧ (rdU32At pkgBs (opOff + 12)).toNat = a ∧
      (rdU32At pkgBs (opOff + 16)).toNat = sh
  | .prim (.ashr w nw a sh) =>
      (rdU32At pkgBs opOff).toNat = 10 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = nw ∧ (rdU32At pkgBs (opOff + 12)).toNat = a ∧
      (rdU32At pkgBs (opOff + 16)).toNat = sh
  | .prim (.eq w a b) =>
      (rdU32At pkgBs opOff).toNat = 11 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = a ∧ (rdU32At pkgBs (opOff + 12)).toNat = b
  | .prim (.ult w a b) =>
      (rdU32At pkgBs opOff).toNat = 12 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = a ∧ (rdU32At pkgBs (opOff + 12)).toNat = b
  | .prim (.slt w a b) =>
      (rdU32At pkgBs opOff).toNat = 13 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = a ∧ (rdU32At pkgBs (opOff + 12)).toNat = b
  | .prim (.extract aw lo len a) =>
      (rdU32At pkgBs opOff).toNat = 14 ∧ (rdU32At pkgBs (opOff + 4)).toNat = aw ∧
      (rdU32At pkgBs (opOff + 8)).toNat = lo ∧ (rdU32At pkgBs (opOff + 12)).toNat = len ∧
      (rdU32At pkgBs (opOff + 16)).toNat = a
  | .prim (.concat w1 w2 hi lo) =>
      (rdU32At pkgBs opOff).toNat = 15 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w1 ∧
      (rdU32At pkgBs (opOff + 8)).toNat = w2 ∧ (rdU32At pkgBs (opOff + 12)).toNat = hi ∧
      (rdU32At pkgBs (opOff + 16)).toNat = lo
  | .prim (.zext aw w' a) =>
      (rdU32At pkgBs opOff).toNat = 16 ∧ (rdU32At pkgBs (opOff + 4)).toNat = aw ∧
      (rdU32At pkgBs (opOff + 8)).toNat = w' ∧ (rdU32At pkgBs (opOff + 12)).toNat = a
  | .prim (.sext aw w' a) =>
      (rdU32At pkgBs opOff).toNat = 17 ∧ (rdU32At pkgBs (opOff + 4)).toNat = aw ∧
      (rdU32At pkgBs (opOff + 8)).toNat = w' ∧ (rdU32At pkgBs (opOff + 12)).toNat = a
  | .prim (.rep ew n a) =>
      (rdU32At pkgBs opOff).toNat = 18 ∧ (rdU32At pkgBs (opOff + 4)).toNat = ew ∧
      (rdU32At pkgBs (opOff + 8)).toNat = n ∧ (rdU32At pkgBs (opOff + 12)).toNat = a
  | .prim (.ite w c t f) =>
      (rdU32At pkgBs opOff).toNat = 19 ∧ (rdU32At pkgBs (opOff + 4)).toNat = w ∧
      (rdU32At pkgBs (opOff + 8)).toNat = c ∧ (rdU32At pkgBs (opOff + 12)).toNat = t ∧
      (rdU32At pkgBs (opOff + 16)).toNat = f
  | .call calleeIdx inW outW argSlot =>
      (rdU32At pkgBs opOff).toNat = 20 ∧ (rdU32At pkgBs (opOff + 4)).toNat = calleeIdx ∧
      (rdU32At pkgBs (opOff + 8)).toNat = inW ∧ (rdU32At pkgBs (opOff + 12)).toNat = outW ∧
      (rdU32At pkgBs (opOff + 16)).toNat = argSlot

private theorem add1_comm (a b : Nat) : a + 1 + b = a + (b + 1) :=
  (Nat.add_assoc a 1 b).trans (congrArg (a + ·) (Nat.add_comm 1 b))
private theorem add4_mul (p i : Nat) : p + 4 + 4 * i = p + 4 * (i + 1) := by
  rw [Nat.mul_succ, Nat.add_comm (4 * i) 4, ← Nat.add_assoc]

theorem rd32Stream_drop {bs : List UInt8} {pos : Nat} (h : pos + 4 ≤ bs.length) :
    rd32Stream (bs.drop pos) = some (rdU32At bs pos, bs.drop (pos + 4)) := by
  have h0 : pos < bs.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) h
  have h1 : pos + 1 < bs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) pos) h
  have h2 : pos + 2 < bs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) pos) h
  have h3 : pos + 3 < bs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) pos) h
  have hd : bs.drop pos =
      bs[pos] :: bs[pos + 1] :: bs[pos + 2] :: bs[pos + 3] :: bs.drop (pos + 4) := by
    rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1,
      List.drop_eq_getElem_cons h2, List.drop_eq_getElem_cons h3]
  rw [hd]; dsimp only [rd32Stream, rdU32At]; rw [dite_eq_left h]

theorem rdNat32Stream_drop {bs : List UInt8} {pos : Nat} (h : pos + 4 ≤ bs.length) :
    rdNat32Stream (bs.drop pos) = some ((rdU32At bs pos).toNat, bs.drop (pos + 4)) := by
  dsimp only [rdNat32Stream]; rw [rd32Stream_drop h]

private theorem testBit_add_shl32 (lo hi j : Nat) (hlo : lo < 2 ^ 32) :
    (lo + (hi <<< 32)).testBit j = if j < 32 then lo.testBit j else hi.testBit (j - 32) := by
  rw [Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]
  exact Nat.testBit_two_pow_mul_add hi hlo j

/-- Bit `j` of a `u32` limb list decoded by `u32LimbsToNat`. -/
theorem u32LimbsToNat_testBit :
    ∀ (limbs : List UInt32) (j : Nat),
      (u32LimbsToNat limbs).testBit j =
        if j / 32 < limbs.length then
          (((limbs.getD (j / 32) 0) >>> UInt32.ofNat (j % 32)) &&& 1) != 0
        else false
  | [], j => by
      change (0 : Nat).testBit j = if j / 32 < 0 then _ else false
      simp [Nat.zero_testBit]
  | w :: rest, j => by
      dsimp only [u32LimbsToNat]
      rw [testBit_add_shl32 w.toNat (u32LimbsToNat rest) j w.toNat_lt]
      by_cases hj : j < 32
      · have hd0 : j / 32 = 0 := Nat.div_eq_of_lt hj
        have hm : j % 32 = j := Nat.mod_eq_of_lt hj
        simp only [hj, ↓reduceIte, hd0, List.length_cons, Nat.zero_lt_succ,
          List.getD_cons_zero, hm]
        have hjLt32 : j < 2 ^ 32 := Nat.lt_trans hj (by decide)
        have hmod : (UInt32.ofNat j).toNat % 32 = j := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hjLt32, hm]
        have hShift : ((w >>> UInt32.ofNat j) &&& 1).toNat = (w.toNat / 2 ^ j) % 2 := by
          rw [UInt32.toNat_and, UInt32.toNat_shiftRight, hmod,
            show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases htb : (w.toNat / 2 ^ j) % 2 with
        | zero =>
            have hz : ((w >>> UInt32.ofNat j) &&& 1) = 0 :=
              UInt32.toNat_inj.mp (by rw [hShift, htb]; rfl)
            simp [hz]
        | succ m =>
            have hne : ((w >>> UInt32.ofNat j) &&& 1) ≠ 0 := fun h => by
              have := congrArg UInt32.toNat h; rw [hShift, htb] at this; simp at this
            have hm1 : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ (by
              have hlt := Nat.mod_lt (w.toNat / 2 ^ j) (by decide : 0 < 2)
              rwa [htb] at hlt))
            subst hm1; simp [hne]
      · have hge : 32 ≤ j := Nat.not_lt.mp hj
        have hd : j / 32 = (j - 32) / 32 + 1 := by
          conv => lhs; rw [← Nat.sub_add_cancel hge]
          exact Nat.add_div_right _ (by decide)
        have hm : j % 32 = (j - 32) % 32 := by
          conv => lhs; rw [← Nat.sub_add_cancel hge]
          exact Nat.add_mod_right _ _
        simp only [hj, ↓reduceIte, u32LimbsToNat_testBit rest (j - 32), hd, hm,
          List.length_cons, Nat.add_lt_add_iff_right, List.getD_cons_succ]

theorem rdU32LimbsStream_drop :
    ∀ (k : Nat) (bs : List UInt8) (pos : Nat) (acc : List UInt32),
      pos + 4 * k ≤ bs.length →
      rdU32LimbsStream k (bs.drop pos) acc =
        some (acc.reverse ++ (List.range k).map (fun i => rdU32At bs (pos + 4 * i)),
              bs.drop (pos + 4 * k))
  | 0, bs, pos, acc, _ => by
      dsimp only [rdU32LimbsStream]
      simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil, List.append_nil]
  | k + 1, bs, pos, acc, h => by
      dsimp only [rdU32LimbsStream]
      have h4 : pos + 4 ≤ bs.length :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right 4 (Nat.zero_lt_succ k)) pos) h
      rw [rd32Stream_drop h4]; dsimp only
      rw [rdU32LimbsStream_drop k bs (pos + 4) _ (add4_mul pos k ▸ h)]
      simp only [Option.some.injEq, Prod.mk.injEq, List.reverse_cons, List.append_assoc,
        List.singleton_append, add4_mul pos k, and_true]
      have hMap : rdU32At bs pos :: (List.range k).map (fun i => rdU32At bs (pos + 4 + 4 * i)) =
          (List.range (k + 1)).map (fun i => rdU32At bs (pos + 4 * i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
        refine ⟨by rw [Nat.mul_zero, Nat.add_zero], List.map_congr_left fun i _ => ?_⟩
        dsimp only [Function.comp]; rw [add4_mul pos i]
      exact congrArg (acc.reverse ++ ·) hMap

private theorem rdNat32_some_drop {bs : List UInt8} {pos v : Nat} {r : List UInt8}
    (hr : rdNat32Stream (bs.drop pos) = some (v, r)) :
    pos + 4 ≤ bs.length ∧ v = (rdU32At bs pos).toNat ∧ r = bs.drop (pos + 4) := by
  by_cases hle : pos + 4 ≤ bs.length
  · rw [rdNat32Stream_drop hle] at hr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact ⟨hle, rfl, rfl⟩
  · exfalso
    have hlt : (bs.drop pos).length < 4 := by
      rw [List.length_drop]
      by_cases hp : pos ≤ bs.length
      · exact Nat.sub_lt_left_of_lt_add hp (Nat.not_le.mp hle)
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.not_le.mp hp))]; decide
    rcases hd : bs.drop pos with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;>
      (first | (rw [hd] at hr; cases hr; done) |
        (rw [hd] at hlt; exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 4 _))))

private theorem rdU32Limbs_some_drop {bs : List UInt8} {k pos : Nat} {ls : List UInt32}
    {r : List UInt8} (hpos : pos ≤ bs.length)
    (hr : rdU32LimbsStream k (bs.drop pos) [] = some (ls, r)) :
    pos + 4 * k ≤ bs.length ∧
    ls = (List.range k).map (fun i => rdU32At bs (pos + 4 * i)) ∧
    r = bs.drop (pos + 4 * k) := by
  by_cases hle : pos + 4 * k ≤ bs.length
  · rw [rdU32LimbsStream_drop k bs pos [] hle] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr); exact ⟨hle, rfl, rfl⟩
  · exfalso
    have hlen : ∀ (m : Nat) (bs' : List UInt8) (acc : List UInt32) (res : List UInt32 × List UInt8),
        rdU32LimbsStream m bs' acc = some res → 4 * m ≤ bs'.length := by
      intro m; induction m with
      | zero => intro _ _ _ _; exact Nat.zero_le _
      | succ m ih =>
          intro bs' acc res hm
          rcases bs' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, tl⟩⟩⟩⟩ <;>
            (first | cases hm |
              (dsimp only [rdU32LimbsStream, rd32Stream] at hm
               have htl := ih tl _ res hm
               change 4 * (m + 1) ≤ tl.length + 1 + 1 + 1 + 1
               rw [Nat.mul_succ, Nat.add_assoc _ 1 1, Nat.add_assoc _ 2 1, Nat.add_assoc _ 3 1]
               exact Nat.add_le_add_right htl 4))
    have h4k := hlen k (bs.drop pos) [] (ls, r) hr; rw [List.length_drop] at h4k
    exact hle (Nat.add_sub_of_le hpos ▸ Nat.add_le_add_left h4k pos)

private theorem parse3_drop {bs : List UInt8} {o : Nat} {op : ModWordOp} {rest : List UInt8}
    {f : (Nat × List UInt8) → (Nat × List UInt8) → (Nat × List UInt8) → ModWordOp}
    (h : (Option.bind (rdNat32Stream (bs.drop (o + 4))) fun x =>
          Option.bind (rdNat32Stream x.2) fun y =>
          Option.bind (rdNat32Stream y.2) fun z => some (f x y z, z.2)) = some (op, rest)) :
    o + 16 ≤ bs.length ∧ rest = bs.drop (o + 16) ∧
      op = f ((rdU32At bs (o + 4)).toNat, bs.drop (o + 8))
             ((rdU32At bs (o + 8)).toNat, bs.drop (o + 12))
             ((rdU32At bs (o + 12)).toNat, bs.drop (o + 16)) := by
  rcases h2 : rdNat32Stream (bs.drop (o + 4)) with _ | ⟨a, r2⟩; · rw [h2] at h; cases h
  rw [h2, Option.bind_some] at h
  obtain ⟨_, rfl, rfl⟩ := rdNat32_some_drop h2; rw [Nat.add_assoc o 4 4] at h
  rcases h3 : rdNat32Stream (bs.drop (o + 8)) with _ | ⟨b, r3⟩; · rw [h3] at h; cases h
  rw [h3, Option.bind_some] at h
  obtain ⟨_, rfl, rfl⟩ := rdNat32_some_drop h3; rw [Nat.add_assoc o 8 4] at h
  rcases h4 : rdNat32Stream (bs.drop (o + 12)) with _ | ⟨c, r4⟩; · rw [h4] at h; cases h
  rw [h4, Option.bind_some] at h
  obtain ⟨hle, rfl, rfl⟩ := rdNat32_some_drop h4; rw [Nat.add_assoc o 12 4] at h; cases h
  exact ⟨Nat.add_assoc o 12 4 ▸ hle, rfl, rfl⟩

private theorem parse4_drop {bs : List UInt8} {o : Nat} {op : ModWordOp} {rest : List UInt8}
    {f : (Nat × List UInt8) → (Nat × List UInt8) → (Nat × List UInt8) → (Nat × List UInt8) →
      ModWordOp}
    (h : (Option.bind (rdNat32Stream (bs.drop (o + 4))) fun x =>
          Option.bind (rdNat32Stream x.2) fun y =>
          Option.bind (rdNat32Stream y.2) fun z =>
          Option.bind (rdNat32Stream z.2) fun u => some (f x y z u, u.2)) = some (op, rest)) :
    o + 20 ≤ bs.length ∧ rest = bs.drop (o + 20) ∧
      op = f ((rdU32At bs (o + 4)).toNat, bs.drop (o + 8))
             ((rdU32At bs (o + 8)).toNat, bs.drop (o + 12))
             ((rdU32At bs (o + 12)).toNat, bs.drop (o + 16))
             ((rdU32At bs (o + 16)).toNat, bs.drop (o + 20)) := by
  rcases h2 : rdNat32Stream (bs.drop (o + 4)) with _ | ⟨a, r2⟩; · rw [h2] at h; cases h
  rw [h2, Option.bind_some] at h
  obtain ⟨_, rfl, rfl⟩ := rdNat32_some_drop h2; rw [Nat.add_assoc o 4 4] at h
  rcases h3 : rdNat32Stream (bs.drop (o + 8)) with _ | ⟨b, r3⟩; · rw [h3] at h; cases h
  rw [h3, Option.bind_some] at h
  obtain ⟨_, rfl, rfl⟩ := rdNat32_some_drop h3; rw [Nat.add_assoc o 8 4] at h
  rcases h4 : rdNat32Stream (bs.drop (o + 12)) with _ | ⟨c, r4⟩; · rw [h4] at h; cases h
  rw [h4, Option.bind_some] at h
  obtain ⟨_, rfl, rfl⟩ := rdNat32_some_drop h4; rw [Nat.add_assoc o 12 4] at h
  rcases h5 : rdNat32Stream (bs.drop (o + 16)) with _ | ⟨d, r5⟩; · rw [h5] at h; cases h
  rw [h5, Option.bind_some] at h
  obtain ⟨hle, rfl, rfl⟩ := rdNat32_some_drop h5; rw [Nat.add_assoc o 16 4] at h; cases h
  exact ⟨Nat.add_assoc o 16 4 ▸ hle, rfl, rfl⟩

/-- Correspondence between a `ModWordOp` parsed from `pkgBs.drop opOff` and `ModOpMatches`. -/
theorem parseModWordOp_drop_eq {pkgBs : List UInt8} {opOff : Nat} {op : ModWordOp}
    {rest : List UInt8}
    (h : parseModWordOp (pkgBs.drop opOff) = some (op, rest)) :
    let tag := (rdU32At pkgBs opOff).toNat
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat
    opOff + w2agOpBytes tag p0 ≤ pkgBs.length ∧
    rest = pkgBs.drop (opOff + w2agOpBytes tag p0) ∧
    ModOpMatches pkgBs opOff op := by
  unfold parseModWordOp at h; dsimp only [Bind.bind] at h
  rcases h1 : rdNat32Stream (pkgBs.drop opOff) with _ | ⟨tag, r1⟩; · rw [h1] at h; cases h
  rw [h1, Option.bind_some] at h
  obtain ⟨_, rfl, rfl⟩ := rdNat32_some_drop h1
  match hTag : (rdU32At pkgBs opOff).toNat with
  | 0 =>
      rw [hTag] at h; simp only at h
      rcases h2 : rdNat32Stream (pkgBs.drop (opOff + 4)) with _ | ⟨w, r2⟩; · rw [h2] at h; cases h
      rw [h2, Option.bind_some] at h
      obtain ⟨_, rfl, rfl⟩ := rdNat32_some_drop h2; rw [Nat.add_assoc opOff 4 4] at h
      rcases h3 : rdNat32Stream (pkgBs.drop (opOff + 8)) with _ | ⟨nL, r3⟩; · rw [h3] at h; cases h
      rw [h3, Option.bind_some] at h
      obtain ⟨hle3, rfl, rfl⟩ := rdNat32_some_drop h3
      have hle12 : opOff + 12 ≤ pkgBs.length := Nat.add_assoc opOff 8 4 ▸ hle3
      rw [Nat.add_assoc opOff 8 4] at h
      by_cases hNL : ((rdU32At pkgBs (opOff + 8)).toNat !=
          ((rdU32At pkgBs (opOff + 4)).toNat + 31) / 32) = true
      · rw [ite_eq_left hNL] at h; cases h
      · rw [ite_eq_right hNL] at h
        have hNLEq : (rdU32At pkgBs (opOff + 8)).toNat =
            ((rdU32At pkgBs (opOff + 4)).toNat + 31) / 32 := by simpa using hNL
        rcases h4 : rdU32LimbsStream (rdU32At pkgBs (opOff + 8)).toNat
            (pkgBs.drop (opOff + 12)) [] with _ | ⟨ls, r4⟩
        · rw [h4] at h; cases h
        rw [h4, Option.bind_some] at h
        obtain ⟨hle4, rfl, rfl⟩ := rdU32Limbs_some_drop hle12 h4; cases h
        have hB : w2agOpBytes 0 (rdU32At pkgBs (opOff + 4)).toNat =
            12 + 4 * (rdU32At pkgBs (opOff + 8)).toNat := by rw [hNLEq]; rfl
        refine ⟨by rw [hB, ← Nat.add_assoc]; exact hle4,
          by rw [hB, ← Nat.add_assoc], hTag, rfl, hNLEq, fun j hj => ?_⟩
        rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, u32LimbsToNat_testBit]
        have hjDiv : j / 32 < (rdU32At pkgBs (opOff + 8)).toNat := by
          show j / 32 + 1 ≤ _; rw [hNLEq, ← Nat.add_div_right j (by decide : 0 < 32)]
          exact Nat.div_le_div_right (Nat.add_assoc j 1 31 ▸ Nat.add_le_add_right hj 31)
        have hjMap : j / 32 <
            ((List.range (rdU32At pkgBs (opOff + 8)).toNat).map
              (fun i => rdU32At pkgBs (opOff + 12 + 4 * i))).length := by
          rwa [List.length_map, List.length_range]
        simp only [hjMap, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjMap,
          Option.getD_some, List.getElem_map, List.getElem_range]
  | 1 =>
      rw [hTag] at h; simp only at h
      rcases h2 : rdNat32Stream (pkgBs.drop (opOff + 4)) with _ | ⟨w, r2⟩; · rw [h2] at h; cases h
      rw [h2, Option.bind_some] at h
      obtain ⟨_, rfl, rfl⟩ := rdNat32_some_drop h2; rw [Nat.add_assoc opOff 4 4] at h
      rcases h3 : rdNat32Stream (pkgBs.drop (opOff + 8)) with _ | ⟨a, r3⟩; · rw [h3] at h; cases h
      rw [h3, Option.bind_some] at h
      obtain ⟨hle3, rfl, rfl⟩ := rdNat32_some_drop h3; cases h
      exact ⟨Nat.add_assoc opOff 8 4 ▸ hle3, Nat.add_assoc opOff 8 4 ▸ rfl, hTag, rfl, rfl⟩
  | 2 | 3 | 4 | 5 | 6 | 7 | 11 | 12 | 13 | 16 | 17 | 18 =>
      rw [hTag] at h; simp only at h
      obtain ⟨h16, rfl, rfl⟩ := parse3_drop h; exact ⟨h16, rfl, hTag, rfl, rfl, rfl⟩
  | 8 | 9 | 10 | 14 | 15 | 19 | 20 =>
      rw [hTag] at h; simp only at h
      obtain ⟨h20, rfl, rfl⟩ := parse4_drop h; exact ⟨h20, rfl, hTag, rfl, rfl, rfl, rfl⟩
  | _ + 21 => rw [hTag] at h; cases h

/-! ## 4. Top-Level Semantic Postcondition (`ModWordMiterOk`) & Soundness Proof (`<= std3`) -/

/-- Complete semantic postcondition certified when `check_mod_word_miter` returns `1#64`. -/
@[expose] def ModWordMiterOk (pkgBs cecBs witBs : List UInt8) : Prop :=
  ∀ (pkg : ModWordPkg) (origProb : CecProb),
    parseModWordPkg pkgBs = some pkg →
    parseCecProb cecBs = some origProb →
    let nConnPo := (rdU32At witBs 24).toNat
    let nFlop := (rdU32At witBs 28).toNat
    let rootStateW := (rdU32At witBs 32).toNat
    let rootOutW := (rdU32At witBs 36).toNat
    origProb.orig.Wf ∧
    0 < pkg.fns.size ∧
    let rootIdx := pkg.fns.size - 1
    let rootFn := pkg.fns.getD rootIdx default
    rootFn.outW = rootStateW + rootOutW ∧
    origProb.outs.length = nConnPo + nFlop ∧
    (∀ k < rootFn.inW, (mwwRootInLit witBs k >>> 1).toNat ≤ origProb.orig.A) ∧
    (∀ j < nConnPo, mwwPoIdxAt witBs j < rootOutW) ∧
    (∀ u < nFlop, (mwwRmapWordAt witBs u >>> 1).toNat < rootStateW) ∧
    ∀ ρ : Nat → Bool,
      let rootInBv : BitVec rootFn.inW :=
        bvOfFn fun k => origProb.orig.evalLit ρ (mwwRootInLit witBs k.val)
      let rootOutBv : BitVec rootFn.outW :=
        pkg.evalFnW rootIdx rootFn.inW rootFn.outW rootInBv
      (∀ j < nConnPo,
        origProb.orig.evalLit ρ (origProb.outs.getD j (0, 0)).1 =
          rootOutBv.getLsbD (mwwPoIdxAt witBs j)) ∧
      (∀ u < nFlop,
        let w := mwwRmapWordAt witBs u
        origProb.orig.evalLit ρ (origProb.outs.getD (nConnPo + u) (0, 0)).1 =
          (rootOutBv.getLsbD (rootOutW + (w >>> 1).toNat) ^^ ((w &&& 1) != 0)))

private theorem evalSlot_of_prev {g : Aig} {ρ : Nat → Bool}
    {witBs : List UInt8} {nFns nFrames nTotalSlots slotBase lim u w : Nat}
    {env : Array (Σ w : Nat, BitVec w)}
    (hEnvSz : env.size = lim)
    (hPrev : ∀ i (hi : i < lim),
      mwwSlotWidth witBs nFns nFrames (slotBase + i) = (env[i]'(hEnvSz.symm ▸ hi)).1 ∧
      ∀ j < (env[i]'(hEnvSz.symm ▸ hi)).1,
        g.evalLit ρ (mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + i) j) =
          (env[i]'(hEnvSz.symm ▸ hi)).2.getLsbD j)
    (hu : u < lim) (hw : mwwSlotWidth witBs nFns nFrames (slotBase + u) = w) :
    ∀ j < w,
      g.evalLit ρ (mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + u) j) =
        (lookupBv env w u).getLsbD j := by
  intro j hj
  have hp := hPrev u hu
  have huE : u < env.size := hEnvSz.symm ▸ hu
  generalize hx : env[u]'huE = entry at hp
  rcases entry with ⟨w', v⟩
  dsimp only at hp
  have hwE : w' = w := hp.1.symm.trans hw
  subst hwE
  have hL : lookupBv env w' u = v := by
    unfold lookupBv; rw [Array.getElem?_eq_getElem huE, hx]; simp
  rw [hL]
  exact hp.2 j hj

private theorem getLsbD_xor_msb {w : Nat} (hw : 0 < w) (x : BitVec w) {i : Nat} (hi : i < w) :
    (x ^^^ (1#w <<< (w - 1))).getLsbD i = if i == w - 1 then !x.getLsbD i else x.getLsbD i := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases htop : i = w - 1
  · subst htop; simp [hi, hw, Nat.sub_self]
  · have hlt : i < w - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi) htop
    simp [hi, htop, hlt]

private theorem slt_eq_ult_flipMsb_mw {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    (a ^^^ (1#w <<< (w - 1))).ult (b ^^^ (1#w <<< (w - 1))) = a.slt b := by
  have hw1 : (w - 1) + 1 = w := Nat.sub_add_cancel hw
  have h2p : 2 ^ w = 2 * 2 ^ (w - 1) := by conv => lhs; rw [← hw1, Nat.pow_succ, Nat.mul_comm]
  have h2pow : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    conv => lhs; rw [← hw1, Int.pow_succ, Int.mul_comm]
  have hsplit (x : BitVec w) :
      x.toNat = (if x.msb then 2 ^ (w - 1) else 0) + (x.setWidth (w - 1)).toNat := by
    have hx := x.isLt; have hdm := Nat.div_add_mod x.toNat (2 ^ (w - 1))
    rw [BitVec.msb_eq_getLsbD_last, BitVec.toNat_setWidth]
    change x.toNat =
      (if x.toNat.testBit (w - 1) then 2 ^ (w - 1) else 0) + x.toNat % 2 ^ (w - 1)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hge : 2 ^ (w - 1) ≤ x.toNat
    · have hq : x.toNat / 2 ^ (w - 1) = 1 :=
        Nat.div_eq_of_lt_le (Nat.one_mul _ ▸ hge) (by rw [← h2p]; exact hx)
      rw [hq, Nat.mul_one] at hdm; rw [hq]; exact hdm.symm
    · have hq : x.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (Nat.not_le.mp hge)
      rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; rw [hq]
      exact hdm.symm.trans (Nat.zero_add _).symm
  have hrel (x : BitVec w) :
      ((x ^^^ (1#w <<< (w - 1))).toNat : Int) = x.toInt + (2 : Int) ^ (w - 1) := by
    let y := x ^^^ (1#w <<< (w - 1))
    have hlo : y.setWidth (w - 1) = x.setWidth (w - 1) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
        Bool.true_and, getLsbD_xor_msb hw x (Nat.lt_of_lt_of_le hi (Nat.sub_le w 1))]
      simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hi), Bool.false_eq_true, ↓reduceIte]
    have hmsb : y.msb = !x.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
      simpa [y] using getLsbD_xor_msb hw x (Nat.sub_lt hw Nat.zero_lt_one)
    rw [BitVec.toInt_eq_msb_cond, hsplit y, hlo, hmsb, hsplit x]
    cases x.msb
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Int.natCast_add,
        Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, Int.add_comm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Int.natCast_add,
        Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
      rw [h2pow, Int.two_mul, ← Int.sub_sub, Int.add_comm ((2 : Int) ^ (w - 1)),
        Int.add_sub_cancel, Int.sub_add_cancel]
  unfold BitVec.ult BitVec.slt
  exact decide_eq_decide.mpr
    ⟨fun h => Int.lt_of_add_lt_add_right (hrel a ▸ hrel b ▸ Int.ofNat_lt.mpr h),
     fun h => Int.ofNat_lt.mp (hrel a ▸ hrel b ▸ Int.add_lt_add_right h _)⟩

private theorem evalModPrimOp_of_wit {g : Aig} (hwf : g.Wf) {ρ : Nat → Bool}
    {pkgBs witBs : List UInt8}
    {nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase s opOff : Nat}
    {op : WordOp} {env : Array (Σ w : Nat, BitVec w)}
    (hEnvSz : env.size = 1 + s)
    (hPrev : ∀ u (hu : u < 1 + s),
      mwwSlotWidth witBs nFns nFrames (slotBase + u) = (env[u]'(hEnvSz.symm ▸ hu)).1 ∧
      ∀ j < (env[u]'(hEnvSz.symm ▸ hu)).1,
        g.evalLit ρ (mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + u) j) =
          (env[u]'(hEnvSz.symm ▸ hu)).2.getLsbD j)
    (hMatch : ModOpMatches pkgBs opOff (.prim op))
    (hWit : ModOpWitOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux
      fnIdx fr slotBase s opOff) :
    mwwSlotWidth witBs nFns nFrames (slotBase + 1 + s) = op.outWidth ∧
    ∀ j < op.outWidth,
      g.evalLit ρ (mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + 1 + s) j) =
        (evalWordOp env op).getLsbD j := by
  have hOpLookup : ∀ {u w : Nat}, u < 1 + s →
      mwwSlotWidth witBs nFns nFrames (slotBase + u) = w →
      ∀ j < w, g.evalLit ρ (mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + u) j) =
        (lookupBv env w u).getLsbD j :=
    fun hu hw => evalSlot_of_prev hEnvSz hPrev hu hw
  dsimp only [ModOpWitOk] at hWit
  have hSlotEq : slotBase + (1 + s) = slotBase + 1 + s := (Nat.add_assoc _ _ _).symm
  cases op with
  | const w val =>
      rcases hMatch with ⟨ht, hp0, _, hbits⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, _, hEq⟩; simp only [hp0] at houtW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj; change _ = val.getLsbD j
      rw [← hSlotEq, hEq j hj, hbits j hj]
      cases (((rdU32At pkgBs (opOff + 12 + 4 * (j / 32)) >>> UInt32.ofNat (j % 32)) &&& 1) != 0) <;>
        simp [Aig.evalLit_zero, Aig.evalLit_one]
  | not w a =>
      rcases hMatch with ⟨ht, hp0, hp1⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, haW, hEq⟩; simp only [hp0, hp1] at houtW haLt haW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      rw [← hSlotEq, hEq j hj, Aig.evalLit_xor_one, hOpLookup haLt haW j hj]
      change (!(lookupBv env w a).getLsbD j) = (~~~(lookupBv env w a)).getLsbD j
      rw [BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and]
  | and w a b =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, hEq⟩
      simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      rw [← hSlotEq, (checkAndLit_sound hwf (hEq j hj)).2 ρ,
        hOpLookup haLt haW j hj, hOpLookup hbLt hbW j hj]
      change _ = (lookupBv env w a &&& lookupBv env w b).getLsbD j; rw [BitVec.getLsbD_and]
  | or w a b =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, hEq⟩
      simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      rw [← hSlotEq, (checkOrLit_sound hwf (hEq j hj)).2 ρ,
        hOpLookup haLt haW j hj, hOpLookup hbLt hbW j hj]
      change _ = (lookupBv env w a ||| lookupBv env w b).getLsbD j; rw [BitVec.getLsbD_or]
  | xor w a b =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hEq⟩
      simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      rw [← hSlotEq, (checkXorLit_sound hwf (hEq j hj)).2 ρ,
        hOpLookup haLt haW j hj, hOpLookup hbLt hbW j hj]
      change _ = (lookupBv env w a ^^^ lookupBv env w b).getLsbD j; rw [BitVec.getLsbD_xor]
  | add w a b =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hFa⟩
      simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hFa
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      let carryLit (k : Nat) : UInt32 :=
        if k = 0 then 0 else mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits
          (mwwSlotAux witBs nFns nFrames (slotBase + 1 + s) + (8 * (k - 1) + 7))
      have hChain := addChain_sound hwf (w := w) (cin0 := false) (carryLit := carryLit) rfl
        (fun k hk => ⟨_, _, _, _, _, _, _, by simpa [carryLit] using hFa k hk⟩)
        ρ (lookupBv env w a) (lookupBv env w b) (hOpLookup haLt haW) (hOpLookup hbLt hbW)
      rw [← hSlotEq, hChain.2 j hj]
      change _ = (lookupBv env w a + lookupBv env w b).getLsbD j; simp
  | sub w a b =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hFa⟩
      simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hFa
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      let carryLit (k : Nat) : UInt32 :=
        if k = 0 then 1 else mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits
          (mwwSlotAux witBs nFns nFrames (slotBase + 1 + s) + (8 * (k - 1) + 7))
      have hChain := addChain_sound hwf (w := w) (cin0 := true) (carryLit := carryLit) rfl
        (fun k hk => ⟨_, _, _, _, _, _, _, by simpa [carryLit] using hFa k hk⟩)
        ρ (lookupBv env w a) (~~~(lookupBv env w b)) (hOpLookup haLt haW)
        (fun k hk => by
          rw [Aig.evalLit_xor_one, hOpLookup hbLt hbW k hk, BitVec.getLsbD_not,
            decide_eq_true hk, Bool.true_and])
      have hSub :
          lookupBv env w a + ~~~(lookupBv env w b) + BitVec.setWidth w (BitVec.ofBool true) =
          lookupBv env w a - lookupBv env w b := by
        have hw1 : BitVec.setWidth w (BitVec.ofBool true) = 1#w := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
        rw [hw1, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
      rw [← hSlotEq, hChain.2 j hj, hSub]; rfl
  | mul w a b =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, hMul⟩
      simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hMul
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      have hwPos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
      rcases hMul hwPos with ⟨_, hAcc0, hStages, hOutEq⟩
      let ax0 := mwwSlotAux witBs nFns nFrames (slotBase + 1 + s)
      let axL (k : Nat) := mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits (ax0 + k)
      let accLit (k j' : Nat) : UInt32 :=
        if k = 0 then axL j' else axL (3 * w + 12 * w * (k - 1) + 3 * w + j')
      let termLit (k j' : Nat) : UInt32 := axL (3 * w + 12 * w * (k - 1) + j')
      have hChain := mulChain_sound hwf hwPos
        (aLit := fun j' => mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + a) j')
        (bLit := fun j' => mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + b) j')
        (accLit := accLit) (termLit := termLit)
        (fun j' hj' => ⟨_, _, hAcc0 j' hj'⟩)
        (fun k hk1 hk2 j' hj' => ⟨_, _, (hStages k hk1 hk2).1 j' hj'⟩)
        (fun k hk1 hk2 =>
          ⟨fun j' => if j' = 0 then 0 else
             axL (3 * w + 12 * w * (k - 1) + 4 * w + 8 * (j' - 1) + 7),
           rfl, fun j' hj' => by
             have hfa := (hStages k hk1 hk2).2 j' hj'
             by_cases hk1' : k = 1
             · subst hk1'
               have hA0 : accLit 0 j' = axL j' := rfl
               have hA1 : accLit 1 j' = axL (3 * w + 3 * w + j') := by simp [accLit]
               have hT1 : termLit 1 j' = axL (3 * w + j') := by simp [termLit]
               rw [hA0, hA1, hT1]
               exact ⟨_, _, _, _, _, _, _, by simpa [axL, ax0] using hfa⟩
             · have hkNe0 : k ≠ 0 := Nat.ne_of_gt hk1
               have hkNe : k - 1 ≠ 0 :=
                 Nat.sub_ne_zero_of_lt (Nat.lt_of_le_of_ne hk1 (Ne.symm hk1'))
               have hsub : k - 1 - 1 = k - 2 := Nat.sub_sub k 1 1
               have hAP : accLit (k - 1) j' = axL (3 * w + 12 * w * (k - 2) + 3 * w + j') := by
                 simp [accLit, hkNe, hsub]
               have hAC : accLit k j' = axL (3 * w + 12 * w * (k - 1) + 3 * w + j') := by
                 simp [accLit, hkNe0]
               rw [hAP, hAC]
               exact ⟨_, _, _, _, _, _, _, by simpa [termLit, axL, ax0, hk1'] using hfa⟩⟩)
        ρ (lookupBv env w a) (lookupBv env w b) (hOpLookup haLt haW) (hOpLookup hbLt hbW)
      rw [← hSlotEq, hOutEq j hj]
      have hFinal := hChain j hj
      change _ = (lookupBv env w a * lookupBv env w b).getLsbD j
      by_cases hw1 : w = 1
      · subst hw1; simpa [accLit, axL, ax0] using hFinal
      · have hwNe : w - 1 ≠ 0 :=
          Nat.sub_ne_zero_of_lt (Nat.lt_of_le_of_ne hwPos (Ne.symm hw1))
        have hsub : w - 1 - 1 = w - 2 := Nat.sub_sub w 1 1
        have hEqF : accLit (w - 1) j = axL (3 * w + 12 * w * (w - 2) + 3 * w + j) := by
          simp [accLit, hwNe, hsub]
        rw [hEqF] at hFinal; simpa [axL, ax0, hw1] using hFinal
  | shl w nw a sh =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2, hp3⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, hw24, _, haLt, hsLt, haW, hsW, _, hStg, hOutEq⟩
      simp only [hp0, hp1, hp2, hp3] at houtW hw24 haLt hsLt haW hsW hStg hOutEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      let ax0 := mwwSlotAux witBs nFns nFrames (slotBase + 1 + s)
      let axL (k : Nat) := mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits (ax0 + k)
      let stL (p j' : Nat) : UInt32 :=
        if p = 0 then mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + a) j'
        else axL (3 * w * (p - 1) + j')
      have hChain := shiftChain_sound hwf (kind := 0) hw24
        (sLit := fun p => mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + sh) p)
        (stageLit := stL)
        (fun p hp j' hj' => ⟨_, _, by simpa [stL, axL, ax0] using hStg p hp j' hj'⟩)
        ρ (lookupBv env w a) (lookupBv env nw sh) (hOpLookup haLt haW) (hOpLookup hsLt hsW)
      rw [← hSlotEq, hOutEq j hj]; change _ = (lookupBv env w a <<< lookupBv env nw sh).getLsbD j
      simpa [stL, axL, ax0] using hChain j hj
  | lshr w nw a sh =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2, hp3⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, hw24, _, haLt, hsLt, haW, hsW, _, hStg, hOutEq⟩
      simp only [hp0, hp1, hp2, hp3] at houtW hw24 haLt hsLt haW hsW hStg hOutEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      let ax0 := mwwSlotAux witBs nFns nFrames (slotBase + 1 + s)
      let axL (k : Nat) := mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits (ax0 + k)
      let stL (p j' : Nat) : UInt32 :=
        if p = 0 then mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + a) j'
        else axL (3 * w * (p - 1) + j')
      have hChain := shiftChain_sound hwf (kind := 1) hw24
        (sLit := fun p => mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + sh) p)
        (stageLit := stL)
        (fun p hp j' hj' => ⟨_, _, by simpa [stL, axL, ax0] using hStg p hp j' hj'⟩)
        ρ (lookupBv env w a) (lookupBv env nw sh) (hOpLookup haLt haW) (hOpLookup hsLt hsW)
      rw [← hSlotEq, hOutEq j hj]; change _ = (lookupBv env w a >>> lookupBv env nw sh).getLsbD j
      simpa [stL, axL, ax0] using hChain j hj
  | ashr w nw a sh =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2, hp3⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, hw24, _, haLt, hsLt, haW, hsW, _, hStg, hOutEq⟩
      simp only [hp0, hp1, hp2, hp3] at houtW hw24 haLt hsLt haW hsW hStg hOutEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      let ax0 := mwwSlotAux witBs nFns nFrames (slotBase + 1 + s)
      let axL (k : Nat) := mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits (ax0 + k)
      let stL (p j' : Nat) : UInt32 :=
        if p = 0 then mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + a) j'
        else axL (3 * w * (p - 1) + j')
      have hChain := shiftChain_sound hwf (kind := 2) hw24
        (sLit := fun p => mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + sh) p)
        (stageLit := stL)
        (fun p hp j' hj' => ⟨_, _, by simpa [stL, axL, ax0] using hStg p hp j' hj'⟩)
        ρ (lookupBv env w a) (lookupBv env nw sh) (hOpLookup haLt haW) (hOpLookup hsLt hsW)
      rw [← hSlotEq, hOutEq j hj]
      change _ = (BitVec.sshiftRight' (lookupBv env w a) (lookupBv env nw sh)).getLsbD j
      simpa [stL, axL, ax0] using hChain j hj
  | eq w a b =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hStp, hOutEq⟩
      simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hStp hOutEq
      refine ⟨houtW, fun j hj => ?_⟩
      change j < 1 at hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
      let ax0 := mwwSlotAux witBs nFns nFrames (slotBase + 1 + s)
      let axL (k : Nat) := mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits (ax0 + k)
      let accLit (k : Nat) : UInt32 := if k = 0 then 1 else axL (4 * (k - 1) + 3)
      have hChain := eqChain_sound hwf (w := w) (accLit := accLit) rfl
        (fun k hk => ⟨_, _, _, by simpa [accLit, axL, ax0] using hStp k hk⟩)
        ρ (lookupBv env w a) (lookupBv env w b) (hOpLookup haLt haW) (hOpLookup hbLt hbW)
      rw [← hSlotEq, hOutEq]
      have hEq : g.evalLit ρ (accLit w) = (lookupBv env w a == lookupBv env w b) := hChain
      dsimp only [accLit, axL, ax0] at hEq; rw [hEq]
      change _ = (if lookupBv env w a == lookupBv env w b then 1#1 else 0#1).getLsbD 0
      cases (lookupBv env w a == lookupBv env w b) <;> simp
  | ult w a b =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hFa, hOutEq⟩
      simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hFa hOutEq
      refine ⟨houtW, fun j hj => ?_⟩
      change j < 1 at hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
      rw [← hSlotEq, hOutEq]
      change _ = (if lookupBv env w a < lookupBv env w b then 1#1 else 0#1).getLsbD 0
      by_cases hw0 : w = 0
      · subst hw0
        simp [Subsingleton.elim (lookupBv env 0 a) 0#0,
          Subsingleton.elim (lookupBv env 0 b) 0#0, Aig.evalLit_zero]
      · simp only [hw0, ↓reduceIte, Aig.evalLit_xor_one]
        let ax0 := mwwSlotAux witBs nFns nFrames (slotBase + 1 + s)
        let axL (k : Nat) := mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits (ax0 + k)
        let carryLit (k : Nat) : UInt32 := if k = 0 then 1 else axL (9 * (k - 1) + 8)
        have hChain := addChain_sound hwf (w := w) (cin0 := true) (carryLit := carryLit) rfl
          (fun k hk => ⟨_, _, _, _, _, _, _, by simpa [carryLit, axL, ax0] using hFa k hk⟩)
          ρ (lookupBv env w a) (~~~(lookupBv env w b)) (hOpLookup haLt haW)
          (fun k hk => by rw [Aig.evalLit_xor_one, hOpLookup hbLt hbW k hk]; simp [hk])
        have hCar : g.evalLit ρ (axL (9 * (w - 1) + 8)) =
            BitVec.carry w (lookupBv env w a) (~~~(lookupBv env w b)) true := by
          simpa [carryLit, hw0] using hChain.1
        rw [hCar]; change (!BitVec.carry w (lookupBv env w a) (~~~(lookupBv env w b)) true) = _
        rw [(BitVec.ult_eq_not_carry ..).symm]
        by_cases hlt : lookupBv env w a < lookupBv env w b
        · have hlt' := BitVec.lt_def.mp hlt; simp [BitVec.ult, hlt, hlt']
        · have hlt' : ¬ (lookupBv env w a).toNat < (lookupBv env w b).toNat :=
            fun h => hlt (BitVec.lt_def.mpr h)
          simp [BitVec.ult, hlt, hlt']
  | slt w a b =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hFa, hOutEq⟩
      simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hFa hOutEq
      refine ⟨houtW, fun j hj => ?_⟩
      change j < 1 at hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
      rw [← hSlotEq, hOutEq]
      change _ = (if BitVec.slt (lookupBv env w a) (lookupBv env w b) then 1#1 else 0#1).getLsbD 0
      by_cases hw0 : w = 0
      · subst hw0
        simp [Subsingleton.elim (lookupBv env 0 a) 0#0,
          Subsingleton.elim (lookupBv env 0 b) 0#0, Aig.evalLit_zero]
      · simp only [hw0, ↓reduceIte, Aig.evalLit_xor_one]
        let vaF : BitVec w := lookupBv env w a ^^^ (1#w <<< (w - 1))
        let vbF : BitVec w := lookupBv env w b ^^^ (1#w <<< (w - 1))
        let ax0 := mwwSlotAux witBs nFns nFrames (slotBase + 1 + s)
        let axL (k : Nat) := mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits (ax0 + k)
        let carryLit (k : Nat) : UInt32 := if k = 0 then 1 else axL (9 * (k - 1) + 8)
        let aFLit (k : Nat) : UInt32 :=
          if k == w - 1 then mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + a) k ^^^ 1
          else mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + a) k
        let bFLit (k : Nat) : UInt32 :=
          (if k == w - 1 then mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + b) k ^^^ 1
           else mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + b) k) ^^^ 1
        have hFlip := getLsbD_xor_msb (Nat.pos_of_ne_zero hw0)
        have hChain := addChain_sound hwf (w := w) (cin0 := true)
          (aLit := aFLit) (bLit := bFLit) (carryLit := carryLit) rfl
          (fun k hk => ⟨_, _, _, _, _, _, _, by
            simpa [carryLit, aFLit, bFLit, axL, ax0] using hFa k hk⟩)
          ρ vaF (~~~vbF)
          (fun k hk => by
            dsimp only [aFLit, vaF]; rw [hFlip _ hk]
            by_cases htop : (k == w - 1) = true
            · simp [htop, Aig.evalLit_xor_one, hOpLookup haLt haW k hk]
            · simp [htop, hOpLookup haLt haW k hk])
          (fun k hk => by
            dsimp only [bFLit, vbF]
            rw [BitVec.getLsbD_not, decide_eq_true hk, Bool.true_and, hFlip _ hk]
            by_cases htop : (k == w - 1) = true <;>
              simp [htop, Aig.evalLit_xor_one, hOpLookup hbLt hbW k hk])
        have hCar : g.evalLit ρ (axL (9 * (w - 1) + 8)) =
            BitVec.carry w vaF (~~~vbF) true := by simpa [carryLit, hw0] using hChain.1
        rw [hCar]
        have hultEq : (!BitVec.carry w vaF (~~~vbF) true) = vaF.ult vbF :=
          (BitVec.ult_eq_not_carry ..).symm
        change (!BitVec.carry w vaF (~~~vbF) true) = _
        rw [hultEq, slt_eq_ult_flipMsb_mw (Nat.pos_of_ne_zero hw0)]
        cases BitVec.slt (lookupBv env w a) (lookupBv env w b) <;> simp
  | extract aw lo len a =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2, hp3⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, haW, hEq⟩
      simp only [hp0, hp1, hp2, hp3] at houtW haLt haW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < len at hj
      change _ = ((lookupBv env aw a).extractLsb' lo len).getLsbD j
      rw [← hSlotEq, hEq j hj, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
      by_cases hlt : lo + j < aw
      · simp [hlt, hOpLookup haLt haW (lo + j) hlt]
      · simp only [hlt, ↓reduceIte, Aig.evalLit_zero]
        exact (BitVec.getLsbD_of_ge (lookupBv env aw a) (lo + j) (Nat.not_lt.mp hlt)).symm
  | concat w1 w2 hi lo =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2, hp3⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, hhiLt, hloLt, hhiW, hloW, hEq⟩
      simp only [hp0, hp1, hp2, hp3] at houtW hhiLt hloLt hhiW hloW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w1 + w2 at hj
      change _ = (lookupBv env w1 hi ++ lookupBv env w2 lo).getLsbD j
      rw [← hSlotEq, hEq j hj, BitVec.getLsbD_append]
      by_cases hlt : j < w2
      · simp [hlt, hOpLookup hloLt hloW j hlt]
      · simp [hlt, hOpLookup hhiLt hhiW (j - w2)
          (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hlt) (Nat.add_comm w1 w2 ▸ hj))]
  | zext aw w' a =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, haW, hEq⟩
      simp only [hp0, hp1, hp2] at houtW haLt haW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w' at hj
      change _ = ((lookupBv env aw a).setWidth w').getLsbD j
      rw [← hSlotEq, hEq j hj, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]
      by_cases hlt : j < aw
      · simp [hlt, hOpLookup haLt haW j hlt]
      · simp only [hlt, ↓reduceIte, Aig.evalLit_zero]
        exact (BitVec.getLsbD_of_ge (lookupBv env aw a) j (Nat.not_lt.mp hlt)).symm
  | sext aw w' a =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, haW, hEq⟩
      simp only [hp0, hp1, hp2] at houtW haLt haW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w' at hj
      change _ = ((lookupBv env aw a).signExtend w').getLsbD j
      rw [← hSlotEq, hEq j hj, BitVec.getLsbD_signExtend, decide_eq_true hj, Bool.true_and]
      by_cases hlt : j < aw
      · simp [hlt, hOpLookup haLt haW j hlt]
      · simp only [hlt, ↓reduceIte]
        by_cases haw0 : 0 < aw
        · simp only [haw0, ↓reduceIte,
            hOpLookup haLt haW (aw - 1) (Nat.sub_lt haw0 Nat.zero_lt_one)]
          rw [BitVec.msb_eq_getLsbD_last]
        · have h0 : aw = 0 := Nat.eq_zero_of_not_pos haw0; subst h0
          have ha0 : lookupBv env 0 a = 0#0 := Subsingleton.elim _ _
          simp [ha0, Aig.evalLit_zero]
  | rep ew n a =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, haLt, haW, hEq⟩
      simp only [hp0, hp1, hp2] at houtW haLt haW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < ew * n at hj
      change _ = (BitVec.replicate n (lookupBv env ew a)).getLsbD j
      have hewPos : 0 < ew := by
        cases ew with | zero => simp at hj | succ _ => exact Nat.zero_lt_succ _
      rw [← hSlotEq, hEq j hj]
      simp only [hewPos, ↓reduceIte, hOpLookup haLt haW (j % ew) (Nat.mod_lt j hewPos)]
      rw [BitVec.getLsbD_replicate]; simp [hj]
  | ite w c t f =>
      rcases hMatch with ⟨ht, hp0, hp1, hp2, hp3⟩; rw [ht] at hWit
      rcases hWit with ⟨_, _, houtW, hcLt, htLt, hfLt, hcW, htW, hfW, _, hEq⟩
      simp only [hp0, hp1, hp2, hp3] at houtW hcLt htLt hfLt hcW htW hfW hEq
      refine ⟨houtW, fun j hj => ?_⟩; change j < w at hj
      rw [← hSlotEq, (checkIteLit_sound hwf (hEq j hj)).2 ρ,
        hOpLookup hcLt hcW 0 (by decide), hOpLookup htLt htW j hj, hOpLookup hfLt hfW j hj]
      change _ = (if lookupBv env 1 c == 1#1 then lookupBv env w t else lookupBv env w f).getLsbD j
      rcases QType.bool_cases (lookupBv env 1 c) with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp

private theorem parseModWordOpsAux_drop_eq :
    ∀ (k : Nat) (pkgBs : List UInt8) (pos : Nat) (_hpos : pos ≤ pkgBs.length)
      (acc : Array ModWordOp) (res : Array ModWordOp × List UInt8),
      parseModWordOpsAux k (pkgBs.drop pos) acc = some res →
      ∃ endOff, pos ≤ endOff ∧ endOff ≤ pkgBs.length ∧ res.2 = pkgBs.drop endOff ∧
      ∃ hSz : res.1.size = acc.size + k,
      (∀ i (hi : i < acc.size),
        res.1[i]'(hSz.symm ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) = acc[i]'hi) ∧
      ∀ (g : Aig) (witBs : List UInt8)
        (nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase s0 : Nat),
        FrameOpsWitOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
          k s0 pos →
        ∀ j (hj : j < k),
          ∃ opOff,
            ModOpWitOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
              (s0 + j) opOff ∧
            ModOpMatches pkgBs opOff (res.1[acc.size + j]'(hSz.symm ▸ Nat.add_lt_add_left hj _))
  | 0, pkgBs, pos, hpos, acc, res, h => by
      dsimp only [parseModWordOpsAux] at h; cases h
      exact ⟨pos, Nat.le_refl _, hpos, rfl, (Nat.add_zero acc.size).symm, fun _ _ => rfl,
        fun _ _ _ _ _ _ _ _ _ _ _ _ j hj => nomatch hj⟩
  | k + 1, pkgBs, pos, _, acc, res, h => by
      dsimp only [parseModWordOpsAux] at h
      rcases hop : parseModWordOp (pkgBs.drop pos) with _ | ⟨op, rest⟩
      · rw [hop] at h; cases h
      rw [hop] at h
      obtain ⟨hPosLe, rfl, hOpM⟩ := parseModWordOp_drop_eq hop
      obtain ⟨endOff, hLe1, hLe2, hDropEnd, hSz, hPref, hRest⟩ :=
        parseModWordOpsAux_drop_eq k pkgBs _ hPosLe (acc.push op) res h
      have hSz' : res.1.size = acc.size + (k + 1) := by rw [hSz, Array.size_push, add1_comm]
      refine ⟨endOff, Nat.le_trans (Nat.le_add_right _ _) hLe1, hLe2, hDropEnd, hSz',
        fun i hi => by
          rw [hPref i (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi),
            Array.getElem_push_lt hi],
        fun g witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase s0 hF j hj => ?_⟩
      rcases hF with ⟨hHead, hTail⟩
      cases j with
      | zero =>
          refine ⟨pos, by simpa only [Nat.add_zero] using hHead, ?_⟩
          have heq : res.1[acc.size + 0]'(hSz'.symm ▸ Nat.add_lt_add_left hj _) = op := by
            have hp := hPref acc.size (by rw [Array.size_push]; exact Nat.lt_succ_self acc.size)
            rw [Array.getElem_push_eq] at hp; simpa only [Nat.add_zero] using hp
          rw [heq]; exact hOpM
      | succ j' =>
          have hStep := hRest g witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
            (s0 + 1) hTail j' (Nat.lt_of_succ_lt_succ hj)
          rcases hStep with ⟨opOff', hWit', hM'⟩
          refine ⟨opOff', by simpa only [add1_comm s0 j'] using hWit', ?_⟩
          simpa only [Array.size_push, add1_comm acc.size j'] using hM'

private theorem parseModWordFn_drop_eq {pkgBs : List UInt8} {fOff fEnd : Nat}
    {fn : ModWordFn} {rest : List UInt8}
    (hSpan : fOff + 16 ≤ fEnd ∧ fEnd ≤ pkgBs.length ∧
      W2agOpsSpan pkgBs (rdU32At pkgBs (fOff + 12)).toNat (fOff + 16) fEnd)
    (hParse : parseModWordFn (pkgBs.drop fOff) = some (fn, rest)) :
    rest = pkgBs.drop fEnd ∧
    fn.inW = (rdU32At pkgBs fOff).toNat ∧
    fn.outW = (rdU32At pkgBs (fOff + 4)).toNat ∧
    fn.outSlot = (rdU32At pkgBs (fOff + 8)).toNat ∧
    fn.stmts.size = (rdU32At pkgBs (fOff + 12)).toNat ∧
    ∀ (g : Aig) (witBs : List UInt8)
      (nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase : Nat),
      FrameOpsWitOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
        fn.stmts.size 0 (fOff + 16) →
      ∀ j (hj : j < fn.stmts.size),
        ∃ opOff,
          ModOpWitOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
            j opOff ∧
          ModOpMatches pkgBs opOff (fn.stmts[j]'hj) := by
  rcases hSpan with ⟨h16, hEndLe, hSp⟩
  have h16L : fOff + 16 ≤ pkgBs.length := Nat.le_trans h16 hEndLe
  unfold parseModWordFn at hParse
  rw [rdNat32Stream_drop (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 16) fOff) h16L)]
    at hParse; dsimp only [Bind.bind, Option.bind] at hParse
  rw [rdNat32Stream_drop (Nat.add_assoc fOff 4 4 ▸
    Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) fOff) h16L), Nat.add_assoc fOff 4 4]
    at hParse; dsimp only [Bind.bind, Option.bind] at hParse
  rw [rdNat32Stream_drop (Nat.add_assoc fOff 8 4 ▸
    Nat.le_trans (Nat.add_le_add_left (by decide : 12 ≤ 16) fOff) h16L), Nat.add_assoc fOff 8 4]
    at hParse; dsimp only [Bind.bind, Option.bind] at hParse
  rw [rdNat32Stream_drop (Nat.add_assoc fOff 12 4 ▸ h16L), Nat.add_assoc fOff 12 4]
    at hParse; dsimp only [Bind.bind, Option.bind] at hParse
  simp only [Array.mkEmpty_eq] at hParse
  rcases hops : parseModWordOpsAux (rdU32At pkgBs (fOff + 12)).toNat
      (pkgBs.drop (fOff + 16)) #[] with _ | ⟨stmts, rEnd⟩
  · rw [hops] at hParse; cases hParse
  rw [hops] at hParse; dsimp only [Bind.bind, Option.bind] at hParse
  cases hParse
  have hEndEq : ∀ (k pos : Nat) (acc : Array ModWordOp) (res : Array ModWordOp × List UInt8),
      W2agOpsSpan pkgBs k pos fEnd → parseModWordOpsAux k (pkgBs.drop pos) acc = some res →
      res.2 = pkgBs.drop fEnd := by
    intro k; induction k with
    | zero =>
        intro pos acc res hS hP
        dsimp only [W2agOpsSpan] at hS; subst hS
        dsimp only [parseModWordOpsAux] at hP; cases hP; rfl
    | succ k ih =>
        intro pos acc res hS hP
        rcases hS with ⟨_, _, _, _, hTail⟩
        dsimp only [parseModWordOpsAux] at hP
        rcases h1 : parseModWordOp (pkgBs.drop pos) with _ | ⟨op, r1⟩
        · rw [h1] at hP; cases hP
        rw [h1] at hP
        obtain ⟨_, rfl, _⟩ := parseModWordOp_drop_eq h1
        exact ih _ _ res hTail hP
  obtain ⟨_, _, _, _, hSz, _, hOps⟩ := parseModWordOpsAux_drop_eq _ pkgBs (fOff + 16) h16L _ _ hops
  have hSz' : stmts.size = (rdU32At pkgBs (fOff + 12)).toNat := by
    simpa only [Array.size_empty, Nat.zero_add] using hSz
  refine ⟨hEndEq _ _ _ _ hSp hops, rfl, rfl, rfl, hSz',
    fun g witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase hF j hj => ?_⟩
  have hO := hOps g witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase 0
    (hSz' ▸ hF) j (hSz' ▸ hj)
  simpa only [Nat.zero_add, Array.size_empty] using hO

private theorem parseModWordPkg_fns_match {pkgBs witBs : List UInt8} {pkg : ModWordPkg}
    (hWitLen : 12 ≤ pkgBs.length)
    (hPkgTable : PkgTableOkRaw pkgBs witBs)
    (hNFnsEq : (rdU32At pkgBs 8).toNat = (rdU32At witBs 4).toNat)
    (hParse : parseModWordPkg pkgBs = some pkg) :
    pkg.fns.size = (rdU32At witBs 4).toNat ∧
    ∀ f (hf : f < pkg.fns.size),
      let fOff := (rdU32At witBs (mwwFnMetaOff + 8 * f)).toNat
      let fn := pkg.fns[f]'hf
      fn.inW = (rdU32At pkgBs fOff).toNat ∧
      fn.outW = (rdU32At pkgBs (fOff + 4)).toNat ∧
      fn.outSlot = (rdU32At pkgBs (fOff + 8)).toNat ∧
      fn.stmts.size = (rdU32At pkgBs (fOff + 12)).toNat ∧
      ∀ (g : Aig) (nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase : Nat),
        FrameOpsWitOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
          fn.stmts.size 0 (fOff + 16) →
        ∀ j (hj : j < fn.stmts.size),
          ∃ opOff,
            ModOpWitOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
              j opOff ∧
            ModOpMatches pkgBs opOff (fn.stmts[j]'hj) := by
  rcases hPkgTable with ⟨hOff0, _, hFnsAll⟩
  let nFns := (rdU32At witBs 4).toNat
  unfold parseModWordPkg at hParse
  have hP0 : pkgBs = pkgBs.drop 0 := rfl
  rw [hP0, rd32Stream_drop (Nat.le_trans (by decide) hWitLen)] at hParse
  dsimp only [Bind.bind, Option.bind] at hParse
  rw [rd32Stream_drop (Nat.le_trans (by decide) hWitLen)] at hParse
  dsimp only [Bind.bind, Option.bind] at hParse
  rw [rdNat32Stream_drop hWitLen] at hParse
  dsimp only [Bind.bind, Option.bind] at hParse
  split at hParse
  · cases hParse
  rw [hNFnsEq] at hParse
  simp only [Array.mkEmpty_eq] at hParse
  rcases hpf : parseModWordFnsAux nFns (pkgBs.drop 12) #[] with _ | ⟨fns, r4⟩
  · rw [hpf] at hParse; cases hParse
  rw [hpf] at hParse; dsimp only [Bind.bind, Option.bind] at hParse
  split at hParse
  · cases Option.some.inj hParse
    have hAux : ∀ (rem idx : Nat) (acc : Array ModWordFn)
        (hSum : idx + rem = nFns) (hAcc : acc.size = idx),
        parseModWordFnsAux rem (pkgBs.drop (rdU32At witBs (mwwFnMetaOff + 8 * idx)).toNat) acc =
          some (fns, r4) →
        ∃ hFnsSz : fns.size = nFns,
        (∀ i (hi : i < idx),
          fns[i]'(hFnsSz.symm ▸ hSum ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) =
          acc[i]'(hAcc.symm ▸ hi)) ∧
        ∀ k (hk : k < rem),
          let f := idx + k
          let fOff := (rdU32At witBs (mwwFnMetaOff + 8 * f)).toNat
          let fn := fns[f]'(hFnsSz.symm ▸ hSum ▸ Nat.add_lt_add_left hk idx)
          fn.inW = (rdU32At pkgBs fOff).toNat ∧
          fn.outW = (rdU32At pkgBs (fOff + 4)).toNat ∧
          fn.outSlot = (rdU32At pkgBs (fOff + 8)).toNat ∧
          fn.stmts.size = (rdU32At pkgBs (fOff + 12)).toNat ∧
          ∀ (g : Aig) (nFns' nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase : Nat),
            FrameOpsWitOk g pkgBs witBs nFns' nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
              fn.stmts.size 0 (fOff + 16) →
            ∀ j (hj : j < fn.stmts.size),
              ∃ opOff,
                ModOpWitOk g pkgBs witBs nFns' nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
                  j opOff ∧
                ModOpMatches pkgBs opOff (fn.stmts[j]'hj) := by
      intro rem; induction rem with
      | zero =>
          intro idx acc hSum hAcc hP
          dsimp only [parseModWordFnsAux] at hP; cases hP
          exact ⟨hAcc.trans (Nat.add_zero idx ▸ hSum), fun _ _ => rfl, fun _ hk => nomatch hk⟩
      | succ rem' ih =>
          intro idx acc hSum hAcc hP
          dsimp only [parseModWordFnsAux] at hP
          rcases hf1 : parseModWordFn
              (pkgBs.drop (rdU32At witBs (mwwFnMetaOff + 8 * idx)).toNat) with _ | ⟨fn1, r1⟩
          · rw [hf1] at hP; cases hP
          rw [hf1] at hP
          have hIdxLt : idx < nFns := hSum ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ rem')
          have hFI := hFnsAll idx hIdxLt
          obtain ⟨rfl, hInW, hOutW, hOutS, hStSz, hOps⟩ :=
            parseModWordFn_drop_eq ⟨hFI.1, hFI.2.1, hFI.2.2.2.2.2.2⟩ hf1
          by_cases hRem0 : rem' = 0
          · subst hRem0
            dsimp only [parseModWordFnsAux] at hP; cases hP
            refine ⟨by rw [Array.size_push, hAcc]; exact hSum,
              fun i hi => Array.getElem_push_lt (hAcc.symm ▸ hi), fun k hk => ?_⟩
            have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
            have heq : (acc.push fn1)[idx]'(by rw [Array.size_push, hAcc]; exact Nat.lt_succ_self _)
                = fn1 := by simp only [hAcc.symm, Array.getElem_push_eq]
            dsimp only; simp only [Nat.add_zero]
            generalize hfEq : (acc.push fn1)[idx]'_ = fnTarget
            rw [hfEq] at heq; subst heq
            exact ⟨hInW, hOutW, hOutS, hStSz, fun g => hOps g witBs⟩
          · have hNextOff := hFI.2.2.1 (by
              change idx + 1 < nFns; rw [← hSum]
              exact Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.pos_of_ne_zero hRem0)) idx)
            rw [← hNextOff] at hP
            obtain ⟨hFsz, hPref, hRest⟩ :=
              ih (idx + 1) (acc.push fn1) (add1_comm idx rem' ▸ hSum)
                (by rw [Array.size_push, hAcc]) hP
            refine ⟨hFsz, fun i hi => by
              rw [hPref i (Nat.lt_succ_of_lt hi), Array.getElem_push_lt (hAcc.symm ▸ hi)],
              fun k hk => ?_⟩
            cases k with
            | zero =>
                have heq : fns[idx]'(hFsz.symm ▸ hIdxLt) = fn1 :=
                  (hPref idx (Nat.lt_succ_self idx)).trans (by
                    simp only [hAcc.symm, Array.getElem_push_eq])
                dsimp only; simp only [Nat.add_zero]
                generalize hfEq : fns[idx]'_ = fnTarget
                rw [hfEq] at heq; subst heq
                exact ⟨hInW, hOutW, hOutS, hStSz, fun g => hOps g witBs⟩
            | succ k' =>
                simpa only [add1_comm idx k'] using hRest k' (Nat.lt_of_succ_lt_succ hk)
    obtain ⟨hFsz, _, hAll⟩ := hAux nFns 0 #[] (Nat.zero_add nFns) rfl (by simpa [hOff0] using hpf)
    refine ⟨hFsz, fun f hf => ?_⟩
    simpa only [Nat.zero_add] using hAll f (hFsz ▸ hf)
  · cases hParse

/-- **Main Pure-Lean Modular Soundness Theorem (`modWordMiterRaw_sound`, `<= std3`):**
If `CecBufWf`, `CecTopoWfRaw`, `MwwBufWf`, `PkgTableOkRaw`, all `nFrames` `FrameWitOk`, and
`RootIoOkRaw` hold, then `ModWordMiterOk pkgBs cecBs witBs` holds! -/
theorem modWordMiterRaw_sound {pkgBs cecBs witBs : List UInt8}
    (_hCecWf : CecBufWf cecBs) (_hCecTopo : CecTopoWfRaw cecBs)
    (hMwwWf : MwwBufWf pkgBs cecBs witBs)
    (hPkgTable : PkgTableOkRaw pkgBs witBs)
    (hFrames : ∀ (g : Aig),
      g.A = (rdU32At cecBs 8).toNat →
      ∀ (hSz : g.nodes.size = (rdU32At cecBs 12).toNat),
      (∀ i (hi : i < (rdU32At cecBs 12).toNat),
        g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4))) →
      ∀ fr < (rdU32At witBs 8).toNat,
        FrameWitOk g pkgBs witBs
          (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
          (rdU32At witBs 12).toNat (rdU32At witBs 16).toNat (rdU32At witBs 20).toNat fr)
    (hRootIo : RootIoOkRaw pkgBs cecBs witBs) :
    ModWordMiterOk pkgBs cecBs witBs := by
  intro pkg origProb hPkgParse hCecParse
  have hCL := parseCecProb_layout hCecParse
  rcases hMwwWf with ⟨hP12, _, _, _, _, _, _, hNFnsEq, hFnsPos, _, hFrPos, _, _, _, _, hOutSum, _⟩
  let nFns := (rdU32At witBs 4).toNat; let nFrames := (rdU32At witBs 8).toNat
  let nTotalSlots := (rdU32At witBs 12).toNat; let nSlotLits := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat; let nConnPo := (rdU32At witBs 24).toNat
  let nFlop := (rdU32At witBs 28).toNat; let rootStateW := (rdU32At witBs 32).toNat
  let rootOutW := (rdU32At witBs 36).toNat
  obtain ⟨hPkgSz, hPkgFns⟩ := parseModWordPkg_fns_match hP12 hPkgTable hNFnsEq hPkgParse
  have hFramesProb : ∀ fr < nFrames,
      FrameWitOk origProb.orig pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux fr :=
    hFrames origProb.orig hCL.nPi_eq.symm hCL.nGates_eq.symm
      (fun i hi => hCL.gates_eq i (by rw [← hCL.nGates_eq]; exact hi))
  have hFrameSound : ∀ fr < nFrames, ∀ ρ : Nat → Bool,
      let fnIdx := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * fr)).toNat
      let slotBase := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * fr + 4)).toNat
      let fn := pkg.fns.getD fnIdx default
      let inBv : BitVec fn.inW := bvOfFn fun j =>
        origProb.orig.evalLit ρ (mwwSlotLit witBs nFns nFrames nTotalSlots slotBase j.val)
      ∀ j < fn.outW,
        origProb.orig.evalLit ρ
          (mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + fn.outSlot) j) =
        (pkg.evalFnW fnIdx fn.inW fn.outW inBv).getLsbD j := by
    intro fr
    induction fr using Nat.strongRecOn with
    | ind fr ih =>
      intro hfr ρ
      dsimp only
      have hFrW := hFramesProb fr hfr
      rcases hFrW with ⟨hFnLt, hSlotFit, hInWEq, _, hOutWEqF, hOpsWit⟩
      let fnIdx := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * fr)).toNat
      let slotBase := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * fr + 4)).toNat
      have hFnLtPkg : fnIdx < pkg.fns.size := by rw [hPkgSz]; exact hFnLt
      have hGetD : pkg.fns.getD fnIdx default = pkg.fns[fnIdx]'hFnLtPkg := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hFnLtPkg, Option.getD_some]
      let fn := pkg.fns[fnIdx]'hFnLtPkg
      have hFM := hPkgFns fnIdx hFnLtPkg
      rcases hFM with ⟨hFIn, hFOut, hFOutS, hFStSz, hFOps⟩
      have hFStOps := hFOps origProb.orig nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
        (by rw [hFStSz]; exact hOpsWit)
      let inBv : BitVec fn.inW := bvOfFn fun j =>
        origProb.orig.evalLit ρ (mwwSlotLit witBs nFns nFrames nTotalSlots slotBase j.val)
      let evalC (c : Nat) (v : BitVec (pkg.fns.getD c default).inW) :
          BitVec (pkg.fns.getD c default).outW :=
        if _ : c < fnIdx then pkg.evalFn c v else 0#(pkg.fns.getD c default).outW
      let envAt (k : Nat) : Array (Σ w : Nat, BitVec w) :=
        evalModWordOpsWith pkg evalC fnIdx #[⟨fn.inW, inBv⟩] (fn.stmts.toList.take k)
      have hStepInv : ∀ k ≤ fn.stmts.size,
          ∃ hEnvSz : (envAt k).size = 1 + k,
          ∀ u (hu : u < 1 + k),
            mwwSlotWidth witBs nFns nFrames (slotBase + u) = ((envAt k)[u]'(hEnvSz.symm ▸ hu)).1 ∧
            ∀ j < ((envAt k)[u]'(hEnvSz.symm ▸ hu)).1,
              origProb.orig.evalLit ρ
                (mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + u) j) =
              ((envAt k)[u]'(hEnvSz.symm ▸ hu)).2.getLsbD j := by
        intro k
        induction k with
        | zero =>
            intro _
            refine ⟨rfl, fun u hu => ?_⟩
            have hu0 : u = 0 := Nat.lt_one_iff.mp hu
            subst hu0
            refine ⟨by rw [Nat.add_zero, hInWEq, ← hFIn]; rfl, fun j hj => ?_⟩
            have hj' : j < fn.inW := hj
            change origProb.orig.evalLit ρ
                (mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + 0) j) =
              inBv.getLsbD j
            rw [Nat.add_zero]
            dsimp only [inBv]
            rw [getLsbD_bvOfFn _ j hj']
        | succ k ihk =>
            intro hk
            obtain ⟨hPrevSz, hPrevOk⟩ := ihk (Nat.le_of_succ_le hk)
            have hkLt : k < fn.stmts.size := hk
            have hTake : fn.stmts.toList.take (k + 1) =
                fn.stmts.toList.take k ++ [fn.stmts[k]'hkLt] := by
              rw [List.take_succ_eq_append_getElem (by simpa using hkLt)]; simp
            have hEnvStep : envAt (k + 1) =
                evalModWordOpsWith pkg evalC fnIdx (envAt k) [fn.stmts[k]'hkLt] := by
              dsimp only [envAt]; rw [hTake, evalModWordOpsWith_append]
            obtain ⟨opOff, hOpWit, hOpMatch⟩ := hFStOps k hkLt
            cases hOp : fn.stmts[k]'hkLt with
            | prim wop =>
                rw [hOp] at hOpMatch
                have hPrim :=
                  evalModPrimOp_of_wit hCL.orig_wf (ρ := ρ) hPrevSz hPrevOk hOpMatch hOpWit
                have hEnvPush : envAt (k + 1) =
                    (envAt k).push ⟨wop.outWidth, evalWordOp (envAt k) wop⟩ := by
                  rw [hEnvStep, hOp]; rfl
                have hNextSz : (envAt (k + 1)).size = 1 + (k + 1) := by
                  rw [hEnvPush, Array.size_push, hPrevSz, Nat.add_assoc]
                refine ⟨hNextSz, fun u hu => ?_⟩
                by_cases hult : u < 1 + k
                · have hPrevU := hPrevOk u hult
                  have hGet : (envAt (k + 1))[u]'(hNextSz.symm ▸ hu) =
                      (envAt k)[u]'(hPrevSz.symm ▸ hult) := by
                    simp only [hEnvPush]; exact Array.getElem_push_lt (hPrevSz.symm ▸ hult)
                  rw [hGet]; exact hPrevU
                · have hueq : u = 1 + k :=
                    Nat.le_antisymm (Nat.le_of_lt_succ (by rwa [← Nat.add_assoc] at hu))
                      (Nat.not_lt.mp hult)
                  subst hueq
                  have hpush : (envAt (k + 1))[1 + k]'(hNextSz.symm ▸ hu) =
                      ⟨wop.outWidth, evalWordOp (envAt k) wop⟩ := by
                    simp only [hEnvPush]
                    have hIdx : 1 + k = (envAt k).size := hPrevSz.symm
                    simp only [hIdx, Array.getElem_push_eq]
                  rw [hpush]
                  simpa only [← Nat.add_assoc] using hPrim
            | call calleeIdx cInW cOutW argSlot =>
                rw [hOp] at hOpMatch
                rcases hOpMatch with ⟨ht, hp0, hp1, hp2, hp3⟩
                dsimp only [ModOpWitOk] at hOpWit
                rw [ht] at hOpWit
                rcases hOpWit with ⟨_, _, hCalLt, hChLt, hChFnEq, hCInEq, hCOutEq, hOutWEq,
                  hArgLt, hArgWEq, hInCopy, hOutCopy⟩
                simp only [hp0, hp1, hp2] at hCalLt hChFnEq hCInEq hCOutEq hOutWEq
                simp only [hp0, hp1, hp2, hp3] at hArgLt hArgWEq hInCopy hOutCopy
                let childFr := mwwSlotAux witBs nFns nFrames (slotBase + 1 + k)
                have hChFnLt : calleeIdx < pkg.fns.size := hPkgSz.symm ▸ Nat.lt_trans hCalLt hFnLt
                have hChGetD : pkg.fns.getD calleeIdx default = pkg.fns[calleeIdx]'hChFnLt := by
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hChFnLt,
                    Option.getD_some]
                have hChM := hPkgFns calleeIdx hChFnLt
                have hChInW : (pkg.fns.getD calleeIdx default).inW = cInW := by
                  rw [hChGetD, hChM.1]; exact hCInEq
                have hChOutW : (pkg.fns.getD calleeIdx default).outW = cOutW := by
                  rw [hChGetD, hChM.2.1]; exact hCOutEq
                have hChOutS : (pkg.fns.getD calleeIdx default).outSlot =
                    (rdU32At pkgBs
                      ((rdU32At witBs (mwwFnMetaOff + 8 * calleeIdx)).toNat + 8)).toNat := by
                  rw [hChGetD, hChM.2.2.1]
                have hChSound := ih childFr hChLt (Nat.lt_trans hChLt hfr) ρ
                dsimp only at hChSound
                rw [hChFnEq] at hChSound
                have hArgLookup := evalSlot_of_prev hPrevSz hPrevOk hArgLt hArgWEq
                have hInBvEq :
                    (bvOfFn fun j : Fin (pkg.fns.getD calleeIdx default).inW =>
                      origProb.orig.evalLit ρ (mwwSlotLit witBs nFns nFrames nTotalSlots
                        (rdU32At witBs (mwwFrameMetaOff nFns + 8 * childFr + 4)).toNat j.val)) =
                    (lookupBv (envAt k) cInW argSlot).setWidth
                      (pkg.fns.getD calleeIdx default).inW := by
                  apply BitVec.eq_of_getLsbD_eq; intro j hj
                  rw [getLsbD_bvOfFn _ _ hj, hInCopy j (hChInW ▸ hj), hArgLookup j (hChInW ▸ hj),
                    BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]
                have hCallVal : ∀ j < cOutW,
                    origProb.orig.evalLit ρ
                      (mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + (1 + k)) j) =
                    ((evalC calleeIdx ((lookupBv (envAt k) cInW argSlot).setWidth
                        (pkg.fns.getD calleeIdx default).inW)).setWidth cOutW).getLsbD j := by
                  intro j hj
                  rw [hOutCopy j hj, ← hChOutS, hChSound j (hChOutW ▸ hj), hInBvEq]
                  unfold ModWordPkg.evalFnW evalC
                  simp only [hCalLt, ↓reduceDIte]
                  rw [BitVec.getLsbD_setWidth, decide_eq_true (hChOutW.symm ▸ hj), Bool.true_and,
                    BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]
                  congr 1; congr 1
                  apply BitVec.eq_of_getLsbD_eq; intro i hi
                  simp [BitVec.getLsbD_setWidth]
                have hEnvPush : envAt (k + 1) =
                    (envAt k).push ⟨cOutW,
                      if calleeIdx < fnIdx then
                        (evalC calleeIdx ((lookupBv (envAt k) cInW argSlot).setWidth
                          (pkg.fns.getD calleeIdx default).inW)).setWidth cOutW
                      else 0#cOutW⟩ := by
                  rw [hEnvStep, hOp]; rfl
                have hNextSz : (envAt (k + 1)).size = 1 + (k + 1) := by
                  rw [hEnvPush, Array.size_push, hPrevSz, Nat.add_assoc]
                refine ⟨hNextSz, fun u hu => ?_⟩
                by_cases hult : u < 1 + k
                · have hPrevU := hPrevOk u hult
                  have hGet : (envAt (k + 1))[u]'(hNextSz.symm ▸ hu) =
                      (envAt k)[u]'(hPrevSz.symm ▸ hult) := by
                    simp only [hEnvPush]; exact Array.getElem_push_lt (hPrevSz.symm ▸ hult)
                  rw [hGet]; exact hPrevU
                · have hueq : u = 1 + k :=
                    Nat.le_antisymm (Nat.le_of_lt_succ (by rwa [← Nat.add_assoc] at hu))
                      (Nat.not_lt.mp hult)
                  subst hueq
                  have hpush : (envAt (k + 1))[1 + k]'(hNextSz.symm ▸ hu) =
                      ⟨cOutW, (evalC calleeIdx ((lookupBv (envAt k) cInW argSlot).setWidth
                        (pkg.fns.getD calleeIdx default).inW)).setWidth cOutW⟩ := by
                    simp only [hEnvPush]
                    have hIdx : 1 + k = (envAt k).size := hPrevSz.symm
                    simp only [hIdx, Array.getElem_push_eq, hCalLt, ↓reduceIte]
                  refine ⟨by rw [hpush]; simpa only [← Nat.add_assoc] using hOutWEq,
                    fun j hj => ?_⟩
                  rw [hpush] at hj ⊢
                  exact hCallVal j hj
      have hFin := hStepInv fn.stmts.size (Nat.le_refl _)
      have hOutSLt : fn.outSlot < 1 + fn.stmts.size := by
        have hFT := hPkgTable.2.2 fnIdx hFnLt
        rw [hFOutS, hFStSz]; exact hFT.2.2.2.2.2.1
      have hOutWBit : mwwSlotWidth witBs nFns nFrames (slotBase + fn.outSlot) = fn.outW := by
        rw [hFOutS, hFOut]; exact hOutWEqF
      have hEvBit := evalSlot_of_prev hFin.1 hFin.2 hOutSLt hOutWBit
      intro j hj
      have hj' : j < fn.outW := by simpa only [fn, ← hGetD] using hj
      have hTakeAll : fn.stmts.toList.take fn.stmts.size = fn.stmts.toList := by
        rw [← Array.length_toList]; exact List.take_length
      have hEvalFn : pkg.evalFnW fnIdx (pkg.fns.getD fnIdx default).inW
          (pkg.fns.getD fnIdx default).outW
          (bvOfFn fun k => origProb.orig.evalLit ρ
            (mwwSlotLit witBs nFns nFrames nTotalSlots slotBase k.val)) =
          (lookupBv (envAt fn.stmts.size) fn.outW fn.outSlot).setWidth
            (pkg.fns.getD fnIdx default).outW := by
        unfold ModWordPkg.evalFnW
        rw [ModWordPkg.evalFn_unfold]
        dsimp only [envAt]; rw [hTakeAll]
        have hEqIn : (pkg.fns.getD fnIdx default).inW = fn.inW := by rw [hGetD]
        have hEqOut : (pkg.fns.getD fnIdx default).outW = fn.outW := by rw [hGetD]
        have hEqSt : (pkg.fns.getD fnIdx default).stmts = fn.stmts := by rw [hGetD]
        have hEqOS : (pkg.fns.getD fnIdx default).outSlot = fn.outSlot := by rw [hGetD]
        have hEnv0Eq :
            (#[⟨(pkg.fns.getD fnIdx default).inW,
              (bvOfFn fun k : Fin (pkg.fns.getD fnIdx default).inW => origProb.orig.evalLit ρ
                (mwwSlotLit witBs nFns nFrames nTotalSlots slotBase k.val)).setWidth
                (pkg.fns.getD fnIdx default).inW⟩] : Array (Σ w : Nat, BitVec w)) =
            #[⟨fn.inW, inBv⟩] := by
          generalize (pkg.fns.getD fnIdx default).inW = w at hEqIn ⊢
          subst hEqIn; simp [inBv]
        rw [hEqSt, hEqOS, hEnv0Eq]
        generalize (pkg.fns.getD fnIdx default).outW = ow at hEqOut ⊢
        subst hEqOut; simp only [BitVec.setWidth_eq]; rfl
      rw [hEvalFn, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and, hGetD]
      exact hEvBit j hj'
  rcases hRootIo with ⟨hRootFnIdx, hRootOutEq, _, hRootInBd, hPoEq, hRmapEq⟩
  have hRootLtPkg : nFns - 1 < pkg.fns.size := hPkgSz.symm ▸ Nat.sub_lt hFnsPos Nat.zero_lt_one
  have hRootGetD : pkg.fns.getD (nFns - 1) default = pkg.fns[nFns - 1]'hRootLtPkg := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hRootLtPkg, Option.getD_some]
  have hRootM := hPkgFns (nFns - 1) hRootLtPkg
  have hRootInW : (pkg.fns.getD (pkg.fns.size - 1) default).inW =
      (rdU32At pkgBs (rdU32At witBs (mwwFnMetaOff + 8 * (nFns - 1))).toNat).toNat := by
    rw [hPkgSz, hRootGetD, hRootM.1]
  have hRootOutW : (pkg.fns.getD (pkg.fns.size - 1) default).outW = rootStateW + rootOutW := by
    rw [hPkgSz, hRootGetD, hRootM.2.1]; exact hRootOutEq
  have hRootOutS : (pkg.fns.getD (pkg.fns.size - 1) default).outSlot =
      (rdU32At pkgBs ((rdU32At witBs (mwwFnMetaOff + 8 * (nFns - 1))).toNat + 8)).toNat := by
    rw [hPkgSz, hRootGetD, hRootM.2.2.1]
  have hOrigOutsLen : origProb.outs.length = nConnPo + nFlop := by
    rw [← hCL.nOut_eq, hOutSum]
  refine ⟨hCL.orig_wf, by rw [hPkgSz]; exact hFnsPos, hRootOutW, hOrigOutsLen,
    fun k hk => by rw [← hCL.nPi_eq]; exact hRootInBd k (hRootInW ▸ hk),
    fun j hj => (hPoEq j hj).1, fun u hu => (hRmapEq u hu).1, fun ρ => ?_⟩
  have hRootEv := hFrameSound (nFrames - 1) (Nat.sub_lt hFrPos Nat.zero_lt_one) ρ
  dsimp only at hRootEv
  rw [hRootFnIdx, ← hPkgSz] at hRootEv
  refine ⟨fun j hj => ?_, fun u hu => ?_⟩
  · have hPj := hPoEq j hj
    have hjLen : j < origProb.outs.length :=
      hOrigOutsLen.symm ▸ Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
    have hOutJ := hCL.outs_eq j hjLen
    have hGetDJ : origProb.outs.getD j (0, 0) = origProb.outs[j]'hjLen := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLen, Option.getD_some]
    rw [hGetDJ, hOutJ]; dsimp only
    rw [← hCL.nGates_eq, hPj.2, ← hRootOutS]
    exact hRootEv (mwwPoIdxAt witBs j)
      (hRootOutW.symm ▸ Nat.lt_of_lt_of_le hPj.1 (Nat.le_add_left _ _))
  · have hRu := hRmapEq u hu
    have huLen : nConnPo + u < origProb.outs.length :=
      hOrigOutsLen.symm ▸ Nat.add_lt_add_left hu nConnPo
    have hOutU := hCL.outs_eq (nConnPo + u) huLen
    have hGetDU : origProb.outs.getD (nConnPo + u) (0, 0) = origProb.outs[nConnPo + u]'huLen := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huLen, Option.getD_some]
    rw [hGetDU, hOutU]; dsimp only
    rw [← hCL.nGates_eq, hRu.2]
    have hBit : origProb.orig.evalLit ρ
        (mwwSlotLit witBs nFns nFrames nTotalSlots
          ((rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFrames - 1) + 4)).toNat +
            (pkg.fns.getD (pkg.fns.size - 1) default).outSlot)
          (rootOutW + (mwwRmapWordAt witBs u >>> 1).toNat)) =
        (pkg.evalFnW (pkg.fns.size - 1)
          (pkg.fns.getD (pkg.fns.size - 1) default).inW
          (pkg.fns.getD (pkg.fns.size - 1) default).outW
          (bvOfFn fun k => origProb.orig.evalLit ρ (mwwRootInLit witBs k.val))).getLsbD
          (rootOutW + (mwwRmapWordAt witBs u >>> 1).toNat) :=
      hRootEv (rootOutW + (mwwRmapWordAt witBs u >>> 1).toNat)
        (hRootOutW.symm ▸ Nat.add_comm rootOutW rootStateW ▸ Nat.add_lt_add_left hRu.1 rootOutW)
    rw [← hRootOutS]
    cases hInv : ((mwwRmapWordAt witBs u &&& 1) == 0)
    · have h1 : (mwwRmapWordAt witBs u &&& 1) = 1 := by
        have hlt : (mwwRmapWordAt witBs u &&& 1).toNat < 2 := by
          rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
          exact Nat.mod_lt _ (by decide)
        have hne : (mwwRmapWordAt witBs u &&& 1) ≠ 0 := by simpa using hInv
        apply UInt32.toNat_inj.mp
        have hne0 : (mwwRmapWordAt witBs u &&& 1).toNat ≠ 0 := fun hz =>
          hne (UInt32.toNat_inj.mp hz)
        exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.pos_of_ne_zero hne0)
      rw [h1, Aig.evalLit_xor_one, hBit]; simp [rootOutW]
    · have h0 : (mwwRmapWordAt witBs u &&& 1) = 0 := by simpa using hInv
      rw [h0, show ∀ x : UInt32, x ^^^ 0 = x from fun x =>
        congrArg UInt32.ofBitVec BitVec.xor_zero, hBit]
      simp [rootOutW]

/-- **Compositional `QSeqModule` Left-Miter Closure (`<= std3`):**
Composes `ModularFlatten.flattenModQSeq_sound` directly with `ModWordMiterOk` to establish
bit-exact agreement between `m.stepFn st inp` and the left-hand outputs `origProb.outs[*].1`
for EVERY valuation `ρ` whose root input literals evaluate to `State.pack st ++ In.pack inp`! -/
theorem qSeq_eq_origProb_left_of_modWordOk {In State Out : QType}
    {pkgBs cecBs witBs : List UInt8} {pkg : ModWordPkg} {origProb : CecProb}
    {callees : List (Option Nat)} (m : QSeqModule In State Out)
    (hPkg : parseModWordPkg pkgBs = some pkg)
    (hCec : parseCecProb cecBs = some origProb)
    (hOk : ModWordMiterOk pkgBs cecBs witBs)
    (hRoot : pkg.fns[pkg.fns.size - 1]? = some (flattenModQSeq callees m))
    (hWf : m.Wf)
    (hCallees : CalleesOk pkg (pkg.fns.size - 1) callees (m.step QType.interp QType.interpFn))
    (hStateW : (rdU32At witBs 32).toNat = State.size)
    (hOutW : (rdU32At witBs 36).toNat = Out.size)
    (ρ : Nat → Bool) (st : State.interp) (inp : In.interp)
    (hRootIn : ∀ k < State.size + In.size,
      origProb.orig.evalLit ρ (mwwRootInLit witBs k) =
        (State.pack st ++ In.pack inp).getLsbD k) :
    let nConnPo := (rdU32At witBs 24).toNat
    let nFlop := (rdU32At witBs 28).toNat
    let (st', out) := m.stepFn st inp
    origProb.orig.Wf ∧
    origProb.outs.length = nConnPo + nFlop ∧
    (∀ j < nConnPo,
      origProb.orig.evalLit ρ (origProb.outs.getD j (0, 0)).1 =
        (Out.pack out).getLsbD (mwwPoIdxAt witBs j)) ∧
    (∀ u < nFlop,
      let w := mwwRmapWordAt witBs u
      origProb.orig.evalLit ρ (origProb.outs.getD (nConnPo + u) (0, 0)).1 =
        ((State.pack st').getLsbD (w >>> 1).toNat ^^ ((w &&& 1) != 0))) := by
  have hM := hOk pkg origProb hPkg hCec
  rcases hM with ⟨hOrigWf, _, _, hOutsLen, _, hPoBd, hRmBd, hEval⟩
  have hGetD : pkg.fns.getD (pkg.fns.size - 1) default = flattenModQSeq callees m := by
    rw [Array.getD_eq_getD_getElem?, hRoot, Option.getD_some]
  have hInW : (pkg.fns.getD (pkg.fns.size - 1) default).inW = State.size + In.size := by
    rw [hGetD]; rfl
  have hOutWEq : (pkg.fns.getD (pkg.fns.size - 1) default).outW = State.size + Out.size := by
    rw [hGetD]; rfl
  have hStep := flattenModQSeq_sound pkg (pkg.fns.size - 1) callees m hRoot hWf hCallees st inp
  dsimp only at hStep
  have hEv := hEval ρ
  rcases hEv with ⟨hPoEv, hFlopEv⟩
  have hInBv :
      (bvOfFn fun k : Fin (pkg.fns.getD (pkg.fns.size - 1) default).inW =>
        origProb.orig.evalLit ρ (mwwRootInLit witBs k.val)).setWidth (State.size + In.size) =
      State.pack st ++ In.pack inp := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and,
      getLsbD_bvOfFn _ _ (hInW.symm ▸ hk), hRootIn k hk]
  have hRootBv :
      ∀ b < State.size + Out.size,
        (pkg.evalFnW (pkg.fns.size - 1)
          (pkg.fns.getD (pkg.fns.size - 1) default).inW
          (pkg.fns.getD (pkg.fns.size - 1) default).outW
          (bvOfFn fun k => origProb.orig.evalLit ρ (mwwRootInLit witBs k.val))).getLsbD b =
        (State.pack (m.stepFn st inp).1 ++ Out.pack (m.stepFn st inp).2).getLsbD b := by
    intro b hb
    rw [← hStep, ← hInBv]
    unfold ModWordPkg.evalFnW
    rw [BitVec.getLsbD_setWidth, decide_eq_true (hOutWEq.symm ▸ hb), Bool.true_and,
      BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and]
    congr 1; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      decide_eq_true (by simpa [Array.getD_eq_getD_getElem?] using hk),
      decide_eq_true (hInW ▸ hk)]
    rfl
  refine ⟨hOrigWf, hOutsLen, fun j hj => ?_, fun u hu => ?_⟩
  · have hpLt : mwwPoIdxAt witBs j < Out.size := hOutW ▸ hPoBd j hj
    rw [hPoEv j hj, hRootBv _ (Nat.lt_of_lt_of_le hpLt (Nat.le_add_left _ _)),
      BitVec.getLsbD_append]
    simp [hpLt, QSeqModule.stepFn]
  · have hgLt : (mwwRmapWordAt witBs u >>> 1).toNat < State.size := hStateW ▸ hRmBd u hu
    rw [hFlopEv u hu, hOutW,
      hRootBv _ (Nat.add_comm Out.size State.size ▸ Nat.add_lt_add_left hgLt Out.size),
      BitVec.getLsbD_append]
    have hNotLt : ¬ Out.size + (mwwRmapWordAt witBs u >>> 1).toNat < Out.size :=
      Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp only [hNotLt, ↓reduceIte, QSeqModule.stepFn]
    simp

/-- Lift `ModWordMiterRawOk` directly to semantic `ModWordMiterOk`. -/
theorem modWordMiterOk_of_rawOk {pkgBs cecBs witBs : List UInt8}
    (hRaw : ModWordMiterRawOk pkgBs cecBs witBs) :
    ModWordMiterOk pkgBs cecBs witBs :=
  modWordMiterRaw_sound hRaw.1 hRaw.2.1 hRaw.2.2.1 hRaw.2.2.2.1 hRaw.2.2.2.2.1 hRaw.2.2.2.2.2

/-- Extract semantic `ModWordMiterOk` directly from a passing `modWordToMiterPost`
(`obs.rc = 1#64`). -/
theorem modWordMiterOk_of_post {pkgBs cecBs witBs : List UInt8} {obs : NativeObs}
    (hPost : modWordToMiterPost #[pkgBs, cecBs, witBs] obs) (hrc : obs.rc = 1#64) :
    ModWordMiterOk pkgBs cecBs witBs :=
  modWordMiterOk_of_rawOk (modWordMiterRawOk_of_post hPost hrc)

/-- **Top-Level `QSeqModule → origProb.outs[*].1` Left-Miter Closure (`<= std3`):**
Composes `ModularFlatten.flattenModQSeq_sound` + a passing `modWordToMiterCheckProc`
(`obs.rc = 1#64`) postcondition into exact semantic equality between `m.stepFn st inp` and
`origProb.outs[*].1` (connected POs + `rmap`-permuted/inverted flops)! -/
theorem modWordPkg_eq_origProb_left_of_post
    {In State Out : QType}
    {pkgBs cecBs witBs : List UInt8} {obs : NativeObs}
    {pkg : ModWordPkg} {origProb : CecProb} {callees : List (Option Nat)}
    (m : QSeqModule In State Out)
    (hPost : modWordToMiterPost #[pkgBs, cecBs, witBs] obs) (hrc : obs.rc = 1#64)
    (hPkg : parseModWordPkg pkgBs = some pkg)
    (hCec : parseCecProb cecBs = some origProb)
    (hRoot : pkg.fns[pkg.fns.size - 1]? = some (flattenModQSeq callees m))
    (hWf : m.Wf)
    (hCallees : CalleesOk pkg (pkg.fns.size - 1) callees (m.step QType.interp QType.interpFn))
    (hStateW : (rdU32At witBs 32).toNat = State.size)
    (hOutW : (rdU32At witBs 36).toNat = Out.size)
    (ρ : Nat → Bool) (st : State.interp) (inp : In.interp)
    (hRootIn : ∀ k < State.size + In.size,
      origProb.orig.evalLit ρ (mwwRootInLit witBs k) =
        (State.pack st ++ In.pack inp).getLsbD k) :
    let nConnPo := (rdU32At witBs 24).toNat
    let nFlop := (rdU32At witBs 28).toNat
    let (st', out) := m.stepFn st inp
    origProb.orig.Wf ∧
    origProb.outs.length = nConnPo + nFlop ∧
    (∀ j < nConnPo,
      origProb.orig.evalLit ρ (origProb.outs.getD j (0, 0)).1 =
        (Out.pack out).getLsbD (mwwPoIdxAt witBs j)) ∧
    (∀ u < nFlop,
      let w := mwwRmapWordAt witBs u
      origProb.orig.evalLit ρ (origProb.outs.getD (nConnPo + u) (0, 0)).1 =
        ((State.pack st').getLsbD (w >>> 1).toNat ^^ ((w &&& 1) != 0))) :=
  qSeq_eq_origProb_left_of_modWordOk m hPkg hCec (modWordMiterOk_of_post hPost hrc)
    hRoot hWf hCallees hStateW hOutW ρ st inp hRootIn

#assert_std3 modWordMiterRaw_sound
#assert_std3 modWordMiterOk_of_rawOk
#assert_std3 modWordMiterOk_of_post
#assert_std3 qSeq_eq_origProb_left_of_modWordOk
#assert_std3 modWordPkg_eq_origProb_left_of_post

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
