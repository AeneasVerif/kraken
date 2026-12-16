/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.CborSpec
import LeanQbe.T.Native.Std3Guard

namespace LeanQbe.T.Examples.Codecs

/-! ## Declarative CBOR Grammar Bridge (`cborValidDetDepth` ↔ `CborDetItemD` / `CborDetItem`) -/

@[expose] public section

mutual

/-- Depth-bounded structural specification of an RFC 8949 §4.2.1 deterministic CBOR
item occupying prefix `bs.take len` using at most `d` active container frames
(empty arrays/maps require `0` frames, matching `cborValidDetDepth`). -/
inductive CborDetItemD : Nat → List UInt8 → Nat → Prop where
  | prim (d : Nat) (bs : List UInt8) (mt val p1 : Nat) :
      (mt == 0 || mt == 1 || mt == 7) = true → cborDecodeDetHeadAt bs 0 = some (mt, val, p1) →
      CborDetItemD d bs p1
  | bstr (d : Nat) (bs : List UInt8) (len p1 : Nat) :
      cborDecodeDetHeadAt bs 0 = some (2, len, p1) → p1 + len ≤ bs.length →
      CborDetItemD d bs (p1 + len)
  | tstr (d : Nat) (bs : List UInt8) (len p1 : Nat) :
      cborDecodeDetHeadAt bs 0 = some (3, len, p1) → p1 + len ≤ bs.length →
      validUtf8 (sliceRange bs p1 (p1 + len)) = true → CborDetItemD d bs (p1 + len)
  | arr0 (d : Nat) (bs : List UInt8) (p1 : Nat) :
      cborDecodeDetHeadAt bs 0 = some (4, 0, p1) → CborDetItemD d bs p1
  | arr (d : Nat) (bs : List UInt8) (cnt p1 endPos : Nat) :
      0 < cnt → cborDecodeDetHeadAt bs 0 = some (4, cnt, p1) →
      CborDetSeqD d (bs.drop p1) cnt (endPos - p1) → p1 ≤ endPos → CborDetItemD (d + 1) bs endPos
  | map0 (d : Nat) (bs : List UInt8) (p1 : Nat) :
      cborDecodeDetHeadAt bs 0 = some (5, 0, p1) → CborDetItemD d bs p1
  | map (d : Nat) (bs : List UInt8) (cnt p1 endPos : Nat) :
      0 < cnt → cborDecodeDetHeadAt bs 0 = some (5, cnt, p1) →
      CborDetMapD d (bs.drop p1) cnt none (endPos - p1) → p1 ≤ endPos →
      CborDetItemD (d + 1) bs endPos
  | tag (d : Nat) (bs : List UInt8) (tval p1 innerLen : Nat) :
      cborDecodeDetHeadAt bs 0 = some (6, tval, p1) → CborDetItemD d (bs.drop p1) innerLen →
      CborDetItemD (d + 1) bs (p1 + innerLen)

/-- Depth-bounded sequence of `cnt` contiguous deterministic CBOR items occupying `totLen` bytes. -/
inductive CborDetSeqD : Nat → List UInt8 → Nat → Nat → Prop where
  | nil (d : Nat) (bs : List UInt8) : CborDetSeqD d bs 0 0
  | cons (d : Nat) (bs : List UInt8) (cnt len1 lenRest : Nat) :
      CborDetItemD d bs len1 → CborDetSeqD d (bs.drop len1) cnt lenRest →
      CborDetSeqD d bs (cnt + 1) (len1 + lenRest)

/-- Depth-bounded map of `cnt` key-value pairs with strictly increasing bytewise lex keys. -/
inductive CborDetMapD : Nat → List UInt8 → Nat → Option (List UInt8) → Nat → Prop where
  | nil (d : Nat) (bs : List UInt8) (prev : Option (List UInt8)) : CborDetMapD d bs 0 prev 0
  | cons (d : Nat) (bs : List UInt8) (cnt : Nat) (prev : Option (List UInt8)) (lk lv lrest : Nat) :
      CborDetItemD d bs lk →
      (match prev with | none => True | some pk => cborLexLt pk (bs.take lk) = true) →
      CborDetItemD d (bs.drop lk) lv →
      CborDetMapD d (bs.drop (lk + lv)) cnt (some (bs.take lk)) lrest →
      CborDetMapD d bs (cnt + 1) prev (lk + lv + lrest)

end

end

public section

private theorem sliceRange_drop (bs : List UInt8) (pos a b : Nat) :
    sliceRange (bs.drop pos) a b = sliceRange bs (pos + a) (pos + b) := by
  simp only [sliceRange, List.drop_drop, Nat.add_sub_add_left]

private theorem some_triple_shift_iff (pos a b c mt val d : Nat) :
    (some (a, b, pos + c) = some (mt, val, pos + d)) ↔ (some (a, b, c) = some (mt, val, d)) := by
  simp only [Option.some.injEq, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩

private theorem cborDecodeDetHeadAt_drop (bs : List UInt8) (pos mt val d : Nat) :
    cborDecodeDetHeadAt bs pos = some (mt, val, pos + d) ↔
    cborDecodeDetHeadAt (bs.drop pos) 0 = some (mt, val, d) := by
  unfold cborDecodeDetHeadAt
  by_cases hlt : pos < bs.length
  · have hlt0 : 0 < (bs.drop pos).length := by simp; omega
    simp only [dite_eq_left hlt, dite_eq_left hlt0, List.getElem_drop, Nat.add_zero]
    by_cases hai : bs[pos].toNat % 32 < 24
    · simp only [hai, ↓reduceIte]; exact some_triple_shift_iff pos _ _ 1 mt val d
    · simp only [hai, ↓reduceIte]
      by_cases hai27 : bs[pos].toNat % 32 ≤ 27
      · simp only [hai27, ↓reduceIte]
        have hlen : (pos + 1 + cborArgBytes (bs[pos].toNat % 32) ≤ bs.length) ↔
            (1 + cborArgBytes (bs[pos].toNat % 32) ≤ (bs.drop pos).length) := by simp; omega
        by_cases hb : pos + 1 + cborArgBytes (bs[pos].toNat % 32) ≤ bs.length
        · have hb0 := hlen.mp hb
          simp only [hb, Nat.zero_add, hb0, ↓reduceIte]
          have hsl : sliceRange (bs.drop pos) 1 (1 + cborArgBytes (bs[pos].toNat % 32)) =
              sliceRange bs (pos + 1) (pos + 1 + cborArgBytes (bs[pos].toNat % 32)) := by
            rw [sliceRange_drop]; simp [Nat.add_assoc]
          rw [hsl]
          have hsh : ∀ {a b c : Nat},
              (some (a, b, pos + 1 + c) = some (mt, val, pos + d)) ↔
              (some (a, b, 1 + c) = some (mt, val, d)) := by
            intro a b c; rw [Nat.add_assoc]; exact some_triple_shift_iff pos a b (1 + c) mt val d
          by_cases hm7 : (bs[pos].toNat / 32 == 7) = true
          · simp only [hm7, ↓reduceIte]
            by_cases h24 : (bs[pos].toNat % 32 == 24) = true
            · simp only [h24, ↓reduceIte]; split <;> first | exact hsh | simp
            · simp only [h24, Bool.false_eq_true, ↓reduceIte]
              by_cases h25 : (bs[pos].toNat % 32 == 25) = true
              · simp only [h25, ↓reduceIte]; split <;> first | exact hsh | simp
              · simp only [h25, Bool.false_eq_true, ↓reduceIte]
                by_cases h26 : (bs[pos].toNat % 32 == 26) = true
                · simp only [h26, ↓reduceIte]; split <;> first | exact hsh | simp
                · simp only [h26, Bool.false_eq_true, ↓reduceIte]
                  split <;> first | exact hsh | simp
          · simp only [hm7, Bool.false_eq_true, ↓reduceIte]; split <;> first | exact hsh | simp
        · have hb0 : ¬ (1 + cborArgBytes (bs[pos].toNat % 32) ≤ (bs.drop pos).length) :=
            fun h => hb (hlen.mpr h)
          simp only [hb, Nat.zero_add, hb0, ↓reduceIte]; simp
      · simp [hai27]
  · have hlt0 : ¬ 0 < (bs.drop pos).length := by simp; omega
    simp only [dite_eq_right hlt, dite_eq_right hlt0]; simp

private theorem cborDecodeDetHeadAt_to_drop {bs : List UInt8} {pos mt val p1 : Nat}
    (h : cborDecodeDetHeadAt bs pos = some (mt, val, p1)) :
    pos < p1 ∧ p1 ≤ bs.length ∧ cborDecodeDetHeadAt (bs.drop pos) 0 = some (mt, val, p1 - pos) := by
  have hlt := cborDecodeDetHeadAt_pos_lt h
  obtain ⟨_, _, _, _, _, hgt, hle⟩ := cborDecodeDetHeadAt_spec hlt h
  refine ⟨hgt, hle, (cborDecodeDetHeadAt_drop bs pos mt val (p1 - pos)).mp ?_⟩
  rwa [Nat.add_sub_cancel' (Nat.le_of_lt hgt)]

private theorem cborDecodeDetHeadAt_of_drop {bs : List UInt8} {pos mt val d : Nat}
    (h : cborDecodeDetHeadAt (bs.drop pos) 0 = some (mt, val, d)) :
    0 < d ∧ pos + d ≤ bs.length ∧ cborDecodeDetHeadAt bs pos = some (mt, val, pos + d) := by
  have hbs := (cborDecodeDetHeadAt_drop bs pos mt val d).mpr h
  have hlt := cborDecodeDetHeadAt_pos_lt hbs
  obtain ⟨_, _, _, _, _, hgt, hle⟩ := cborDecodeDetHeadAt_spec hlt hbs
  exact ⟨by omega, hle, hbs⟩

mutual
theorem CborDetItemD.toItem {d : Nat} {bs : List UInt8} {len : Nat} :
    CborDetItemD d bs len → CborDetItem bs len
  | .prim _ bs mt val p1 hmt hd => .prim bs mt val p1 hmt hd
  | .bstr _ bs len p1 hd hle => .bstr bs len p1 hd hle
  | .tstr _ bs len p1 hd hle hutf => .tstr bs len p1 hd hle hutf
  | .arr0 _ bs p1 hd =>
      .arr bs 0 p1 p1 hd (by simpa using CborDetSeq.nil (bs.drop p1)) (Nat.le_refl _)
  | .arr _ bs cnt p1 endPos _ hd hseq hle => .arr bs cnt p1 endPos hd hseq.toSeq hle
  | .map0 _ bs p1 hd =>
      .map bs 0 p1 p1 hd (by simpa using CborDetMap.nil (bs.drop p1) none) (Nat.le_refl _)
  | .map _ bs cnt p1 endPos _ hd hmap hle => .map bs cnt p1 endPos hd hmap.toMap hle
  | .tag _ bs tval p1 innerLen hd hinner => .tag bs tval p1 innerLen hd hinner.toItem
theorem CborDetSeqD.toSeq {d : Nat} {bs : List UInt8} {cnt totLen : Nat} :
    CborDetSeqD d bs cnt totLen → CborDetSeq bs cnt totLen
  | .nil _ bs => .nil bs
  | .cons _ bs cnt len1 lenRest h1 hrest => .cons bs cnt len1 lenRest h1.toItem hrest.toSeq
theorem CborDetMapD.toMap {d : Nat} {bs : List UInt8} {cnt : Nat}
    {prev : Option (List UInt8)} {totLen : Nat} :
    CborDetMapD d bs cnt prev totLen → CborDetMap bs cnt prev totLen
  | .nil _ bs prev => .nil bs prev
  | .cons _ bs cnt prev lk lv lrest hk hlex hv hrest =>
      .cons bs cnt prev lk lv lrest hk.toItem hlex hv.toItem hrest.toMap
end

mutual
theorem CborDetItemD.mono {d d' : Nat} {bs : List UInt8} {len : Nat}
    (hle : d ≤ d') : CborDetItemD d bs len → CborDetItemD d' bs len
  | .prim _ bs mt val p1 hmt hd => .prim d' bs mt val p1 hmt hd
  | .bstr _ bs len p1 hd hb => .bstr d' bs len p1 hd hb
  | .tstr _ bs len p1 hd hb hu => .tstr d' bs len p1 hd hb hu
  | .arr0 _ bs p1 hd => .arr0 d' bs p1 hd
  | .arr _ bs cnt p1 endPos hpos hd hseq hpe =>
      match d', hle with
      | d1 + 1, hle => .arr d1 bs cnt p1 endPos hpos hd (hseq.mono (Nat.le_of_succ_le_succ hle)) hpe
  | .map0 _ bs p1 hd => .map0 d' bs p1 hd
  | .map _ bs cnt p1 endPos hpos hd hmap hpe =>
      match d', hle with
      | d1 + 1, hle => .map d1 bs cnt p1 endPos hpos hd (hmap.mono (Nat.le_of_succ_le_succ hle)) hpe
  | .tag _ bs tval p1 innerLen hd hinner =>
      match d', hle with
      | d1 + 1, hle => .tag d1 bs tval p1 innerLen hd (hinner.mono (Nat.le_of_succ_le_succ hle))
theorem CborDetSeqD.mono {d d' : Nat} {bs : List UInt8} {cnt totLen : Nat}
    (hle : d ≤ d') : CborDetSeqD d bs cnt totLen → CborDetSeqD d' bs cnt totLen
  | .nil _ bs => .nil d' bs
  | .cons _ bs cnt len1 lenRest h1 hrest =>
      .cons d' bs cnt len1 lenRest (h1.mono hle) (hrest.mono hle)
theorem CborDetMapD.mono {d d' : Nat} {bs : List UInt8} {cnt : Nat}
    {prev : Option (List UInt8)} {totLen : Nat}
    (hle : d ≤ d') : CborDetMapD d bs cnt prev totLen → CborDetMapD d' bs cnt prev totLen
  | .nil _ bs prev => .nil d' bs prev
  | .cons _ bs cnt prev lk lv lrest hk hlex hv hrest =>
      .cons d' bs cnt prev lk lv lrest (hk.mono hle) hlex (hv.mono hle) (hrest.mono hle)
end

private theorem cborDetSeq_zero_len {bs : List UInt8} {tot : Nat}
    (h : CborDetSeq bs 0 tot) : tot = 0 := by cases h; rfl
private theorem cborDetMap_zero_len {bs : List UInt8} {prev : Option (List UInt8)} {tot : Nat}
    (h : CborDetMap bs 0 prev tot) : tot = 0 := by cases h; rfl
private theorem cborDetSeqD_zero_len {d : Nat} {bs : List UInt8} {tot : Nat}
    (h : CborDetSeqD d bs 0 tot) : tot = 0 := by cases h; rfl

mutual
private theorem cborDetItem_bounds_depth {bs : List UInt8} {len : Nat} :
    CborDetItem bs len → 0 < len ∧ len ≤ bs.length ∧ CborDetItemD (len - 1) bs len
  | .prim bs mt val p1 hmt hd => by
      obtain ⟨hgt, hle, _⟩ := cborDecodeDetHeadAt_to_drop hd
      exact ⟨hgt, hle, .prim (p1 - 1) bs mt val p1 hmt hd⟩
  | .bstr bs len p1 hd hle => by
      obtain ⟨hgt, _, _⟩ := cborDecodeDetHeadAt_to_drop hd
      exact ⟨by omega, hle, .bstr (p1 + len - 1) bs len p1 hd hle⟩
  | .tstr bs len p1 hd hle hutf => by
      obtain ⟨hgt, _, _⟩ := cborDecodeDetHeadAt_to_drop hd
      exact ⟨by omega, hle, .tstr (p1 + len - 1) bs len p1 hd hle hutf⟩
  | .arr bs cnt p1 endPos hd hseq hpe => by
      obtain ⟨hgt, hle1, _⟩ := cborDecodeDetHeadAt_to_drop hd
      obtain ⟨hcnt, htot, hseqD⟩ := cborDetSeq_bounds_depth hseq
      simp only [List.length_drop] at htot
      by_cases hc0 : cnt = 0
      · subst hc0; have heq : endPos = p1 := by have := cborDetSeq_zero_len hseq; omega
        subst endPos; exact ⟨hgt, hle1, .arr0 (p1 - 1) bs p1 hd⟩
      · have hstep := CborDetItemD.arr (endPos - p1 - 1) bs cnt p1 endPos
          (Nat.pos_of_ne_zero hc0) hd hseqD hpe
        exact ⟨by omega, by omega, hstep.mono (by omega)⟩
  | .map bs cnt p1 endPos hd hmap hpe => by
      obtain ⟨hgt, hle1, _⟩ := cborDecodeDetHeadAt_to_drop hd
      obtain ⟨hcnt, htot, hmapD⟩ := cborDetMap_bounds_depth hmap
      simp only [List.length_drop] at htot
      by_cases hc0 : cnt = 0
      · subst hc0; have heq : endPos = p1 := by have := cborDetMap_zero_len hmap; omega
        subst endPos; exact ⟨hgt, hle1, .map0 (p1 - 1) bs p1 hd⟩
      · have hstep := CborDetItemD.map (endPos - p1 - 1) bs cnt p1 endPos
          (Nat.pos_of_ne_zero hc0) hd hmapD hpe
        exact ⟨by omega, by omega, hstep.mono (by omega)⟩
  | .tag bs tval p1 innerLen hd hinner => by
      obtain ⟨hgt, hle1, _⟩ := cborDecodeDetHeadAt_to_drop hd
      obtain ⟨hinPos, hinLe, hinD⟩ := cborDetItem_bounds_depth hinner
      simp only [List.length_drop] at hinLe
      exact ⟨by omega, by omega,
        (CborDetItemD.tag (innerLen - 1) bs tval p1 innerLen hd hinD).mono (by omega)⟩
private theorem cborDetSeq_bounds_depth {bs : List UInt8} {cnt totLen : Nat} :
    CborDetSeq bs cnt totLen →
    cnt ≤ totLen ∧ totLen ≤ bs.length ∧ CborDetSeqD (totLen - 1) bs cnt totLen
  | .nil bs => ⟨Nat.zero_le _, Nat.zero_le _, .nil 0 bs⟩
  | .cons bs cnt len1 lenRest h1 hrest => by
      obtain ⟨h1pos, h1le, h1D⟩ := cborDetItem_bounds_depth h1
      obtain ⟨hcnt, hrle, hrD⟩ := cborDetSeq_bounds_depth hrest
      simp only [List.length_drop] at hrle
      exact ⟨by omega, by omega, .cons (len1 + lenRest - 1) bs cnt len1 lenRest
        (h1D.mono (by omega)) (hrD.mono (by omega))⟩
private theorem cborDetMap_bounds_depth {bs : List UInt8} {cnt : Nat}
    {prev : Option (List UInt8)} {totLen : Nat} :
    CborDetMap bs cnt prev totLen →
    2 * cnt ≤ totLen ∧ totLen ≤ bs.length ∧ CborDetMapD (totLen - 1) bs cnt prev totLen
  | .nil bs prev => ⟨Nat.zero_le _, Nat.zero_le _, .nil 0 bs prev⟩
  | .cons bs cnt prev lk lv lrest hk hlex hv hrest => by
      obtain ⟨hkpos, hkle, hkD⟩ := cborDetItem_bounds_depth hk
      obtain ⟨hvpos, hvle, hvD⟩ := cborDetItem_bounds_depth hv
      obtain ⟨hcnt, hrle, hrD⟩ := cborDetMap_bounds_depth hrest
      simp only [List.length_drop] at hvle hrle
      exact ⟨by omega, by omega, .cons (lk + lv + lrest - 1) bs cnt prev lk lv lrest
        (hkD.mono (by omega)) hlex (hvD.mono (by omega)) (hrD.mono (by omega))⟩
end

theorem CborDetItem.bounds {bs : List UInt8} {len : Nat} (h : CborDetItem bs len) :
    0 < len ∧ len ≤ bs.length := let r := cborDetItem_bounds_depth h; ⟨r.1, r.2.1⟩
theorem CborDetItem.toItemD {bs : List UInt8} {len : Nat} (h : CborDetItem bs len) :
    CborDetItemD (len - 1) bs len := (cborDetItem_bounds_depth h).2.2

private theorem cborPopFrames_length_le (bs : List UInt8) (pos : Nat) :
    ∀ {stk stk' : List CborFrame}, cborPopFrames bs pos stk = some stk' → stk'.length ≤ stk.length
  | [], _, h => by simp [cborPopFrames] at h; subst h; exact Nat.le_refl _
  | fr :: rest, stk', h => by
      unfold cborPopFrames at h; split at h
      · split at h
        · exact Nat.le_trans (cborPopFrames_length_le bs pos h) (Nat.le_succ _)
        · cases h; exact Nat.le_refl _
      · split at h
        · cases h; exact Nat.le_refl _
        · split at h
          · dsimp only at h; split at h <;> cases h; exact Nat.le_refl _
          · split at h
            · exact Nat.le_trans (cborPopFrames_length_le bs pos h) (Nat.le_succ _)
            · cases h; exact Nat.le_refl _

/-- Remaining deterministic CBOR structure expected after an item finishes at `endPos`
with open frame stack `stk`. -/
private def CborAfterPop (maxDepth : Nat) (bs : List UInt8) : Nat → List CborFrame → Prop
  | endPos, [] => endPos = bs.length
  | endPos, fr :: rest =>
      let d := maxDepth - (fr :: rest).length
      if fr.kind == cborFrmArr then
        ∃ e, endPos ≤ e ∧ CborDetSeqD d (bs.drop endPos) (fr.rem - 1) (e - endPos) ∧
          CborAfterPop maxDepth bs e rest
      else if fr.kind == cborFrmMapKeyFirst then
        ∃ lv e, endPos + lv ≤ e ∧ CborDetItemD d (bs.drop endPos) lv ∧
          CborDetMapD d (bs.drop (endPos + lv)) (fr.rem - 1)
            (some (sliceRange bs fr.curStart endPos)) (e - (endPos + lv)) ∧
          CborAfterPop maxDepth bs e rest
      else if fr.kind == cborFrmMapKeyNext then
        cborLexLt (sliceRange bs fr.prevStart fr.prevEnd)
          (sliceRange bs fr.curStart endPos) = true ∧
        ∃ lv e, endPos + lv ≤ e ∧ CborDetItemD d (bs.drop endPos) lv ∧
          CborDetMapD d (bs.drop (endPos + lv)) (fr.rem - 1)
            (some (sliceRange bs fr.curStart endPos)) (e - (endPos + lv)) ∧
          CborAfterPop maxDepth bs e rest
      else
        ∃ e, endPos ≤ e ∧ CborDetMapD d (bs.drop endPos) (fr.rem - 1)
          (some (sliceRange bs fr.prevStart fr.prevEnd)) (e - endPos) ∧
          CborAfterPop maxDepth bs e rest

private theorem cborAfterPop_mapVal {maxDepth : Nat} {bs : List UInt8} {p : Nat}
    {fr : CborFrame} {rest : List CborFrame} (hk : fr.kind = cborFrmMapVal)
    (h : CborAfterPop maxDepth bs p (fr :: rest)) :
    ∃ e, p ≤ e ∧
      CborDetMapD (maxDepth - (rest.length + 1)) (bs.drop p) (fr.rem - 1)
        (some (sliceRange bs fr.prevStart fr.prevEnd)) (e - p) ∧
      CborAfterPop maxDepth bs e rest := by
  unfold CborAfterPop at h
  simp only [hk, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, cborFrmMapVal,
    beq_iff_eq, List.length_cons, show (3 = 0) ↔ False by decide,
    show (3 = 1) ↔ False by decide, show (3 = 2) ↔ False by decide, ↓reduceIte] at h
  exact h

private theorem cborPopFrames_sound {maxDepth : Nat} {bs : List UInt8} {p : Nat} :
    ∀ {stk stk' : List CborFrame},
      cborPopFrames bs p stk = some stk' →
      ((stk' = [] → p = bs.length) ∧
       (stk' ≠ [] → ∃ e, p ≤ e ∧
          CborDetItemD (maxDepth - stk'.length) (bs.drop p) (e - p) ∧
          CborAfterPop maxDepth bs e stk')) →
      CborAfterPop maxDepth bs p stk
  | [], stk', hpop, hnext => by simp [cborPopFrames] at hpop; subst hpop; exact hnext.1 rfl
  | fr :: rest, stk', hpop, hnext => by
      unfold cborPopFrames at hpop; unfold CborAfterPop
      by_cases hk0 : (fr.kind == cborFrmArr) = true
      · simp only [hk0, ↓reduceIte] at hpop ⊢
        by_cases hr : fr.rem ≤ 1
        · simp only [hr, ↓reduceIte] at hpop
          exact ⟨p, Nat.le_refl _,
            by rw [show fr.rem - 1 = 0 by omega, Nat.sub_self]; exact .nil _ _,
            cborPopFrames_sound hpop hnext⟩
        · simp only [hr, ↓reduceIte, Option.some.injEq] at hpop; subst hpop
          obtain ⟨e1, hp1, hit1, ha1⟩ := hnext.2 (by simp)
          unfold CborAfterPop at ha1; simp only [hk0, ↓reduceIte, List.length_cons] at ha1 hit1
          obtain ⟨e2, h12, hseq2, ha2⟩ := ha1
          have hseq := CborDetSeqD.cons (maxDepth - (rest.length + 1)) (bs.drop p)
            (fr.rem - 1 - 1) (e1 - p) (e2 - e1) hit1
            (by rw [List.drop_drop, Nat.add_sub_cancel' hp1]; exact hseq2)
          rw [show (fr.rem - 1 - 1) + 1 = fr.rem - 1 by omega,
            show (e1 - p) + (e2 - e1) = e2 - p by omega] at hseq
          exact ⟨e2, by omega, hseq, ha2⟩
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hpop ⊢
        by_cases hk1 : (fr.kind == cborFrmMapKeyFirst) = true
        · simp only [hk1, ↓reduceIte, Option.some.injEq] at hpop ⊢; subst hpop
          obtain ⟨e1, hp1, hit1, ha1⟩ := hnext.2 (by simp)
          obtain ⟨e2, h12, hmap2, ha2⟩ := cborAfterPop_mapVal rfl ha1
          refine ⟨e1 - p, e2, by omega, by simpa using hit1, ?_, ha2⟩
          rw [Nat.add_sub_cancel' hp1]; exact hmap2
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hpop ⊢
          by_cases hk2 : (fr.kind == cborFrmMapKeyNext) = true
          · simp only [hk2, ↓reduceIte] at hpop ⊢
            by_cases hlex : cborLexLt (sliceRange bs fr.prevStart fr.prevEnd)
                (sliceRange bs fr.curStart p) = true
            · simp only [hlex, ↓reduceIte, Option.some.injEq] at hpop; subst hpop
              obtain ⟨e1, hp1, hit1, ha1⟩ := hnext.2 (by simp)
              obtain ⟨e2, h12, hmap2, ha2⟩ := cborAfterPop_mapVal rfl ha1
              refine ⟨hlex, e1 - p, e2, by omega, by simpa using hit1, ?_, ha2⟩
              rw [Nat.add_sub_cancel' hp1]; exact hmap2
            · simp [hlex] at hpop
          · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at hpop ⊢
            by_cases hr : fr.rem ≤ 1
            · simp only [hr, ↓reduceIte] at hpop
              exact ⟨p, Nat.le_refl _,
                by rw [show fr.rem - 1 = 0 by omega, Nat.sub_self]; exact .nil _ _ _,
                cborPopFrames_sound hpop hnext⟩
            · simp only [hr, ↓reduceIte, Option.some.injEq] at hpop; subst hpop
              obtain ⟨e1, hp1, hit1, ha1⟩ := hnext.2 (by simp)
              unfold CborAfterPop at ha1
              simp only [cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, beq_iff_eq,
                List.length_cons, show (2 = 0) ↔ False by decide,
                show (2 = 1) ↔ False by decide, ↓reduceIte] at ha1 hit1
              obtain ⟨hlex, lv, e2, h12, hv, hmap2, ha2⟩ := ha1
              have hsl : (bs.drop p).take (e1 - p) = sliceRange bs p e1 := rfl
              have hmap := CborDetMapD.cons (maxDepth - (rest.length + 1)) (bs.drop p)
                (fr.rem - 1 - 1) (some (sliceRange bs fr.prevStart fr.prevEnd))
                (e1 - p) lv (e2 - (e1 + lv)) hit1 (by rwa [hsl])
                (by rw [List.drop_drop, Nat.add_sub_cancel' hp1]; exact hv)
                (by rw [List.drop_drop, show p + (e1 - p + lv) = e1 + lv by omega, hsl]
                    exact hmap2)
              rw [show (fr.rem - 1 - 1) + 1 = fr.rem - 1 by omega,
                show (e1 - p) + lv + (e2 - (e1 + lv)) = e2 - p by omega] at hmap
              exact ⟨e2, by omega, hmap, ha2⟩

private theorem cborRunDet_sound {maxDepth : Nat} {bs : List UInt8} :
    ∀ {fuel pos : Nat} {stk : List CborFrame},
      stk.length ≤ maxDepth →
      cborRunDet maxDepth bs fuel pos stk = true →
      ∃ endPos, pos ≤ endPos ∧
        CborDetItemD (maxDepth - stk.length) (bs.drop pos) (endPos - pos) ∧
        CborAfterPop maxDepth bs endPos stk
  | 0, _, _, _, h => by simp [cborRunDet] at h
  | fuel + 1, pos, stk, hdep, h => by
      unfold cborRunDet at h
      cases hst : cborStepDet maxDepth bs pos stk with
      | none => simp [hst] at h
      | some res =>
          rcases res with ⟨pos', stk', fin⟩
          simp only [hst] at h
          have finishPop : ∀ p,
              (match cborPopFrames bs p stk with
                | none => none | some s' => some (p, s', s'.isEmpty)) =
                some (pos', stk', fin) →
              CborAfterPop maxDepth bs p stk := by
            intro p hmatch
            cases hpop : cborPopFrames bs p stk with
            | none => simp [hpop] at hmatch
            | some s' =>
                simp only [hpop, Option.some.injEq, Prod.mk.injEq] at hmatch
                rcases hmatch with ⟨rfl, rfl, rfl⟩
                refine cborPopFrames_sound hpop ⟨fun hs0 => by subst hs0; simp at h; exact h,
                  fun hne => ?_⟩
                have hf : s'.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
                simp only [hf] at h
                exact cborRunDet_sound (Nat.le_trans (cborPopFrames_length_le bs _ hpop) hdep) h
          unfold cborStepDet at hst
          cases hd : cborDecodeDetHeadAt bs pos with
          | none => simp [hd] at hst
          | some tr =>
              rcases tr with ⟨mt, val, p1⟩; simp only [hd] at hst
              obtain ⟨hgt, hle1, hd0⟩ := cborDecodeDetHeadAt_to_drop hd
              by_cases hprim : (mt == 0 || mt == 1 || mt == 7) = true
              · simp only [hprim, ↓reduceIte] at hst
                exact ⟨p1, Nat.le_of_lt hgt, .prim _ _ mt val (p1 - pos) hprim hd0,
                  finishPop p1 hst⟩
              · simp only [hprim, Bool.false_eq_true, ↓reduceIte] at hst
                by_cases h2 : (mt == 2) = true
                · have hm2 := beq_iff_eq.mp h2; subst hm2; simp only [h2, ↓reduceIte] at hst
                  split at hst
                  · next hfit =>
                    refine ⟨p1 + val, by omega, ?_, finishPop (p1 + val) hst⟩
                    rw [show p1 + val - pos = (p1 - pos) + val by omega]
                    exact .bstr _ _ val (p1 - pos) hd0 (by simp; omega)
                  · cases hst
                · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hst
                  by_cases h3 : (mt == 3) = true
                  · have hm3 := beq_iff_eq.mp h3; subst hm3; simp only [h3, ↓reduceIte] at hst
                    split at hst
                    · next hfit =>
                      split at hst
                      · next hu =>
                        refine ⟨p1 + val, by omega, ?_, finishPop (p1 + val) hst⟩
                        rw [show p1 + val - pos = (p1 - pos) + val by omega]
                        refine .tstr _ _ val (p1 - pos) hd0 (by simp; omega) ?_
                        rw [sliceRange_drop, show pos + (p1 - pos) = p1 by omega,
                          show pos + (p1 - pos + val) = p1 + val by omega]
                        exact hu
                      · cases hst
                    · cases hst
                  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hst
                    by_cases h4 : (mt == 4) = true
                    · have hm4 := beq_iff_eq.mp h4; subst hm4; simp only [h4, ↓reduceIte] at hst
                      by_cases hv0 : (val == 0) = true
                      · have hv := beq_iff_eq.mp hv0; subst hv; simp only [hv0, ↓reduceIte] at hst
                        exact ⟨p1, Nat.le_of_lt hgt, .arr0 _ _ (p1 - pos) hd0, finishPop p1 hst⟩
                      · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hst
                        split at hst
                        · next hok =>
                          simp only [Option.some.injEq, Prod.mk.injEq] at hst
                          rcases hst with ⟨rfl, rfl, rfl⟩
                          have hvalPos : 0 < val := Nat.pos_of_ne_zero fun e => by simp [e] at hv0
                          have hstkLt := of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
                          obtain ⟨e1, hp1e1, hit1, ha1⟩ := cborRunDet_sound (by simp; omega) h
                          unfold CborAfterPop at ha1
                          simp only [cborFrmArr, beq_self_eq_true, ↓reduceIte] at ha1
                          obtain ⟨e2, h12, hseq2, ha2⟩ := ha1
                          have hseq := CborDetSeqD.cons (maxDepth - (stk.length + 1)) (bs.drop p1)
                            (val - 1) (e1 - p1) (e2 - e1) (by simpa using hit1)
                            (by rw [List.drop_drop, Nat.add_sub_cancel' hp1e1]; exact hseq2)
                          rw [show (val - 1) + 1 = val by omega,
                            show (e1 - p1) + (e2 - e1) = e2 - p1 by omega] at hseq
                          have hitem := CborDetItemD.arr (maxDepth - (stk.length + 1))
                            (bs.drop pos) val (p1 - pos) (e2 - pos) hvalPos hd0
                            (by rw [List.drop_drop, Nat.add_sub_cancel' (Nat.le_of_lt hgt),
                                  show e2 - pos - (p1 - pos) = e2 - p1 by omega]; exact hseq)
                            (by omega)
                          rw [show maxDepth - (stk.length + 1) + 1 = maxDepth - stk.length by omega]
                            at hitem
                          exact ⟨e2, by omega, hitem, ha2⟩
                        · cases hst
                    · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hst
                      by_cases h5 : (mt == 5) = true
                      · have hm5 := beq_iff_eq.mp h5; subst hm5; simp only [h5, ↓reduceIte] at hst
                        by_cases hv0 : (val == 0) = true
                        · have hv := beq_iff_eq.mp hv0; subst hv; simp only [hv0, ↓reduceIte] at hst
                          exact ⟨p1, Nat.le_of_lt hgt, .map0 _ _ (p1 - pos) hd0, finishPop p1 hst⟩
                        · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hst
                          split at hst
                          · next hok =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hst
                            rcases hst with ⟨rfl, rfl, rfl⟩
                            have hvalPos : 0 < val := Nat.pos_of_ne_zero fun e => by simp [e] at hv0
                            have hstkLt := of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
                            obtain ⟨e1, hp1e1, hit1, ha1⟩ := cborRunDet_sound (by simp; omega) h
                            unfold CborAfterPop at ha1
                            simp only [cborFrmArr, cborFrmMapKeyFirst, beq_iff_eq,
                              show (1 = 0) ↔ False by decide, ↓reduceIte] at ha1
                            obtain ⟨lv, e2, h12, hv, hmap2, ha2⟩ := ha1
                            have hsl : (bs.drop p1).take (e1 - p1) = sliceRange bs p1 e1 := rfl
                            have hmap := CborDetMapD.cons (maxDepth - (stk.length + 1)) (bs.drop p1)
                              (val - 1) none (e1 - p1) lv (e2 - (e1 + lv))
                              (by simpa using hit1) trivial
                              (by rw [List.drop_drop, Nat.add_sub_cancel' hp1e1]; exact hv)
                              (by rw [List.drop_drop,
                                    show p1 + (e1 - p1 + lv) = e1 + lv by omega, hsl]; exact hmap2)
                            rw [show (val - 1) + 1 = val by omega,
                              show (e1 - p1) + lv + (e2 - (e1 + lv)) = e2 - p1 by omega] at hmap
                            have hitem := CborDetItemD.map (maxDepth - (stk.length + 1))
                              (bs.drop pos) val (p1 - pos) (e2 - pos) hvalPos hd0
                              (by rw [List.drop_drop, Nat.add_sub_cancel' (Nat.le_of_lt hgt),
                                    show e2 - pos - (p1 - pos) = e2 - p1 by omega]; exact hmap)
                              (by omega)
                            rw [show maxDepth - (stk.length + 1) + 1 =
                                maxDepth - stk.length by omega] at hitem
                            exact ⟨e2, by omega, hitem, ha2⟩
                          · cases hst
                      · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hst
                        by_cases h6 : (mt == 6) = true
                        · have hm6 := beq_iff_eq.mp h6; subst hm6; simp only [h6, ↓reduceIte] at hst
                          split at hst
                          · next hok =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hst
                            rcases hst with ⟨rfl, rfl, rfl⟩
                            have hstkLt := of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
                            obtain ⟨e1, hp1e1, hit1, ha1⟩ := cborRunDet_sound (by simp; omega) h
                            unfold CborAfterPop at ha1
                            simp only [cborFrmArr, beq_self_eq_true, ↓reduceIte] at ha1
                            obtain ⟨e2, h12, hseq2, ha2⟩ := ha1
                            have he2 : e2 = e1 := by have := cborDetSeqD_zero_len hseq2; omega
                            subst e2
                            have hitem := CborDetItemD.tag (maxDepth - (stk.length + 1))
                              (bs.drop pos) val (p1 - pos) (e1 - p1) hd0
                              (by rw [List.drop_drop, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
                                  simpa using hit1)
                            rw [show (p1 - pos) + (e1 - p1) = e1 - pos by omega,
                              show maxDepth - (stk.length + 1) + 1 =
                                maxDepth - stk.length by omega] at hitem
                            exact ⟨e1, by omega, hitem, ha2⟩
                          · cases hst
                        · simp [h6] at hst

/-- Continuation condition after completing a CBOR item at position `p` with stack `stk`. -/
private def CborContRun (maxDepth : Nat) (bs : List UInt8) (p : Nat)
    (stk : List CborFrame) : Prop :=
  match cborPopFrames bs p stk with
  | none => False
  | some [] => p = bs.length
  | some stk' => cborRunDet maxDepth bs (bs.length - p + 1) p stk' = true

private theorem cborRunDet_step_cont {maxDepth : Nat} {bs : List UInt8}
    {pos p : Nat} {stk : List CborFrame}
    (hstep : cborStepDet maxDepth bs pos stk =
      match cborPopFrames bs p stk with
      | none => none | some stk' => some (p, stk', stk'.isEmpty))
    (hgt : pos < p) (hle : p ≤ bs.length) (hcont : CborContRun maxDepth bs p stk) :
    cborRunDet maxDepth bs (bs.length - pos + 1) pos stk = true := by
  unfold cborRunDet; rw [hstep]; unfold CborContRun at hcont
  cases hp : cborPopFrames bs p stk with
  | none => simp [hp] at hcont
  | some stk' =>
      simp only [hp] at hcont ⊢
      cases stk' with
      | nil => simp [hcont]
      | cons fr rest =>
          simp only [List.isEmpty_cons]
          rw [cborRunDet_fuel_irrel maxDepth bs p (fr :: rest)
            (bs.length - pos) (bs.length - p + 1) hle (by omega) (Nat.le_refl _)]
          exact hcont
private theorem cborRunDet_step_push {maxDepth : Nat} {bs : List UInt8}
    {pos p1 : Nat} {stk stk' : List CborFrame} (hgt : pos < p1) (hle : p1 ≤ bs.length)
    (hnext : cborRunDet maxDepth bs (bs.length - p1 + 1) p1 stk' = true)
    (hstep : cborStepDet maxDepth bs pos stk = some (p1, stk', false)) :
    cborRunDet maxDepth bs (bs.length - pos + 1) pos stk = true := by
  unfold cborRunDet; rw [hstep]; dsimp only
  rw [cborRunDet_fuel_irrel maxDepth bs p1 stk'
    (bs.length - pos) (bs.length - p1 + 1) hle (by omega) (Nat.le_refl _)]
  exact hnext
mutual
private theorem cborDetItemD_runDet {maxDepth : Nat} {bs : List UInt8}
    {d : Nat} {xs : List UInt8} {len : Nat} (h : CborDetItemD d xs len) :
    ∀ {pos : Nat} {stk : List CborFrame},
      xs = bs.drop pos → pos ≤ bs.length → stk.length + d ≤ maxDepth →
      CborContRun maxDepth bs (pos + len) stk →
      cborRunDet maxDepth bs (bs.length - pos + 1) pos stk = true := by
  intro pos stk hxs hpos hdep hcont
  match h with
  | .prim _ _ mt val p1 hmt hd =>
      subst hxs; obtain ⟨hp1pos, hle, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      exact cborRunDet_step_cont (p := pos + p1)
        (by simp [cborStepDet, hdbs, hmt]; cases cborPopFrames bs (pos + p1) stk <;> rfl)
        (by omega) hle hcont
  | .bstr _ _ blen p1 hd hble =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      simp only [List.length_drop] at hble
      exact cborRunDet_step_cont (p := pos + p1 + blen)
        (by simp [cborStepDet, hdbs, show blen ≤ bs.length - (pos + p1) by omega]
            cases cborPopFrames bs (pos + p1 + blen) stk <;> rfl)
        (by omega) (by omega) (by simpa [Nat.add_assoc] using hcont)
  | .tstr _ _ tlen p1 hd htle hutf =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      simp only [List.length_drop] at htle; rw [sliceRange_drop] at hutf
      exact cborRunDet_step_cont (p := pos + p1 + tlen)
        (by simp [cborStepDet, hdbs, show tlen ≤ bs.length - (pos + p1) by omega,
              Nat.add_assoc, hutf]
            cases cborPopFrames bs (pos + (p1 + tlen)) stk <;> rfl)
        (by omega) (by omega) (by simpa [Nat.add_assoc] using hcont)
  | .arr0 _ _ p1 hd =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      exact cborRunDet_step_cont (p := pos + p1)
        (by simp [cborStepDet, hdbs]; cases cborPopFrames bs (pos + p1) stk <;> rfl)
        (by omega) hle1 hcont
  | .arr _ _ cnt p1 endPos hcnt hd hseq hpe =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      have hcntNe : (cnt == 0) = false := beq_false_of_ne (Nat.ne_of_gt hcnt)
      obtain ⟨hcntLe, htotLe, _⟩ := cborDetSeq_bounds_depth hseq.toSeq
      simp only [List.length_drop, List.drop_drop] at htotLe
      exact cborRunDet_step_push (stk' := ⟨cborFrmArr, cnt, 0, 0, 0⟩ :: stk) (by omega) hle1
        (cborDetSeqD_runDet hseq hcnt (stk := stk) (by rw [List.drop_drop]) hle1 (by omega)
          (by rw [show pos + p1 + (endPos - p1) = pos + endPos by omega]; exact hcont))
        (by simp [cborStepDet, hdbs, hcntNe, show cnt ≤ bs.length - (pos + p1) by omega,
              show stk.length < maxDepth by omega])
  | .map0 _ _ p1 hd =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      exact cborRunDet_step_cont (p := pos + p1)
        (by simp [cborStepDet, hdbs]; cases cborPopFrames bs (pos + p1) stk <;> rfl)
        (by omega) hle1 hcont
  | .map _ _ cnt p1 endPos hcnt hd hmap hpe =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      have hcntNe : (cnt == 0) = false := beq_false_of_ne (Nat.ne_of_gt hcnt)
      obtain ⟨hcntLe, htotLe, _⟩ := cborDetMap_bounds_depth hmap.toMap
      simp only [List.length_drop, List.drop_drop] at htotLe
      exact cborRunDet_step_push
        (stk' := ⟨cborFrmMapKeyFirst, cnt, 0, 0, pos + p1⟩ :: stk) (by omega) hle1
        (cborDetMapD_runDet hmap hcnt (stk := stk) (by rw [List.drop_drop]) hle1 (by omega)
          (Or.inl ⟨rfl, rfl⟩)
          (by rw [show pos + p1 + (endPos - p1) = pos + endPos by omega]; exact hcont))
        (by simp [cborStepDet, hdbs, hcntNe, show cnt ≤ (bs.length - (pos + p1)) / 2 by omega,
              show stk.length < maxDepth by omega])
  | .tag _ _ tval p1 innerLen hd hinner =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      obtain ⟨hinPos, hinLe⟩ := hinner.toItem.bounds
      simp only [List.length_drop, List.drop_drop] at hinLe
      exact cborRunDet_step_push (stk' := ⟨cborFrmArr, 1, 0, 0, 0⟩ :: stk) (by omega) hle1
        (cborDetItemD_runDet hinner (stk := ⟨cborFrmArr, 1, 0, 0, 0⟩ :: stk)
          (by rw [List.drop_drop]) hle1 (by simp; omega)
          (by unfold CborContRun at hcont ⊢
              simpa [cborPopFrames, cborFrmArr, Nat.add_assoc] using hcont))
        (by simp [cborStepDet, hdbs, show pos + p1 < bs.length by omega,
              show stk.length < maxDepth by omega])
private theorem cborDetSeqD_runDet {maxDepth : Nat} {bs : List UInt8}
    {d : Nat} {xs : List UInt8} {cnt totLen : Nat}
    (h : CborDetSeqD d xs cnt totLen) (hcnt : 0 < cnt) :
    ∀ {pos : Nat} {stk : List CborFrame},
      xs = bs.drop pos → pos ≤ bs.length → stk.length + d < maxDepth →
      CborContRun maxDepth bs (pos + totLen) stk →
      cborRunDet maxDepth bs (bs.length - pos + 1) pos
        (⟨cborFrmArr, cnt, 0, 0, 0⟩ :: stk) = true := by
  intro pos stk hxs hpos hdep hcont
  match h with
  | .nil _ _ => omega
  | .cons _ _ cnt' len1 lenRest h1 hrest =>
      subst hxs; obtain ⟨h1pos, h1le⟩ := h1.toItem.bounds; simp only [List.length_drop] at h1le
      refine cborDetItemD_runDet h1 rfl hpos (by simp; omega) ?_
      cases cnt' with
      | zero =>
          cases hrest with
          | nil => unfold CborContRun at hcont ⊢; simpa [cborPopFrames, cborFrmArr] using hcont
      | succ k =>
          unfold CborContRun
          rw [show cborPopFrames bs (pos + len1) (⟨cborFrmArr, k + 1 + 1, 0, 0, 0⟩ :: stk) =
              some (⟨cborFrmArr, k + 1, 0, 0, 0⟩ :: stk) by simp [cborPopFrames, cborFrmArr]]
          exact cborDetSeqD_runDet hrest (Nat.succ_pos k) (by rw [List.drop_drop]) (by omega) hdep
            (by simpa [Nat.add_assoc] using hcont)

private theorem cborDetMapD_runDet {maxDepth : Nat} {bs : List UInt8}
    {d : Nat} {xs : List UInt8} {cnt : Nat} {prev : Option (List UInt8)} {totLen : Nat}
    (h : CborDetMapD d xs cnt prev totLen) (hcnt : 0 < cnt) :
    ∀ {pos : Nat} {stk : List CborFrame} {fr : CborFrame},
      xs = bs.drop pos → pos ≤ bs.length → stk.length + d < maxDepth →
      ((prev = none ∧ fr = ⟨cborFrmMapKeyFirst, cnt, 0, 0, pos⟩) ∨
       (∃ ps pe, prev = some (sliceRange bs ps pe) ∧
          fr = ⟨cborFrmMapKeyNext, cnt, ps, pe, pos⟩)) →
      CborContRun maxDepth bs (pos + totLen) stk →
      cborRunDet maxDepth bs (bs.length - pos + 1) pos (fr :: stk) = true := by
  intro pos stk fr hxs hpos hdep hfr hcont
  match h with
  | .nil _ _ _ => omega
  | .cons _ _ cnt' prev lk lv lrest hk hlex hv hrest =>
      subst hxs; obtain ⟨hkpos, hkle⟩ := hk.toItem.bounds
      obtain ⟨hvpos, hvle⟩ := hv.toItem.bounds; simp only [List.length_drop] at hkle hvle
      refine cborDetItemD_runDet hk rfl hpos (by simp; omega) ?_
      have hpopK : cborPopFrames bs (pos + lk) (fr :: stk) =
          some (⟨cborFrmMapVal, cnt' + 1, pos, pos + lk, pos⟩ :: stk) := by
        rcases hfr with ⟨rfl, rfl⟩ | ⟨ps, pe, rfl, rfl⟩
        · simp [cborPopFrames, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapVal]
        · have hsl : sliceRange bs pos (pos + lk) = (bs.drop pos).take lk := by simp [sliceRange]
          simp [cborPopFrames, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext,
            cborFrmMapVal, hsl, hlex]
      unfold CborContRun; rw [hpopK]
      refine cborDetItemD_runDet hv (by rw [List.drop_drop]) (by omega) (by simp; omega) ?_
      cases cnt' with
      | zero =>
          cases hrest with
          | nil =>
              unfold CborContRun at hcont ⊢
              simpa [cborPopFrames, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext,
                cborFrmMapVal, Nat.add_assoc] using hcont
      | succ k =>
          unfold CborContRun
          rw [show cborPopFrames bs (pos + lk + lv)
              (⟨cborFrmMapVal, k + 1 + 1, pos, pos + lk, pos⟩ :: stk) =
              some (⟨cborFrmMapKeyNext, k + 1, pos, pos + lk, pos + lk + lv⟩ :: stk) by
            simp [cborPopFrames, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, cborFrmMapVal]]
          have hsl : (bs.drop pos).take lk = sliceRange bs pos (pos + lk) := by simp [sliceRange]
          exact cborDetMapD_runDet hrest (Nat.succ_pos k) (by rw [List.drop_drop, Nat.add_assoc])
            (by omega) hdep (Or.inr ⟨pos, pos + lk, by rw [hsl], rfl⟩)
            (by simpa [Nat.add_assoc] using hcont)
end

/-- Exact equivalence between `cborValidDetDepth` and `CborDetItemD` (`≤ std3`). -/
theorem cborValidDetDepth_iff_CborDetItemD (maxDepth : Nat) (bs : List UInt8) :
    cborValidDetDepth maxDepth bs = true ↔ CborDetItemD maxDepth bs bs.length := by
  constructor
  · intro h
    obtain ⟨endPos, _, hit, ha⟩ := cborRunDet_sound (Nat.zero_le maxDepth)
      (Bool.and_eq_true_iff.mp h).2
    have hend : endPos = bs.length := ha; subst hend; simpa using hit
  · intro h
    obtain ⟨hpos, _⟩ := h.toItem.bounds
    have hne : (!bs.isEmpty) = true := by cases bs with | nil => simp at hpos | cons _ _ => rfl
    have hrun := cborDetItemD_runDet (maxDepth := maxDepth) (bs := bs) h
      (pos := 0) (stk := []) (by simp) (Nat.zero_le _) (by simp)
      (by simp [CborContRun, cborPopFrames])
    simp only [Nat.sub_zero] at hrun; simp [cborValidDetDepth, hne, hrun]

/-- Soundness of `cborValidDetDepth` against `CborDetItem` (`≤ std3`). -/
theorem cborValidDetDepth_sound {maxDepth : Nat} {bs : List UInt8}
    (h : cborValidDetDepth maxDepth bs = true) : CborDetItem bs bs.length :=
  ((cborValidDetDepth_iff_CborDetItemD maxDepth bs).mp h).toItem

/-- Completeness of `cborValidDetDepth` for any depth-bounded `CborDetItemD` (`≤ std3`). -/
theorem cborValidDetDepth_complete {maxDepth : Nat} {bs : List UInt8}
    (h : CborDetItemD maxDepth bs bs.length) : cborValidDetDepth maxDepth bs = true :=
  (cborValidDetDepth_iff_CborDetItemD maxDepth bs).mpr h

/-- Completeness of `cborValidDetDepth` when `bs.length - 1 ≤ maxDepth` (`≤ std3`). -/
theorem cborValidDetDepth_complete_of_item {maxDepth : Nat} {bs : List UInt8}
    (h : CborDetItem bs bs.length) (hd : bs.length - 1 ≤ maxDepth) :
    cborValidDetDepth maxDepth bs = true :=
  cborValidDetDepth_complete (h.toItemD.mono hd)

/-- Unconditional equivalence between `cborValidDet` and `CborDetItem` (`≤ std3`). -/
theorem cborValidDet_iff_CborDetItem (bs : List UInt8) :
    cborValidDet bs = true ↔ CborDetItem bs bs.length :=
  ⟨cborValidDetDepth_sound, fun h => cborValidDetDepth_complete_of_item h (Nat.sub_le _ _)⟩

#assert_std3 cborValidDetDepth_iff_CborDetItemD
#assert_std3 cborValidDetDepth_sound
#assert_std3 cborValidDetDepth_complete
#assert_std3 cborValidDetDepth_complete_of_item
#assert_std3 cborValidDet_iff_CborDetItem
end

end LeanQbe.T.Examples.Codecs
