/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Pure Helpers & Invariants for `Proofs.Forward` (`Proofs.Forward.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Extends `Proofs.Dense.Basic` with:
1. `BitVec` mask/flag helpers (`PH_SUBSUME`, `PH_GARB`, `PW_BIN_FLAG`, `i8` domain checks).
2. Watch-slice step, append, shrink, reset, defrag, push, and binary-extension lemmas.
3. Arena `PH_SUBSUME` toggle, `nsz == 2` garb+rewrite, and `PH_SHRK` shrink preservation lemmas.
4. Literal-mark and CNF self-subsuming resolution / strengthening lemmas.
5. `CoreWitnessInv` ↔ `ClauseTrailOk` (`assignUnit`, `addBin`) and `ArrSet` carving helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pure `BitVec`, Domain & Indexing Helpers -/

public theorem fwd_xor1_mod2 (a : Nat) : (a ^^^ 1) % 2 = 1 - a % 2 := by
  have htb : (a ^^^ 1).testBit 0 = !(a.testBit 0) := by
    rw [Nat.testBit_xor]; cases a.testBit 0 <;> decide
  have h1 : ∀ n : Nat, n.testBit 0 = decide (n % 2 = 1) := fun n => Nat.testBit_zero n
  rw [h1, h1] at htb
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : (a ^^^ 1) % 2 = 0 ∨ (a ^^^ 1) % 2 = 1 := by omega
  rcases ha with h0 | h1' <;> rcases hb with k0 | k1 <;> simp_all

public theorem fwd_bv32_bit_disj (x mask target : BitVec 32)
    (hm : (target &&& mask) = 0#32) :
    ((x ||| target) &&& mask) = (x &&& mask) ∧
    ((x &&& ~~~target) &&& mask) = (x &&& mask) := by
  have h1 : ((x ||| target) &&& mask) = (x &&& mask) := by
    ext i hi
    have hmi := congrArg (·[i]) hm
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at hmi
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    rw [Bool.and_or_distrib_right, hmi, Bool.or_false]
  have h2 : ((x &&& ~~~target) &&& mask) = (x &&& mask) := by
    ext i hi
    have hmi := congrArg (·[i]) hm
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at hmi
    simp only [BitVec.getElem_and, BitVec.getElem_not]
    cases h : mask[i]
    · simp
    · simp only [h, Bool.and_true] at hmi ⊢
      simp [hmi]
  exact ⟨h1, h2⟩

public theorem fwd_bit24_or_pres (x : BitVec 32) :
    ((x ||| 0x01000000#32) &&& 0x00080000#32) = (x &&& 0x00080000#32) ∧
    ((x ||| 0x01000000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) :=
  ⟨(fwd_bv32_bit_disj x 0x00080000#32 0x01000000#32 (by decide)).1,
   (fwd_bv32_bit_disj x 0x00800000#32 0x01000000#32 (by decide)).1⟩

public theorem fwd_bit24_clear_pres (x : BitVec 32) :
    ((x &&& ~~~0x01000000#32) &&& 0x00080000#32) = (x &&& 0x00080000#32) ∧
    ((x &&& ~~~0x01000000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) :=
  ⟨(fwd_bv32_bit_disj x 0x00080000#32 0x01000000#32 (by decide)).2,
   (fwd_bv32_bit_disj x 0x00800000#32 0x01000000#32 (by decide)).2⟩

public theorem fwd_garb_sub_bits (x : BitVec 32) :
    (((x ||| 0x00080000#32) ||| 0x01000000#32) &&& 0x00080000#32) ≠ 0#32 ∧
    (((x ||| 0x00080000#32) ||| 0x01000000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) := by
  have h1 := bv32_or_garb_bits x
  have h2 := fwd_bit24_or_pres (x ||| 0x00080000#32)
  exact ⟨by rw [h2.1]; exact h1.1, by rw [h2.2]; exact h1.2.2⟩

public theorem fwd_bv32_ne_sent_of_lt {x : BitVec 32} (hlt : x.toNat < 2 ^ 31) :
    x ≠ 0xFFFFFFFF#32 := fun h => by
  have := congrArg BitVec.toNat h; simp at this; omega

public theorem fwd_bv32_mask_7fffffff_eq {x : BitVec 32} (hlt : x.toNat < 2 ^ 31) :
    (x &&& 0x7FFFFFFF#32) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

public theorem fwd_bv32_or_bin_flag {ot : BitVec 32} (hlt : ot.toNat < 2 ^ 31 - 1) :
    let w := (ot &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    (w &&& 0x80000000#32) ≠ 0#32 ∧
    w ≠ 0xFFFFFFFF#32 ∧
    (w &&& 0x7FFFFFFF#32) = ot := by
  intro w
  have hmask : (ot &&& 0x7FFFFFFF#32) = ot := fwd_bv32_mask_7fffffff_eq (by omega)
  have hbit31 : (w &&& 0x80000000#32) = 0x80000000#32 := by
    ext i hi
    simp only [w, BitVec.getElem_and, BitVec.getElem_or]
    cases (0x80000000#32 : BitVec 32)[i] <;> simp
  have hnz : (w &&& 0x80000000#32) ≠ 0#32 := by rw [hbit31]; decide
  have hlo : (w &&& 0x7FFFFFFF#32) = ot := by
    have h1 := (fwd_bv32_bit_disj (ot &&& 0x7FFFFFFF#32) 0x7FFFFFFF#32 0x80000000#32
      (by decide)).1
    rw [h1, BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x7FFFFFFF#32) = 0x7FFFFFFF#32 by decide,
      hmask]
  have hne : w ≠ 0xFFFFFFFF#32 := by
    intro heq
    have := congrArg (· &&& 0x7FFFFFFF#32) heq
    rw [hlo] at this
    have hnat := congrArg BitVec.toNat this
    simp at hnat; omega
  exact ⟨hnz, hne, hlo⟩

public theorem fwd_bv8_dom_pos_sle {v : BitVec 8} (hd : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (h : (v.signExtend 32).sle 0#32 = false) : v = 1#8 := by
  rcases hd with rfl | rfl | rfl <;> simp_all

public theorem fwd_bv8_dom_pos_slt {v : BitVec 8} (hd : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (h : (0#32 : BitVec 32).slt (v.signExtend 32) = true) : v = 1#8 := by
  rcases hd with rfl | rfl | rfl <;> simp_all

public theorem fwd_bv8_dom_neg_slt {v : BitVec 8} (hd : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (h : (v.signExtend 32).slt 0#32 = true) : v = 0xFF#8 := by
  rcases hd with rfl | rfl | rfl <;> simp_all

public theorem fwd_bv32_or_shrk_bits (x : BitVec 32) :
    ((x ||| 0x00800000#32) &&& 0x00800000#32) ≠ 0#32 ∧
    ((x ||| 0x00800000#32) &&& 0x00080000#32) = (x &&& 0x00080000#32) := by
  refine ⟨fun h => ?_, (fwd_bv32_bit_disj x 0x00080000#32 0x00800000#32 (by decide)).1⟩
  have h23 := congrArg (·[23]) h
  revert h23; simp [show (0x00800000#32 : BitVec 32)[23] = true by decide]

/-! ## 2. Watch-Slice & `WatchStackLayout` Helpers -/

public theorem watchSliceOk_step_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) (hrem : 0 < rem)
    (hp : wstk[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
    w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    WatchSliceOk F_cur cv al ar wstk lit (p + 1) (rem - 1) := by
  cases h with
  | empty => omega
  | bin hp' _ hne hlt hent hrest =>
    rw [hp] at hp'; cases hp'
    exact ⟨hne, hlt, hent, by simpa using hrest⟩
  | large hp' _ hfl _ _ _ =>
    rw [hp] at hp'; cases hp'; exact absurd hfl hbin

public theorem watchSliceOk_step_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) (hrem : 0 < rem)
    (hp : wstk[p]? = some w0) (hnb : (w0 &&& 0x80000000#32) = 0#32) :
    2 ≤ rem ∧ ∃ cref, wstk[p + 1]? = some cref ∧ cref.toNat < 0x80000000 ∧
      cref.toNat ∈ arenaClauseRefs ar al ∧
      WatchSliceOk F_cur cv al ar wstk lit (p + 2) (rem - 2) := by
  cases h with
  | empty => omega
  | bin hp' hfl _ _ _ _ =>
    rw [hp] at hp'; cases hp'; exact absurd hnb hfl
  | large hp' hp1 _ hlt href hrest =>
    rw [hp] at hp'; cases hp'
    exact ⟨by omega, _, hp1, hlt, href, by simpa using hrest⟩

public theorem watchSliceOk_append_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchSliceOk F_cur cv al ar wstk' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => exact .bin (by simpa using hw0) hbin hne hlt hent .empty
  | @bin p rem w hp hf hn hl he _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hn hl he
      (ih (p' := p' + 1) (fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0))
  | @large p rem w cr hp hp1 hf hl href _ ih =>
    exact .large (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa using (hw 1 (by omega)).trans hp1) hf hl href
      (ih (p' := p' + 2) (fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 2) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0))

public theorem denseWatchSliceOk_append_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    DenseWatchSliceOk F_cur cv al ar wstk' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => exact .bin (by simpa using hw0) hbin hne hlt hent .empty
  | @bin p rem w hp hf hn hl he _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hn hl he
      (ih (p' := p' + 1) (fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0))
  | @occ p rem w cr hp hp1 hf hsz hl href _ ih =>
    exact .occ (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa using (hw 1 (by omega)).trans hp1) hf hsz hl href
      (ih (p' := p' + 2) (fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 2) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0))

public theorem denseWatchSliceOk_append {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem1 rem2 : Nat}
    (h1 : DenseWatchSliceOk F_cur cv al ar wstk lit p rem1)
    (h2 : DenseWatchSliceOk F_cur cv al ar wstk lit (p + rem1) rem2) :
    DenseWatchSliceOk F_cur cv al ar wstk lit p (rem1 + rem2) := by
  induction h1 with
  | empty => simpa using h2
  | @bin p rem w0 hp hf hn hl he _ ih =>
    have h2' : DenseWatchSliceOk F_cur cv al ar wstk lit (p + 1 + rem) rem2 := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2
    have hres := ih h2'
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      DenseWatchSliceOk.bin hp hf hn hl he hres
  | @occ p rem w0 cr hp hp1 hf hsz hl href _ ih =>
    have h2' : DenseWatchSliceOk F_cur cv al ar wstk lit (p + 2 + rem) rem2 := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2
    have hres := ih h2'
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      DenseWatchSliceOk.occ hp hp1 hf hsz hl href hres

public theorem watchSliceOk_ne_sentinel {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 := by
  induction h with
  | empty => intro idx hidx; omega
  | @bin p rem w0 hp _ hne _ _ _ ih =>
    intro idx hidx
    cases idx with
    | zero => simpa [hp] using hne
    | succ k =>
      have hk := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk
  | @large p rem w0 cr hp hp1 hfl hlt _ _ ih =>
    intro idx hidx
    match idx with
    | 0 =>
      simpa [hp] using fun heq => by rw [heq] at hfl; revert hfl; decide
    | 1 =>
      simpa [hp1] using fwd_bv32_ne_sent_of_lt (by omega : cr.toNat < 2 ^ 31)
    | k + 2 =>
      have hk := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk

public theorem denseWatchSliceOk_ne_sentinel {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 :=
  watchSliceOk_ne_sentinel (denseWatchSliceOk_toWatchSliceOk h)

/-- Shrinking literal `l`'s watch slice in-place from `[off .. off + sz)` to `[off .. off + nsz)`
(`nsz ≤ sz`) preserves `WatchStackLayout`. -/
public theorem watchStackLayout_shrink_slice {cv wlen l nsz : Nat}
    {wvec wstk wstk' : List (BitVec 32)}
    (hlay : WatchStackLayout cv wlen wvec wstk)
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hnsz : nsz ≤ watchSize wvec l) (hnsz32 : nsz < 2 ^ 32)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hns : ∀ idx < nsz, wstk'[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32) :
    let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)
    WatchStackLayout cv wlen wvec' wstk' := by
  intro wvec'
  have hoff_eq : ∀ j, watchOff wvec' j = watchOff wvec j := fun j => by
    unfold watchOff; dsimp only [wvec']
    rw [List.getElem?_set_ne (by omega)]
  have hsz_self : watchSize wvec' l = nsz := by
    unfold watchSize; dsimp only [wvec']
    rw [List.getElem?_set_self h2l1, Option.getD_some, bv32_ofNat_toNat hnsz32]
  have hsz_ne : ∀ j, j ≠ l → watchSize wvec' j = watchSize wvec j := fun j hj => by
    unfold watchSize; dsimp only [wvec']
    rw [List.getElem?_set_ne (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self]; have := hlay.bounds j hj; omega
    · rw [hsz_ne j hjl]; exact hlay.bounds j hj
  · intro j hj hpos
    rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self] at hpos; exact hlay.pos_off j hj (by omega)
    · rw [hsz_ne j hjl] at hpos; exact hlay.pos_off j hj hpos
  · intro j1 j2 hj1 hj2 hne hp1 hp2
    rw [hoff_eq j1, hoff_eq j2]
    by_cases h1 : j1 = l
    · subst h1; rw [hsz_self] at hp1 ⊢; rw [hsz_ne j2 (Ne.symm hne)] at hp2 ⊢
      rcases hlay.disjoint j1 j2 hj1 hj2 hne (by omega) hp2 with hd | hd
      · exact Or.inl (by omega)
      · exact Or.inr hd
    · by_cases h2 : j2 = l
      · subst h2; rw [hsz_ne j1 h1] at hp1 ⊢; rw [hsz_self] at hp2 ⊢
        rcases hlay.disjoint j1 j2 hj1 hj2 hne hp1 (by omega) with hd | hd
        · exact Or.inl hd
        · exact Or.inr (by omega)
      · rw [hsz_ne j1 h1] at hp1 ⊢; rw [hsz_ne j2 h2] at hp2 ⊢
        exact hlay.disjoint j1 j2 hj1 hj2 hne hp1 hp2
  · intro j hj idx hidx
    rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self] at hidx; exact hns idx hidx
    · rw [hsz_ne j hjl] at hidx
      by_cases hszl : watchSize wvec l = 0
      · rw [hout (watchOff wvec j + idx) (by omega)]
        exact hlay.no_sentinel j hj idx hidx
      · have hdisj := hlay.disjoint j l hj hl hjl (by omega) (by omega)
        rw [hout (watchOff wvec j + idx) (by omega)]
        exact hlay.no_sentinel j hj idx hidx

/-- Resetting `wvec[0 .. 4 * cv)` to `0#32` establishes `WatchStackLayout cv 1 wvec wstk`
and `ModeWatchesInv` for any `F_cur`, `alen`, `dense_mode`, `ar`. -/
public theorem watchStackLayout_reset_empty {cv : Nat} {wvec wstk : List (BitVec 32)}
    (hzero : ∀ l < 2 * cv, watchOff wvec l = 0 ∧ watchSize wvec l = 0) :
    WatchStackLayout cv 1 wvec wstk :=
  { bounds := fun l hl => by obtain ⟨h1, h2⟩ := hzero l hl; omega
    pos_off := fun l hl hp => by obtain ⟨_, h2⟩ := hzero l hl; omega
    disjoint := fun l1 _ hl1 _ _ hp1 _ => by obtain ⟨_, h2⟩ := hzero l1 hl1; omega
    no_sentinel := fun l hl idx hidx => by obtain ⟨_, h2⟩ := hzero l hl; omega }

public theorem modeWatchesInv_reset_empty {F_cur : List (List Nat)} {cv al : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hzero : ∀ l < 2 * cv, watchOff wvec l = 0 ∧ watchSize wvec l = 0) :
    ModeWatchesInv F_cur cv al 1 dm ar wvec wstk := by
  have hlay := watchStackLayout_reset_empty (wstk := wstk) hzero
  by_cases hdm : dm = 0#64
  · simp only [ModeWatchesInv, hdm, ↓reduceIte]
    exact ⟨hlay, fun l hl => by rw [(hzero l hl).2]; exact .empty⟩
  · simp only [ModeWatchesInv, hdm, ↓reduceIte]
    exact ⟨hlay, fun l hl => by rw [(hzero l hl).2]; exact .empty⟩

/-- Verbatim slice-preserving defragmentation preserves `ModeWatchesInv`. -/
public theorem modeWatchesInv_of_defrag {F_cur : List (List Nat)} {cv al wl wl' : Nat}
    {dm : BitVec 64} {ar wvec wstk wvec' wstk' : List (BitVec 32)}
    (hw : ModeWatchesInv F_cur cv al wl dm ar wvec wstk)
    (hlay' : WatchStackLayout cv wl' wvec' wstk')
    (hpres : ∀ l < 2 * cv,
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) :
    ModeWatchesInv F_cur cv al wl' dm ar wvec' wstk' := by
  by_cases hdm : dm = 0#64
  · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hw ⊢
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨hsz, hslice⟩ := hpres l hl
    rw [hsz]
    exact watchSliceOk_relocate hslice (hw.slices l hl)
  · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hw ⊢
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨hsz, hslice⟩ := hpres l hl
    rw [hsz]
    exact denseWatchSliceOk_relocate hslice (hw.slices l hl)

/-- Appending a valid binary watch via `kissat_push_watch` preserves `ModeWatchesInv`. -/
public theorem modeWatchesInv_of_push_bin {F_cur : List (List Nat)} {cv al wl wl' : Nat}
    {dm : BitVec 64} {ar wvec wstk wvec' wstk' : List (BitVec 32)}
    {lit w0 : BitVec 32} {ok : Bool}
    (hw : ModeWatchesInv F_cur cv al wl dm ar wvec wstk)
    (hlay' : WatchStackLayout cv wl' wvec' wstk')
    (hoth : ∀ l < 2 * cv, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (htrue : ok = true →
      lit.toNat < 2 * cv ∧
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 1 ∧
      (∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0)
    (hfalse : ok = false →
      lit.toNat < 2 * cv →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    ModeWatchesInv F_cur cv al wl' dm ar wvec' wstk' := by
  by_cases hdm : dm = 0#64
  · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hw ⊢
    refine ⟨hlay', fun l hl => ?_⟩
    by_cases hll : l = lit.toNat
    · subst hll
      cases ok with
      | false =>
        obtain ⟨hsz, hcpy⟩ := hfalse rfl hl
        rw [hsz]; exact watchSliceOk_relocate hcpy (hw.slices _ hl)
      | true =>
        obtain ⟨_, hsz, hcpy, hw0⟩ := htrue rfl
        rw [hsz]; exact watchSliceOk_append_bin hcpy (hw.slices _ hl) hw0 hbin hne hlt hent
    · obtain ⟨hsz, hcpy⟩ := hoth l hl hll
      rw [hsz]; exact watchSliceOk_relocate hcpy (hw.slices l hl)
  · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hw ⊢
    refine ⟨hlay', fun l hl => ?_⟩
    by_cases hll : l = lit.toNat
    · subst hll
      cases ok with
      | false =>
        obtain ⟨hsz, hcpy⟩ := hfalse rfl hl
        rw [hsz]; exact denseWatchSliceOk_relocate hcpy (hw.slices _ hl)
      | true =>
        obtain ⟨_, hsz, hcpy, hw0⟩ := htrue rfl
        rw [hsz]; exact denseWatchSliceOk_append_bin hcpy (hw.slices _ hl) hw0 hbin hne hlt hent
    · obtain ⟨hsz, hcpy⟩ := hoth l hl hll
      rw [hsz]; exact denseWatchSliceOk_relocate hcpy (hw.slices l hl)

/-- Appending a valid 2-word occurrence watch via `kissat_push_watch` preserves
`DenseWatchesInv`. -/
public theorem denseWatchesInv_of_push_occ {F_cur : List (List Nat)} {cv al wl wl' : Nat}
    {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit w0 cref : BitVec 32} {ok : Bool}
    (hw : DenseWatchesInv F_cur cv al wl ar wvec wstk)
    (hlay' : WatchStackLayout cv wl' wvec' wstk')
    (hoth : ∀ l < 2 * cv, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (htrue : ok = true →
      lit.toNat < 2 * cv ∧
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 2 ∧
      (∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0 ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some cref)
    (hfalse : ok = false →
      lit.toNat < 2 * cv →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)
    (hnb : (w0 &&& 0x80000000#32) = 0#32) (hsz3 : 3 ≤ w0.toNat)
    (hcr_lt : cref.toNat < 0x80000000) (href : cref.toNat ∈ arenaClauseRefs ar al) :
    DenseWatchesInv F_cur cv al wl' ar wvec' wstk' := by
  refine ⟨hlay', fun l hl => ?_⟩
  by_cases hll : l = lit.toNat
  · subst hll
    cases ok with
    | false =>
      obtain ⟨hsz, hcpy⟩ := hfalse rfl hl
      rw [hsz]; exact denseWatchSliceOk_relocate hcpy (hw.slices _ hl)
    | true =>
      obtain ⟨_, hsz, hcpy, hw0, hw1⟩ := htrue rfl
      rw [hsz]
      exact denseWatchSliceOk_append_occ hcpy (hw.slices _ hl) hw0 hw1 hnb hsz3 hcr_lt href
  · obtain ⟨hsz, hcpy⟩ := hoth l hl hll
    rw [hsz]; exact denseWatchSliceOk_relocate hcpy (hw.slices l hl)

private theorem denseWatchSliceOk_extend_bins {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' sz : Nat}
    (hpre : DenseWatchSliceOk F_cur cv al ar wstk lit p sz)
    (hcpy : ∀ k < sz, wstk'[p' + k]? = wstk[p + k]?) :
    ∀ extra,
      (∀ k, sz ≤ k → k < sz + extra →
        ∃ w0 : BitVec 32,
          wstk'[p' + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
          (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      DenseWatchSliceOk F_cur cv al ar wstk' lit p' (sz + extra)
  | 0, _ => by simpa using denseWatchSliceOk_relocate hcpy hpre
  | extra + 1, hext => by
    have ih := denseWatchSliceOk_extend_bins hpre hcpy extra
      (fun k h1 h2 => hext k h1 (by omega))
    obtain ⟨w0, hw0, hbin, hne, hlt, hent⟩ := hext (sz + extra) (by omega) (by omega)
    rw [← Nat.add_assoc]
    exact denseWatchSliceOk_append_bin (fun _ _ => rfl) ih hw0 hbin hne hlt hent

private theorem watchSliceOk_extend_bins {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' sz : Nat}
    (hpre : WatchSliceOk F_cur cv al ar wstk lit p sz)
    (hcpy : ∀ k < sz, wstk'[p' + k]? = wstk[p + k]?) :
    ∀ extra,
      (∀ k, sz ≤ k → k < sz + extra →
        ∃ w0 : BitVec 32,
          wstk'[p' + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
          (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      WatchSliceOk F_cur cv al ar wstk' lit p' (sz + extra)
  | 0, _ => by simpa using watchSliceOk_relocate hcpy hpre
  | extra + 1, hext => by
    have ih := watchSliceOk_extend_bins hpre hcpy extra
      (fun k h1 h2 => hext k h1 (by omega))
    obtain ⟨w0, hw0, hbin, hne, hlt, hent⟩ := hext (sz + extra) (by omega) (by omega)
    rw [← Nat.add_assoc]
    exact watchSliceOk_append_bin (fun _ _ => rfl) ih hw0 hbin hne hlt hent

/-- `Spec.Clause.WatchBinExtendOk` preserves `ModeWatchesInv` across `kissat_new_binary_clause`. -/
public theorem modeWatchesInv_of_bin_extend {F_cur : List (List Nat)} {h : FullHdr} {wl' : Nat}
    {vs vs' : ArrVals}
    (hw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hlay' : WatchStackLayout h.cur_vars.toNat wl' vs'.watch_vec vs'.watch_stk)
    (hext : WatchBinExtendOk F_cur h vs vs') :
    ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl' h.dense_mode
      vs.arena vs'.watch_vec vs'.watch_stk := by
  by_cases hdm : h.dense_mode = 0#64
  · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hw ⊢
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨hle, hcpy, hnew⟩ := hext l hl
    have heq : watchSize vs'.watch_vec l =
        watchSize vs.watch_vec l + (watchSize vs'.watch_vec l - watchSize vs.watch_vec l) := by
      omega
    rw [heq]
    exact watchSliceOk_extend_bins (hw.slices l hl) hcpy _ (fun k h1 h2 => hnew k h1 (by omega))
  · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hw ⊢
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨hle, hcpy, hnew⟩ := hext l hl
    have heq : watchSize vs'.watch_vec l =
        watchSize vs.watch_vec l + (watchSize vs'.watch_vec l - watchSize vs.watch_vec l) := by
      omega
    rw [heq]
    exact denseWatchSliceOk_extend_bins (hw.slices l hl) hcpy _
      (fun k h1 h2 => hnew k h1 (by omega))

/-! ## 3. Arena & `ArenaVarsNodup` Helpers -/

public theorem arenaRefs_disjoint {ar : List (BitVec 32)} {alen r1 r2 : Nat}
    (h1 : r1 ∈ arenaClauseRefs ar alen) (h2 : r2 ∈ arenaClauseRefs ar alen) (hne : r1 ≠ r2) :
    arenaNextOff ar alen r1 ≤ r2 ∨ arenaNextOff ar alen r2 ≤ r1 := by
  by_cases hlt : r1 < r2
  · exact Or.inl (arenaScanRefs_disjoint h1 h2 hlt)
  · exact Or.inr (arenaScanRefs_disjoint h2 h1 (by omega))

public theorem arenaVarsNodup_markGarb {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {cref : Nat}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hnd : ArenaVarsNodup al ar) (href : cref ∈ arenaClauseRefs ar al) :
    ArenaVarsNodup al (ar.set cref (arenaHdr ar cref ||| 0x00080000#32)) :=
  (arenaClausesInv_markGarb hal ha href).2.2.1 hnd

/-- Updating ONLY the header word `ar[cref]` without changing `PH_GARB` or `PH_SHRK`
(e.g. setting or clearing `PH_SUBSUME = 0x01000000`) preserves `ArenaClausesInv`,
`ArenaVarsNodup`, `arenaClauseRefs`, `arenaClauseGarb`, `arenaClauseSize`, and `arenaClauseLits`. -/
public theorem arenaClausesInv_update_hdr_pres {F_cur : List (List Nat)} {cv al cref : Nat}
    {ar : List (BitVec 32)} {nhdr : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (href : cref ∈ arenaClauseRefs ar al)
    (hgb : (nhdr &&& 0x00080000#32) = (arenaHdr ar cref &&& 0x00080000#32))
    (hsh : (nhdr &&& 0x00800000#32) = (arenaHdr ar cref &&& 0x00800000#32)) :
    let ar' := ar.set cref nhdr
    ArenaClausesInv F_cur cv al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al ∧
    (∀ r ∈ arenaClauseRefs ar al,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) := by
  intro ar'
  have hcr_lt : cref < ar.length := by have := (ha.refs_wf cref href).1; omega
  have hnext : ∀ r ∈ arenaClauseRefs ar al, arenaNextOff ar' al r = arenaNextOff ar al r := by
    intro r hr
    by_cases hrc : r = cref
    · subst hrc
      unfold arenaNextOff
      have hsh' : (ar'[r]?.getD 0#32 &&& 0x00800000#32) = (ar[r]?.getD 0#32 &&& 0x00800000#32) := by
        dsimp only [ar']; rw [List.getElem?_set_self hcr_lt, Option.getD_some]; exact hsh
      have hsz' : ar'[r + 2]? = ar[r + 2]? := by
        dsimp only [ar']; rw [List.getElem?_set_ne (by omega)]
      simp only [hsh', hsz']
      split
      · rfl
      · split
        · rfl
        · split
          · exact arenaSkipShrk_congr fun i hi _ => by
              dsimp only [ar']; rw [List.getElem?_set_ne (by omega)]
          · rfl
    · have hdisj := arenaRefs_disjoint hr href hrc
      have hwf_r := ha.refs_wf r hr; have hwf_c := ha.refs_wf cref href
      exact arenaNextOff_congr_block
        (by dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm hrc)])
        (by dsimp only [ar']; rw [List.getElem?_set_ne (by omega)])
        (fun k hk1 hk2 => by dsimp only [ar']; rw [List.getElem?_set_ne (by omega)])
  have hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al :=
    arenaClauseRefs_congr hnext
  have hper : ∀ r ∈ arenaClauseRefs ar al,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
    intro r hr
    have hwf_r := ha.refs_wf r hr
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; dsimp only [ar']
      by_cases hrc : r = cref
      · subst hrc; rw [List.getElem?_set_ne (by omega)]
      · have hdisj := arenaRefs_disjoint hr href hrc
        have hwf_c := ha.refs_wf cref href
        rw [List.getElem?_set_ne (by omega)]
    have hlits : arenaClauseLits ar' r = arenaClauseLits ar r := by
      refine arenaClauseLits_eq_of_hold (by omega)
        (by dsimp only [ar']; rw [List.length_set, hsz]; omega) hsz fun k hk => ?_
      dsimp only [ar']
      by_cases hrc : r = cref
      · subst hrc; rw [List.getElem?_set_ne (by omega)]
      · have hdisj := arenaRefs_disjoint hr href hrc
        have hwf_c := ha.refs_wf cref href
        rw [List.getElem?_set_ne (by omega)]
    have hgarb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; dsimp only [ar']
      by_cases hrc : r = cref
      · subst hrc; rw [List.getElem?_set_self hcr_lt, Option.getD_some, hgb]; rfl
      · rw [List.getElem?_set_ne (Ne.symm hrc)]
    exact ⟨hgarb, hsz, hlits⟩
  refine ⟨?_, hrefs, hper⟩
  refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
  · intro r hr; rw [hrefs] at hr
    rw [hnext r hr, (hper r hr).2.1]; exact ha.refs_wf r hr
  · intro r hr hshr; rw [hrefs] at hr
    have hshr0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
      by_cases hrc : r = cref
      · subst hrc; unfold arenaHdr at hshr ⊢; dsimp only [ar'] at hshr
        rw [List.getElem?_set_self hcr_lt, Option.getD_some] at hshr; rwa [hsh] at hshr
      · unfold arenaHdr at hshr ⊢; dsimp only [ar'] at hshr
        rwa [List.getElem?_set_ne (Ne.symm hrc)] at hshr
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hshr0
    have hwf_r := ha.refs_wf r hr
    obtain ⟨t0, ht01, ht02, hnxt0, hsent0⟩ :=
      arenaNextOff_hits_sentinel hwf_r.1 hshr0 ht1 ht2 hsent
    have ht0_ne : t0 ≠ cref := by
      by_cases hrc : r = cref
      · subst hrc; omega
      · have hdisj := arenaRefs_disjoint hr href hrc
        have hwf_c := ha.refs_wf cref href
        omega
    exact ⟨t0, by rw [(hper r hr).2.1]; exact ht01, by omega, by
      dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm ht0_ne)]; exact hsent0⟩
  · intro r hr hng; rw [hrefs] at hr
    rw [(hper r hr).1] at hng; rw [(hper r hr).2.2]; exact ha.lits_lt r hr hng
  · intro r hr hng; rw [hrefs] at hr
    rw [(hper r hr).1] at hng; rw [(hper r hr).2.2]; exact ha.entails r hr hng

public theorem arenaVarsNodup_update_hdr_pres {F_cur : List (List Nat)} {cv al cref : Nat}
    {ar : List (BitVec 32)} {nhdr : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hnd : ArenaVarsNodup al ar) (href : cref ∈ arenaClauseRefs ar al)
    (hgb : (nhdr &&& 0x00080000#32) = (arenaHdr ar cref &&& 0x00080000#32))
    (hsh : (nhdr &&& 0x00800000#32) = (arenaHdr ar cref &&& 0x00800000#32)) :
    ArenaVarsNodup al (ar.set cref nhdr) := by
  have hu := arenaClausesInv_update_hdr_pres hal ha href hgb hsh
  intro r hr hng
  rw [hu.2.1] at hr
  obtain ⟨hgb', _, hlits'⟩ := hu.2.2 r hr
  rw [hgb'] at hng; rw [hlits']; exact hnd r hr hng

/-- Marking `cref` as `PH_GARB | PH_SUBSUME` and writing `b0, b1` into `ar[cref+3], ar[cref+4]`
(`nsz == 2` branch of `kissat_forward_check_clause`) preserves `ArenaClausesInv`,
`ArenaVarsNodup`, and `arenaClauseRefs`. -/
public theorem arenaClausesInv_markGarb_sub_b01 {F_cur : List (List Nat)} {cv al cref : Nat}
    {ar : List (BitVec 32)} {b0 b1 : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hnd : ArenaVarsNodup al ar) (href : cref ∈ arenaClauseRefs ar al) :
    let ar' := ((ar.set cref ((arenaHdr ar cref ||| 0x00080000#32) ||| 0x01000000#32)).set
      (cref + 3) b0).set (cref + 4) b1
    ArenaClausesInv F_cur cv al ar' ∧
    ArenaVarsNodup al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al := by
  intro ar'
  have hwf := ha.refs_wf cref href
  have hbits := fwd_garb_sub_bits (arenaHdr ar cref)
  have hlen' : ar'.length = ar.length := by simp [ar']
  have hcr_lt : cref < ar.length := by omega
  have hnext : ∀ r ∈ arenaClauseRefs ar al, arenaNextOff ar' al r = arenaNextOff ar al r := by
    intro r hr
    by_cases hrc : r = cref
    · subst hrc
      unfold arenaNextOff
      have hhdr' : ar'[r]? = some ((arenaHdr ar r ||| 0x00080000#32) ||| 0x01000000#32) := by
        dsimp only [ar']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self hcr_lt]
      have hsh' : (ar'[r]?.getD 0#32 &&& 0x00800000#32) = (ar[r]?.getD 0#32 &&& 0x00800000#32) := by
        rw [hhdr', Option.getD_some]; exact hbits.2
      have hsz' : ar'[r + 2]? = ar[r + 2]? := by
        dsimp only [ar']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
      simp only [hsh', hsz']
      split
      · rfl
      · split
        · rfl
        · split
          · exact arenaSkipShrk_congr fun i hi _ => by
              dsimp only [ar']
              have hsz3 : 3 ≤ (ar[r + 2]?.getD 0#32).toNat := hwf.2.1
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                List.getElem?_set_ne (by omega)]
          · rfl
    · have hdisj := arenaRefs_disjoint hr href hrc
      have hwf_r := ha.refs_wf r hr
      exact arenaNextOff_congr_block
        (by dsimp only [ar']
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (Ne.symm hrc)])
        (by dsimp only [ar']
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega)])
        (fun k hk1 hk2 => by
          dsimp only [ar']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)])
  have hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al :=
    arenaClauseRefs_congr hnext
  have hgb_self : arenaClauseGarb ar' cref = true := by
    unfold arenaClauseGarb arenaHdr; dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self hcr_lt, Option.getD_some]
    exact bne_iff_ne.mpr hbits.1
  have hoth : ∀ r ∈ arenaClauseRefs ar al, r ≠ cref →
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
    intro r hr hrc
    have hdisj := arenaRefs_disjoint hr href hrc
    have hwf_r := ha.refs_wf r hr
    have hblock : ∀ i, r ≤ i → i < r + 3 + arenaClauseSize ar r → ar'[i]? = ar[i]? := by
      intro i hi1 hi2; dsimp only [ar']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hblock (r + 2) (by omega) (by omega)]
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; rw [hblock r (by omega) (by omega)]
    have hlits : arenaClauseLits ar' r = arenaClauseLits ar r :=
      arenaClauseLits_eq_of_hold (by omega) (by rw [hlen', hsz]; omega) hsz
        fun k hk => hblock (r + 3 + k) (by omega) (by omega)
    exact ⟨hsz, hgb, hlits⟩
  have hsz_self : arenaClauseSize ar' cref = arenaClauseSize ar cref := by
    unfold arenaClauseSize; dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  refine ⟨⟨ha.len_ok, ?_, ?_, ?_, ?_⟩, ?_, hrefs⟩
  · intro r hr; rw [hrefs] at hr
    rw [hnext r hr]
    by_cases hrc : r = cref
    · subst hrc; rw [hsz_self]; exact ha.refs_wf r hr
    · rw [(hoth r hr hrc).1]; exact ha.refs_wf r hr
  · intro r hr hshr; rw [hrefs] at hr
    have hwf_r := ha.refs_wf r hr
    have hshr0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
      by_cases hrc : r = cref
      · subst hrc; unfold arenaHdr at hshr ⊢; dsimp only [ar'] at hshr
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self hcr_lt, Option.getD_some] at hshr
        rwa [hbits.2] at hshr
      · have hdisj := arenaRefs_disjoint hr href hrc
        unfold arenaHdr at hshr ⊢; dsimp only [ar'] at hshr
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (Ne.symm hrc)] at hshr; exact hshr
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hshr0
    obtain ⟨t0, ht01, ht02, hnxt0, hsent0⟩ :=
      arenaNextOff_hits_sentinel hwf_r.1 hshr0 ht1 ht2 hsent
    have ht_eq : ar'[t0]? = ar[t0]? := by
      by_cases hrc : r = cref
      · subst hrc; dsimp only [ar']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
      · have hdisj := arenaRefs_disjoint hr href hrc
        dsimp only [ar']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
    refine ⟨t0, ?_, by omega, by rw [ht_eq]; exact hsent0⟩
    by_cases hrc : r = cref
    · subst hrc; rw [hsz_self]; exact ht01
    · rw [(hoth r hr hrc).1]; exact ht01
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; rw [hgb_self] at hng; cases hng
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact ha.lits_lt r hr hng
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; rw [hgb_self] at hng; cases hng
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact ha.entails r hr hng
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; rw [hgb_self] at hng; cases hng
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact hnd r hr hng

private theorem arenaSkipShrk_advance_non_sent {ar : List (BitVec 32)} {alen p t : Nat}
    (hpt : p ≤ t) (ht : t < alen)
    (hno : ∀ i, p ≤ i → i < t → ar[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    ∀ fuel, t - p ≤ fuel →
      arenaSkipShrk ar alen p fuel = arenaSkipShrk ar alen t (fuel - (t - p)) := by
  intro fuel hfuel
  induction hdiff : t - p generalizing p fuel with
  | zero =>
    have hpe : p = t := by omega
    subst hpe; simp
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hp_lt : p < alen := by omega
      have hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := hno p (by omega) (by omega)
      have hstep : arenaSkipShrk ar alen p (f + 1) = arenaSkipShrk ar alen (p + 1) f := by
        rw [arenaSkipShrk, ite_eq_left hp_lt, ite_eq_left hne]
      rw [hstep]
      have hres := ih (p := p + 1) (fuel := f) (by omega)
        (fun i h1 h2 => hno i (by omega) h2) (by omega) (by omega)
      have hsub : f - d = f + 1 - (d + 1) := by omega
      rw [← hsub]; exact hres

/-- Shrinking clause `cref` in-place from `sz` to `nsz` (`3 ≤ nsz < sz`), preserving
`arenaNextOff` via the `PH_SHRK` sentinel protocol, preserves `ArenaClausesInv`,
`ArenaVarsNodup`, and `arenaClauseRefs`. -/
public theorem arenaClausesInv_shrink {F_cur : List (List Nat)} {cv al cref nsz : Nat}
    {ar ar' : List (BitVec 32)}
    (hal : al ≤ ar.length) (hlen' : ar'.length = ar.length)
    (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (href : cref ∈ arenaClauseRefs ar al)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < arenaClauseSize ar cref)
    (hhdr' : ar'[cref]? = some (if (arenaHdr ar cref &&& 0x00800000#32) = 0#32
      then arenaHdr ar cref ||| 0x00800000#32 else arenaHdr ar cref))
    (hsz' : ar'[cref + 2]? = some (BitVec.ofNat 32 nsz))
    (hpad_new : (arenaHdr ar cref &&& 0x00800000#32) = 0#32 →
      ar'[cref + 3 + arenaClauseSize ar cref - 1]? = some 0xFFFFFFFF#32 ∧
      ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + arenaClauseSize ar cref - 1 →
        ar'[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hpad_old : (arenaHdr ar cref &&& 0x00800000#32) ≠ 0#32 →
      ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + arenaClauseSize ar cref →
        ar'[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hout : ∀ i, i < cref ∨ cref + 3 + arenaClauseSize ar cref ≤ i → ar'[i]? = ar[i]?)
    (hnew_lits_lt : ∀ l ∈ arenaClauseLits ar' cref, l < 2 * cv)
    (hnew_nd : ((arenaClauseLits ar' cref).map (· / 2)).Nodup)
    (hnew_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar' cref))) :
    ArenaClausesInv F_cur cv al ar' ∧
    ArenaVarsNodup al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al := by
  have hwf := ha.refs_wf cref href
  have hnsz32 : nsz < 2 ^ 32 := by
    have := (ar[cref + 2]?.getD 0#32).isLt; unfold arenaClauseSize at hnsz_lt; omega
  have hsz_eq' : arenaClauseSize ar' cref = nsz := by
    unfold arenaClauseSize; rw [hsz', Option.getD_some, bv32_ofNat_toNat hnsz32]
  have hshrk_self : (arenaHdr ar' cref &&& 0x00800000#32) ≠ 0#32 := by
    unfold arenaHdr; rw [hhdr', Option.getD_some]
    split
    · exact (fwd_bv32_or_shrk_bits _).1
    · assumption
  have hgb_self : arenaClauseGarb ar' cref = arenaClauseGarb ar cref := by
    unfold arenaClauseGarb arenaHdr; rw [hhdr', Option.getD_some]
    split
    · rw [(fwd_bv32_or_shrk_bits _).2]; rfl
    · rfl
  have hnext_self : arenaNextOff ar' al cref = arenaNextOff ar al cref := by
    unfold arenaNextOff
    have hcr3 : ¬ al < cref + 3 := by omega
    have hlt_al : ¬ al < cref + 3 + nsz := by omega
    have hlt_al0 : ¬ al < cref + 3 + arenaClauseSize ar cref := by omega
    have hsz0 : (ar[cref + 2]?.getD 0#32).toNat = arenaClauseSize ar cref := rfl
    have hsz1 : (ar'[cref + 2]?.getD 0#32).toNat = nsz := by
      rw [hsz', Option.getD_some, bv32_ofNat_toNat hnsz32]
    simp only [hcr3, ↓reduceIte, hsz0, hsz1, hlt_al, hlt_al0]
    have hsh' : (ar'[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 := hshrk_self
    simp only [hsh', ↓reduceIte, ne_eq, not_false_eq_true]
    by_cases hsh0 : (arenaHdr ar cref &&& 0x00800000#32) = 0#32
    · have hsh0' : ¬ (ar[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 := fun h => h hsh0
      simp only [hsh0', ↓reduceIte]
      obtain ⟨hsent, hno⟩ := hpad_new hsh0
      let t := cref + 3 + arenaClauseSize ar cref - 1
      have hadv := arenaSkipShrk_advance_non_sent (ar := ar') (alen := al)
        (p := cref + 3 + nsz) (t := t) (by omega) (by omega) hno (al - (cref + 3 + nsz)) (by omega)
      rw [hadv]
      obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero
        (by omega : al - (cref + 3 + nsz) - (t - (cref + 3 + nsz)) ≠ 0)
      rw [hf]; unfold arenaSkipShrk
      have ht_lt : t < al := by omega
      have hsent_eq : ¬ ar'[t]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
        rw [hsent, Option.getD_some]; exact fun h => h rfl
      rw [ite_eq_left ht_lt, ite_eq_right hsent_eq]
      omega
    · have hsh0' : (ar[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 := hsh0
      simp only [hsh0', ↓reduceIte, not_false_eq_true]
      have hno := hpad_old hsh0
      let t := cref + 3 + arenaClauseSize ar cref
      have ht_lt : t < al := by
        obtain ⟨ts, hts1, hts2, _⟩ := ha.shrk_term cref href hsh0; omega
      have hadv := arenaSkipShrk_advance_non_sent (ar := ar') (alen := al)
        (p := cref + 3 + nsz) (t := t) (by omega) ht_lt hno (al - (cref + 3 + nsz)) (by omega)
      rw [hadv]
      have hf_eq : al - (cref + 3 + nsz) - (t - (cref + 3 + nsz)) = al - t := by omega
      rw [hf_eq]
      exact arenaSkipShrk_congr fun i hi _ => hout i (Or.inr hi)
  have hnext : ∀ r ∈ arenaClauseRefs ar al, arenaNextOff ar' al r = arenaNextOff ar al r := by
    intro r hr
    by_cases hrc : r = cref
    · subst hrc; exact hnext_self
    · have hdisj := arenaRefs_disjoint hr href hrc
      have hwf_r := ha.refs_wf r hr
      exact arenaNextOff_congr_block
        (hout r (by omega)) (hout (r + 2) (by omega))
        (fun k hk1 hk2 => hout k (by omega))
  have hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al :=
    arenaClauseRefs_congr hnext
  have hoth : ∀ r ∈ arenaClauseRefs ar al, r ≠ cref →
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
    intro r hr hrc
    have hdisj := arenaRefs_disjoint hr href hrc
    have hwf_r := ha.refs_wf r hr
    have hblock : ∀ i, r ≤ i → i < r + 3 + arenaClauseSize ar r → ar'[i]? = ar[i]? :=
      fun i hi1 hi2 => hout i (by omega)
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hblock (r + 2) (by omega) (by omega)]
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; rw [hblock r (by omega) (by omega)]
    have hlits : arenaClauseLits ar' r = arenaClauseLits ar r :=
      arenaClauseLits_eq_of_hold (by omega) (by rw [hlen', hsz]; omega) hsz
        fun k hk => hblock (r + 3 + k) (by omega) (by omega)
    exact ⟨hsz, hgb, hlits⟩
  refine ⟨⟨ha.len_ok, ?_, ?_, ?_, ?_⟩, ?_, hrefs⟩
  · intro r hr; rw [hrefs] at hr; rw [hnext r hr]
    by_cases hrc : r = cref
    · subst hrc; rw [hsz_eq']; exact ⟨hwf.1, hnsz3, by omega, hwf.2.2.2.1, hwf.2.2.2.2⟩
    · rw [(hoth r hr hrc).1]; exact ha.refs_wf r hr
  · intro r hr hshr; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; rw [hsz_eq']
      by_cases hsh0 : (arenaHdr ar r &&& 0x00800000#32) = 0#32
      · obtain ⟨hsent, _⟩ := hpad_new hsh0
        exact ⟨r + 3 + arenaClauseSize ar r - 1, by omega, by omega, hsent⟩
      · obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
        exact ⟨t, by omega, ht2, by rw [hout t (Or.inr ht1)]; exact hsent⟩
    · have hdisj := arenaRefs_disjoint hr href hrc
      have hwf_r := ha.refs_wf r hr
      have hshr0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
        unfold arenaHdr at hshr ⊢; rwa [hout r (by omega)] at hshr
      obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hshr0
      obtain ⟨t0, ht01, ht02, hnxt0, hsent0⟩ :=
        arenaNextOff_hits_sentinel hwf_r.1 hshr0 ht1 ht2 hsent
      exact ⟨t0, by rw [(hoth r hr hrc).1]; exact ht01, by omega,
        by rw [hout t0 (by omega)]; exact hsent0⟩
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; exact hnew_lits_lt
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact ha.lits_lt r hr hng
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; exact hnew_ent
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact ha.entails r hr hng
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; exact hnew_nd
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact hnd r hr hng

/-! ## 4. Literal-Mark & CNF Strengthening Helpers -/

public theorem litMark_set_iff {mv : Nat} {lits : List Nat} {lm : List (BitVec 8)}
    {li : BitVec 32} {i : Nat}
    (hlm : lm.length = 2 * mv) (hli_lt : li.toNat < 2 * mv) (hi_lt : i < lits.length)
    (hget : lits[i]'hi_lt = li.toNat)
    (htk : ∀ x < 2 * mv, lm[x]?.getD 0#8 ≠ 0#8 ↔ x ∈ lits.take i) :
    ∀ x < 2 * mv, (lm.set li.toNat 1#8)[x]?.getD 0#8 ≠ 0#8 ↔ x ∈ lits.take (i + 1) := by
  intro x hx
  rw [List.take_succ_eq_append_getElem hi_lt, hget, List.mem_append, List.mem_singleton]
  by_cases hxe : x = li.toNat
  · subst hxe; rw [List.getElem?_set_self (by omega), Option.getD_some]; simp
  · rw [List.getElem?_set_ne (Ne.symm hxe), htk x hx]; simp [hxe]

public theorem litMark_clear_step {mv : Nat} {lits : List Nat} {lm : List (BitVec 8)}
    {li : BitVec 32} {i : Nat}
    (hlm : lm.length = 2 * mv) (hi_lt : i < lits.length) (hget : lits[i]'hi_lt = li.toNat)
    (hrem : ∀ x < 2 * mv, lm[x]?.getD 0#8 ≠ 0#8 → x ∈ lits.drop i) :
    ∀ x < 2 * mv, (lm.set li.toNat 0#8)[x]?.getD 0#8 ≠ 0#8 → x ∈ lits.drop (i + 1) := by
  intro x hx hnz
  by_cases hxe : x = li.toNat
  · subst hxe; rw [List.getElem?_set_self (by omega), Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hxe)] at hnz
    have hmem := hrem x hx hnz
    rw [List.drop_eq_getElem_cons hi_lt, hget, List.mem_cons] at hmem
    exact hmem.resolve_left hxe

/-- Resolving `(l ∨ ot)` with `(l ∨ ¬ot)` yields the unit clause `(l)`
(`remove_duplicated_binaries`). -/
public theorem fwd_resolve_bin_same_lit {F : CNF Nat} {l ot : Nat}
    (h1 : F.EntailsClause (cnfClause [l, ot]))
    (h2 : F.EntailsClause (cnfClause [l, ot ^^^ 1])) :
    F.EntailsClause (cnfClause [l]) := by
  rw [CNF.entails_clause_def]; intro α hα
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp h1 α hα)
  have s2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp h2 α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at s1 s2 ⊢
  have hnl : evalLitVal α (ot ^^^ 1) = !(evalLitVal α ot) := by
    simpa [litNeg] using evalLitVal_litNeg α ot
  rw [hnl] at s2
  cases hl : evalLitVal α l <;> cases ho : evalLitVal α ot <;> simp_all

/-- Binary self-subsuming resolution (`kissat_forward_scan_literal`):
`scan_lit ∈ cl`, `ot ^^^ 1 ∈ cl`, `ot ^^^ 1 ≠ scan_lit`, and `F ⊨ [scan_lit, ot]` implies
`F ⊨ (cl.filter (· != ot ^^^ 1))`. -/
public theorem fwd_scan_bin_strengthen {F : CNF Nat} {cl : List Nat} {scan_lit ot : Nat}
    (hcl : F.EntailsClause (cnfClause cl))
    (hbin : F.EntailsClause (cnfClause [scan_lit, ot]))
    (hscan : scan_lit ∈ cl) (hne : ot ^^^ 1 ≠ scan_lit) :
    F.EntailsClause (cnfClause (cl.filter (· != ot ^^^ 1))) := by
  rw [CNF.entails_clause_def]; intro α hα
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hcl α hα)
  have s2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hbin α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_eq_true] at s1 ⊢
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at s2
  obtain ⟨l1, hl1, hs1⟩ := s1
  by_cases heq : l1 = ot ^^^ 1
  · subst heq
    have hnl : evalLitVal α (ot ^^^ 1) = !(evalLitVal α ot) := by
      simpa [litNeg] using evalLitVal_litNeg α ot
    rw [hnl] at hs1
    have ho : evalLitVal α ot = false := by cases h : evalLitVal α ot <;> simp_all
    rw [ho, Bool.or_false] at s2
    exact ⟨scan_lit, List.mem_filter.mpr ⟨hscan, bne_iff_ne.mpr (Ne.symm hne)⟩, s2⟩
  · exact ⟨l1, List.mem_filter.mpr ⟨hl1, bne_iff_ne.mpr heq⟩, hs1⟩

/-- Large-clause self-subsuming resolution (`kissat_forward_scan_literal`):
given `F ⊨ cl` and `F ⊨ D` where every `dl ∈ D` is either in `cl \ {cand}`, falsified at level 0
(`F ⊨ [dl ^^^ 1]`), or equals `cand ^^^ 1`, we have `F ⊨ (cl.filter (· != cand))`. -/
public theorem fwd_scan_large_strengthen {F : CNF Nat} {cl D : List Nat} {cand : Nat}
    (hcl : F.EntailsClause (cnfClause cl))
    (hD : F.EntailsClause (cnfClause D))
    (hcov : ∀ dl ∈ D, (dl ∈ cl ∧ dl ≠ cand) ∨ F.EntailsClause (cnfClause [dl ^^^ 1]) ∨
      dl = cand ^^^ 1) :
    F.EntailsClause (cnfClause (cl.filter (· != cand))) := by
  rw [CNF.entails_clause_def]; intro α hα
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hcl α hα)
  have sD := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hD α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_eq_true] at s1 sD ⊢
  obtain ⟨l1, hl1, hs1⟩ := s1
  by_cases hlc : l1 = cand
  · subst hlc
    obtain ⟨dl, hdl, hsd⟩ := sD
    rcases hcov dl hdl with ⟨hmem, hne⟩ | hneg | rfl
    · exact ⟨dl, List.mem_filter.mpr ⟨hmem, bne_iff_ne.mpr hne⟩, hsd⟩
    · exfalso
      have sn := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hneg α hα)
      simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at sn
      have hnl : evalLitVal α (dl ^^^ 1) = !(evalLitVal α dl) := by
        simpa [litNeg] using evalLitVal_litNeg α dl
      rw [hnl, hsd] at sn; simp at sn
    · exfalso
      have hnl : evalLitVal α (l1 ^^^ 1) = !(evalLitVal α l1) := by
        simpa [litNeg] using evalLitVal_litNeg α l1
      rw [hnl, hs1] at hsd; simp at hsd
  · exact ⟨l1, List.mem_filter.mpr ⟨hl1, bne_iff_ne.mpr hlc⟩, hs1⟩

/-- If `(xs.map (· / 2)).Nodup`, then `xs` contains no complementary pair `l` and `l ^^^ 1`. -/
public theorem nodup_div2_no_taut :
    ∀ {xs : List Nat}, (xs.map (· / 2)).Nodup → ∀ {l}, l ∈ xs → (l ^^^ 1) ∉ xs
  | [], _, _, h => nomatch h
  | x :: xs, hnd, l, hl => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hl with rfl | hmem
    · intro hneg
      rcases List.mem_cons.mp hneg with heq | hmem'
      · exact litNeg_ne_self l heq
      · exact hnd.1 (List.mem_map.mpr ⟨l ^^^ 1, hmem', litVar_litNeg l⟩)
    · intro hneg
      rcases List.mem_cons.mp hneg with heq | hmem'
      · exact hnd.1 (List.mem_map.mpr ⟨l, hmem, by rw [← heq]; exact (litVar_litNeg l).symm⟩)
      · exact nodup_div2_no_taut hnd.2 hmem hmem'

/-- Dropping a level-0 falsified literal `drop` from an entailed clause `cl` preserves
entailment. -/
public theorem fwd_filter_drop_entails {F : CNF Nat} {cl : List Nat} {drop : Nat}
    (hcl : F.EntailsClause (cnfClause cl))
    (hfalse : F.EntailsClause (cnfClause [drop ^^^ 1])) :
    F.EntailsClause (cnfClause (cl.filter (· != drop))) := by
  rw [CNF.entails_clause_def]; intro α hα
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hcl α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_eq_true] at s1 ⊢
  obtain ⟨l, hl, hsl⟩ := s1
  by_cases hld : l = drop
  · subst hld
    exfalso
    have sn := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hfalse α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at sn
    have hnl : evalLitVal α (l ^^^ 1) = !(evalLitVal α l) := by
      simpa [litNeg] using evalLitVal_litNeg α l
    rw [hnl, hsl] at sn; simp at sn
  · exact ⟨l, List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hld⟩, hsl⟩

/-- Filtering a list preserves `Nodup` of `map (· / 2)`. -/
public theorem fwd_filter_nodup {xs : List Nat} {p : Nat → Bool}
    (hnd : (xs.map (· / 2)).Nodup) : ((xs.filter p).map (· / 2)).Nodup :=
  hnd.sublist ((List.filter_sublist).map (· / 2))

public theorem fwd_entails_empty_unsat {F : CNF Nat}
    (h : F.EntailsClause (cnfClause [])) : F.Unsat :=
  unsat_of_entails_nil h

/-! ## 5. `CoreWitnessInv` ↔ `ClauseTrailOk` & `ArrSet` Helpers -/

public theorem arrSet_carve_sub_congr {h h' : FullHdr} {sub as : List ArrayFieldTag}
    {vs vs' : ArrVals} (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hcfg : h.CfgEq h') (hout : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrSet h as vs = (ArrSet h sub vs ⋆ ArrSet h' (as.filter (· ∉ sub)) vs') ∧
    ArrSet h' as vs' = (ArrSet h' sub vs' ⋆ ArrSet h' (as.filter (· ∉ sub)) vs') := by
  have hc1 := ArrSet.carve (h := h) (vs := vs) sub hsub hnd_as hnd_sub
  have hc2 := ArrSet.carve (h := h') (vs := vs') sub hsub hnd_as hnd_sub
  have htail : ArrSet h (as.filter (· ∉ sub)) vs = ArrSet h' (as.filter (· ∉ sub)) vs' := by
    rw [ArrSet.congr_hdr hcfg]
    refine ArrSet.congr_vals fun a ha => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact (hout a ha.2).symm
  exact ⟨hc1.trans (congrArg (ArrSet h sub vs ⋆ ·) htail), hc2⟩

public theorem coreWitnessInv_to_clauseTrailOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) :
    ClauseTrailOk F0 F_cur h vs :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    cur_level_le := hw.cur_level_le
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_true_iff := hw.vals_true_iff
    vals_false_iff := hw.vals_false_iff
    lvl_le := hw.lvl_le
    dec_earliest := hw.dec_earliest
    levels_inhabited := hw.levels_inhabited
    level0_sound := hw.level0_sound
    trail_pos_inv := hw.trail_pos_inv
    level0_rsn_none := hw.level0_rsn_none
    frame_trail_lt := hw.frame_trail_lt
    frame_trail_mono := hw.frame_trail_mono
    frame_trail_before_lt := hw.frame_trail_before_lt }

/-- Rebuild `CoreWitnessInv` from `ClauseTrailOk` at `cur_level = 0#64` (all trail entries are at
level 0, so `reason_inv` and `reason_lit_mem` are vacuous via `level0_rsn_none`!). -/
public theorem coreWitnessInv_of_clauseTrailOk_lvl0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (ht : ClauseTrailOk F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hwat : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk) :
    CoreWitnessInv F0 F_cur h vs := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hr_none : ∀ idx < h.trail_end.toNat,
      vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    intro idx hidx
    have hlv := ht.lvl_le idx hidx
    exact ht.level0_rsn_none idx hidx (by omega)
  exact
    { ext_sound := ht.ext_sound
      inconsistent_sound := ht.inconsistent_sound
      arena := har
      watches := hwat
      cur_level_le := ht.cur_level_le
      trail_lits_lt := ht.trail_lits_lt
      trail_vars_nodup := ht.trail_vars_nodup
      vals_domain := ht.vals_domain
      vals_true_iff := ht.vals_true_iff
      vals_false_iff := ht.vals_false_iff
      lvl_le := ht.lvl_le
      dec_earliest := ht.dec_earliest
      levels_inhabited := ht.levels_inhabited
      level0_sound := ht.level0_sound
      trail_pos_inv := ht.trail_pos_inv
      level0_rsn_none := ht.level0_rsn_none
      frame_trail_lt := ht.frame_trail_lt
      frame_trail_mono := ht.frame_trail_mono
      frame_trail_before_lt := ht.frame_trail_before_lt
      reason_inv := fun idx hidx hne => absurd (hr_none idx hidx) hne
      reason_lit_mem := fun idx hidx hne _ => absurd (hr_none idx hidx) hne }

/-- Updating only `flags`, `lit_mark`, `tmp_lits`, `red_refs`, `scratch_buf`, `wsort` and
non-core header scalars (`wusable`, `num_binary`, `arena_garbage`, `ant_sz`, `fwd_sub_cnt`,
`fwd_str_cnt`, `oom`) preserves `CoreWitnessInv`. -/
public theorem coreWitnessInv_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hcl : h'.cur_level = h.cur_level) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) (har : vs'.arena = vs.arena)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk) :
    CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := hcv ▸ hw.ext_sound
    inconsistent_sound := hinc
    arena := hcv ▸ hal ▸ har ▸ hw.arena
    watches := hcv ▸ hal ▸ hwl ▸ hdm ▸ har ▸ hwv ▸ hws ▸ hw.watches
    cur_level_le := hcl ▸ hte ▸ hw.cur_level_le
    trail_lits_lt := hcv ▸ hte ▸ htr ▸ hw.trail_lits_lt
    trail_vars_nodup := hte ▸ htr ▸ hw.trail_vars_nodup
    vals_domain := hcv ▸ hva ▸ hw.vals_domain
    vals_true_iff := hcv ▸ hte ▸ hva ▸ htr ▸ hw.vals_true_iff
    vals_false_iff := hcv ▸ hte ▸ hva ▸ htr ▸ hw.vals_false_iff
    lvl_le := hcl ▸ hte ▸ hlv ▸ htr ▸ hw.lvl_le
    dec_earliest := hte ▸ hlv ▸ hrs ▸ htr ▸ hw.dec_earliest
    levels_inhabited := hcl ▸ hte ▸ hlv ▸ htr ▸ hw.levels_inhabited
    level0_sound := hte ▸ hlv ▸ htr ▸ hw.level0_sound
    trail_pos_inv := hte ▸ htr ▸ htp ▸ hw.trail_pos_inv
    level0_rsn_none := hte ▸ hlv ▸ hrs ▸ htr ▸ hw.level0_rsn_none
    frame_trail_lt := hcl ▸ hte ▸ hft ▸ hw.frame_trail_lt
    frame_trail_mono := hcl ▸ hft ▸ hw.frame_trail_mono
    frame_trail_before_lt := hcl ▸ hft ▸ hlv ▸ htr ▸ hw.frame_trail_before_lt
    reason_inv := hcv ▸ hal ▸ hte ▸ htr ▸ hrs ▸ hlv ▸ har ▸ hw.reason_inv
    reason_lit_mem := hte ▸ htr ▸ hrs ▸ har ▸ hw.reason_lit_mem }

/-- Updating `arena`, `watch_vec`, `watch_stk`, `wlen`, `wusable`, `arena_garbage`, `ant_sz`,
`oom`, `flags` at `cur_level = 0#64` preserves `CoreWitnessInv` when `ArenaClausesInv` and
`ModeWatchesInv` hold for the new `(arena, watch_vec, watch_stk, wlen)`. -/
public theorem coreWitnessInv_update_arena_watches_lvl0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    (hcv : h'.cur_vars = h.cur_vars)
    (hcl : h'.cur_level = 0#64) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail)
    (har' : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena)
    (hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk) :
    CoreWitnessInv F0 F_cur h' vs' := by
  have ht : ClauseTrailOk F0 F_cur h' vs' :=
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hinc
      cur_level_le := by rw [hcl, hte]; exact hl0 ▸ hw.cur_level_le
      trail_lits_lt := hcv ▸ hte ▸ htr ▸ hw.trail_lits_lt
      trail_vars_nodup := hte ▸ htr ▸ hw.trail_vars_nodup
      vals_domain := hcv ▸ hva ▸ hw.vals_domain
      vals_true_iff := hcv ▸ hte ▸ hva ▸ htr ▸ hw.vals_true_iff
      vals_false_iff := hcv ▸ hte ▸ hva ▸ htr ▸ hw.vals_false_iff
      lvl_le := by rw [hcl, hte, hlv, htr]; exact hl0 ▸ hw.lvl_le
      dec_earliest := hte ▸ hlv ▸ hrs ▸ htr ▸ hw.dec_earliest
      levels_inhabited := by rw [hcl, hte, hlv, htr]; exact hl0 ▸ hw.levels_inhabited
      level0_sound := hte ▸ hlv ▸ htr ▸ hw.level0_sound
      trail_pos_inv := hte ▸ htr ▸ htp ▸ hw.trail_pos_inv
      level0_rsn_none := hte ▸ hlv ▸ hrs ▸ htr ▸ hw.level0_rsn_none
      frame_trail_lt := by rw [hcl, hte, hft]; exact hl0 ▸ hw.frame_trail_lt
      frame_trail_mono := by rw [hcl, hft]; exact hl0 ▸ hw.frame_trail_mono
      frame_trail_before_lt := by rw [hcl, hft, hlv, htr]; exact hl0 ▸ hw.frame_trail_before_lt }
  exact coreWitnessInv_of_clauseTrailOk_lvl0 ht hcl har' hwat'

public theorem forwardCapBounds_of_cfg {h h' : FullHdr} (hc : h.CfgEq h')
    (hb : ForwardCapBounds h) : ForwardCapBounds h' := by
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hc
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  exact ⟨by simpa only [hrc] using hb.red_cap_lt, by simpa only [hsc] using hb.scratch_cap_lt⟩

public theorem denseHdrBounds_set_wusable {h : FullHdr} (hb : DenseHdrBounds h) (wu : BitVec 64) :
    DenseHdrBounds (h.set_wusable wu) :=
  { hb with max_vars_lt := hb.max_vars_lt }

public theorem denseHdrBounds_set_num_binary {h : FullHdr} (hb : DenseHdrBounds h)
    (nb : BitVec 64) : DenseHdrBounds (h.set_num_binary nb) :=
  { hb with max_vars_lt := hb.max_vars_lt }

public theorem denseHdrBounds_set_arena_garbage {h : FullHdr} (hb : DenseHdrBounds h)
    (ag : BitVec 64) : DenseHdrBounds (h.set_arena_garbage ag) :=
  { hb with max_vars_lt := hb.max_vars_lt }

public theorem denseHdrBounds_set_ant_sz {h : FullHdr} (hb : DenseHdrBounds h)
    (a : BitVec 64) : DenseHdrBounds (h.set_ant_sz a) :=
  { hb with max_vars_lt := hb.max_vars_lt }

public theorem denseHdrBounds_set_inconsistent {h : FullHdr} (hb : DenseHdrBounds h)
    (inc : BitVec 64) : DenseHdrBounds (h.set_inconsistent inc) :=
  { hb with max_vars_lt := hb.max_vars_lt }

public theorem forwardDenseFrame_of_assignUnitHdr {h : FullHdr}
    (te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' : BitVec 64)
    (hcl0 : cl' = 0#64) :
    ForwardDenseFrame h (assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss') :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hcl0⟩

public theorem forwardDenseFrame_of_addBinHdr {h : FullHdr}
    (te' unass' unfl' wlen' wu' nb' oom' inc' : BitVec 64) (hl0 : h.cur_level = 0#64) :
    ForwardDenseFrame h (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc') :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
