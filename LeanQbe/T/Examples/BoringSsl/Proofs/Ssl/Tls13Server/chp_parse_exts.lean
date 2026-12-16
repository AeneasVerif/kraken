/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `chp_parse_exts`
(`Proofs.Ssl.Tls13Server.chp_parse_exts`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private def extFlagsMem (fp : BitVec 64) (a0 a1 a2 a3 a4 a5 : BitVec 8) : Mem 64 → Prop :=
  cell (t := i8) fp a0 ⋆ cell (t := i8) (fp + 1#64) a1 ⋆
  cell (t := i8) (fp + 2#64) a2 ⋆ cell (t := i8) (fp + 3#64) a3 ⋆
  cell (t := i8) (fp + 4#64) a4 ⋆ cell (t := i8) (fp + 5#64) a5

private def extOptUpd : Option (List UInt8) → Option (List UInt8) → Option (List UInt8)
  | some bs, _ => some bs
  | none, cur => cur

private def extOptAt (ptr : BitVec 64) : Option (List UInt8) → Mem 64 → Prop
  | some bs => Eq (bs.At ptr)
  | none => emp

private def extSlot (ptr : BitVec 64) (sz : Nat) (isOk : Bool)
    (fin opt : Option (List UInt8)) : Mem 64 → Prop :=
  if ptr = 0#64 then emp
  else if isOk then
    if !fin.isSome then emp
    else match opt with | some bs => Eq (bs.At ptr) | none => region ptr sz
  else region ptr sz

private theorem extFlagsMem_to_region6 {fp : BitVec 64} {a0 a1 a2 a3 a4 a5 : BitVec 8}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (extFlagsMem fp a0 a1 a2 a3 a4 a5 ⋆ F) m) :
    (region fp 6 ⋆ F) m := by
  have hsum : ([1, 1, 1, 1, 1, 1] : List Nat).sum = 6 := by decide
  rw [← hsum, ← regionList_eq fp _ (by decide)]
  dsimp only [regionList, extFlagsMem] at hm ⊢
  simp only [sep_emp, BitVec.add_assoc,
    show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
    show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
    show (3#64 : BitVec 64) + 1#64 = 4#64 from rfl,
    show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl]
  framecalc using hm

private theorem sep_eq_frame_ext {P F : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ F) m) :
    ∃ mF, F mF ∧ (P ⋆ Eq mF) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨m2, h2, sep_iff.mpr ⟨m1, m2, hu, hd, h1, rfl⟩⟩

private theorem sep_of_eq_frame_ext {P F : Mem 64 → Prop} {m mF : Mem 64}
    (hF : F mF) (h : (P ⋆ Eq mF) m) : (P ⋆ F) m := by
  obtain ⟨m1, _, hu, hd, h1, rfl⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, mF, hu, hd, h1, hF⟩

private theorem inter_ro_empty_of_region_upd_ext {a : BitVec 64} {n : Nat} {m0 m1 mF r : Mem 64}
    (h0 : (region a n ⋆ Eq mF) m0) (h1 : (region a n ⋆ Eq mF) m1)
    (hd : m0.inter r = ∅) : m1.inter r = ∅ := by
  obtain ⟨m0a, _, hu0, _, ⟨b0, hb0, rfl⟩, rfl⟩ := sep_iff.mp h0
  obtain ⟨m1a, _, hu1, _, ⟨b1, hb1, rfl⟩, rfl⟩ := sep_iff.mp h1
  rw [← hu1]
  exact inter_union_empty
    (at_inter_empty_of_len_eq (hb0.trans hb1.symm) (inter_of_union_left (hu0 ▸ hd)))
    (inter_of_union_right (hu0 ▸ hd))

private theorem inter_ro_empty_of_three_regs {a1 a2 a3 : BitVec 64} {n1 n2 n3 : Nat}
    {m0 m1 mF r : Mem 64}
    (h0 : (region a1 n1 ⋆ region a2 n2 ⋆ region a3 n3 ⋆ Eq mF) m0)
    (h1 : (region a1 n1 ⋆ region a2 n2 ⋆ region a3 n3 ⋆ Eq mF) m1)
    (hd : m0.inter r = ∅) : m1.inter r = ∅ := by
  obtain ⟨m0a, m0b, hu0, _, ⟨b01, h01, rfl⟩, h0b⟩ := sep_iff.mp
    (show (region a1 n1 ⋆ (region a2 n2 ⋆ (region a3 n3 ⋆ Eq mF))) m0 by fperm h0)
  obtain ⟨m0c, m0d, hu0b, _, ⟨b02, h02, rfl⟩, h0d⟩ := sep_iff.mp h0b
  obtain ⟨m0e, _, hu0d, _, ⟨b03, h03, rfl⟩, rfl⟩ := sep_iff.mp h0d
  obtain ⟨m1a, m1b, hu1, _, ⟨b11, h11, rfl⟩, h1b⟩ := sep_iff.mp
    (show (region a1 n1 ⋆ (region a2 n2 ⋆ (region a3 n3 ⋆ Eq mF))) m1 by fperm h1)
  obtain ⟨m1c, m1d, hu1b, _, ⟨b12, h12, rfl⟩, h1d⟩ := sep_iff.mp h1b
  obtain ⟨m1e, _, hu1d, _, ⟨b13, h13, rfl⟩, rfl⟩ := sep_iff.mp h1d
  have hd0b : m0b.inter r = ∅ := inter_of_union_right (hu0 ▸ hd)
  have hd0d : m0d.inter r = ∅ := inter_of_union_right (hu0b ▸ hd0b)
  rw [← hu1, ← hu1b, ← hu1d]
  exact inter_union_empty
    (at_inter_empty_of_len_eq (h01.trans h11.symm) (inter_of_union_left (hu0 ▸ hd)))
    (inter_union_empty
      (at_inter_empty_of_len_eq (h02.trans h12.symm) (inter_of_union_left (hu0b ▸ hd0b)))
      (inter_union_empty
        (at_inter_empty_of_len_eq (h03.trans h13.symm) (inter_of_union_left (hu0d ▸ hd0d)))
        (inter_of_union_right (hu0d ▸ hd0d))))

private theorem array_i16_of_region64 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 64 ⋆ F) m) :
    ∃ arr : List (BitVec 16), arr.length = 32 ∧ (array (t := i16) p arr ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  obtain ⟨arr, hl, harr⟩ := region_to_array_bits (b := 2) p 32 (by decide) hm1
  exact ⟨arr, hl, sep_iff.mpr ⟨m1, m2, hu, hd, harr, hm2⟩⟩

private theorem array_i16_to_region64 {p : BitVec 64} {arr : List (BitVec 16)}
    {F : Mem 64 → Prop} {m : Mem 64} (hl : arr.length = 32)
    (hm : (array (t := i16) p arr ⋆ F) m) : (region p 64 ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  have hr := array_to_region (t := i16) (a := p) (xs := arr) (by simp [hl, Ty.bytes, Ty.size]) hm1
  simp only [hl, Ty.bytes, Ty.size] at hr
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr, hm2⟩

private theorem list_contains_drop_step_ext {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (j : Nat) (x : α) (hj : j < xs.length) :
    (xs.drop j).contains x = (xs[j] == x || (xs.drop (j + 1)).contains x) := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [List.contains_cons]
  have hcomm : (x == xs[j]) = (xs[j] == x) := by
    by_cases h : xs[j] = x
    · subst h; simp
    · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  rw [hcomm]

private theorem list_take_set_append_ext {α : Type} (xs : List α) (n : Nat) (v : α)
    (hn : n < xs.length) :
    (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_set]
    by_cases hi : i < n
    · have hne : n ≠ i := by omega
      have hlenT : (xs.take n).length = n := List.length_take_of_le (by omega)
      rw [ite_eq_right hne, List.getElem_append_left (by omega : i < (xs.take n).length),
        List.getElem_take]
    · have heq : n = i := by simp only [List.length_take, List.length_set] at h1; omega
      subst heq
      have hlenT : (xs.take n).length = n := List.length_take_of_le (by omega)
      rw [ite_eq_left rfl, List.getElem_append_right (by omega : (xs.take n).length ≤ n)]
      simp [hlenT]

private theorem list_drop_take_drop {α : Type} (bs : List α) (a b k : Nat) :
    ((bs.drop a).take b).drop k = (bs.drop (a + k)).take (b - k) := by
  rw [List.drop_take, List.drop_drop]

private theorem bv64_and1_ne0_iff (x : BitVec 64) :
    (x &&& 1#64 ≠ 0#64) ↔ x.toNat % 2 ≠ 0 := by
  have h : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro hne hm; apply hne; apply BitVec.eq_of_toNat_eq; rw [h, hm]; rfl
  · intro hm heq; apply hm; rw [← h, heq]; rfl

private theorem bv8_or_zext32 (x k : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x ||| BitVec.setWidth 32 k) = x ||| k := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 8 := x.isLt; have hk : k.toNat < 2 ^ 8 := k.isLt
  have hor : x.toNat ||| k.toNat < 2 ^ 8 := Nat.or_lt_two_pow hx hk
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or,
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt hor]

private theorem bv16_zext32_eq_iff_ext (a b : BitVec 16) :
    BitVec.setWidth 32 a = BitVec.setWidth 32 b ↔ a = b := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 16 < 2 ^ 32)),
      Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 16 < 2 ^ 32))] at h1
    exact h1
  · intro h; rw [h]

private theorem join_group_ext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {as : List Ty} {Q : Post rs} {X : XPost}
    {body : Tup Cont [as] → Tup Val as → Expr Val Cont rs}
    {entry : Tup Cont [as] → Expr Val Cont rs} {m : Mem 64}
    (P : Tup Val as → Mem 64 → Prop)
    (hbody : ∀ (Js : Tup Cont [as]) xs m', P xs m' → wpRoInd ro Γ Ψ Q X (body Js xs) m')
    (hentry : ∀ (Js : Tup Cont [as]), (∀ xs m', P xs m' → Js.fst xs m') →
      wpRoInd ro Γ Ψ Q X (entry Js) m) :
    wpRoInd ro Γ Ψ Q X (.group (fun Js => Blocks.cons (body Js) Blocks.nil) entry) m := by
  dsimp only [wpRoInd]; intro Js hc
  exact hentry Js fun xs m' hP => hc.1 xs m' (hbody Js xs m' hP)

private theorem unwrap_noop_join_ext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {J : Cont []} {entry : Tup Cont [[]] → Expr Val Cont rs} {m : Mem 64}
    (h : ∀ Js : Tup Cont [[]], (∀ m', J () m' → Js.fst () m') → wpRoInd ro Γ Ψ Q X (entry Js) m) :
    wpRoInd ro Γ Ψ Q X (.group (fun _ => Blocks.cons (fun _ => .jump J ()) Blocks.nil) entry) m :=
  join_group_ext (fun _ m' => J () m') (fun _ _ _ hJ => hJ)
    (fun Js hJs => h Js (fun m' hJ => hJs () m' hJ))

private theorem step_jnz_false_ext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {b : Bool} {e1 e2 : Expr Val Cont rs} {m : Mem 64}
    (hb : b = false) (hk : wpRoInd ro Γ Ψ Q X e2 m) :
    wpRoInd ro Γ Ψ Q X (.jnz (Arg.var b) e1 e2) m := by
  rw [hb]; dsimp only [wpRoInd, Arg.val]; exact ⟨fun h => Bool.noConfusion h, fun _ => hk⟩

private theorem step_jnz_true_ext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {b : Bool} {e1 e2 : Expr Val Cont rs} {m : Mem 64}
    (hb : b = true) (hk : wpRoInd ro Γ Ψ Q X e1 m) :
    wpRoInd ro Γ Ψ Q X (.jnz (Arg.var b) e1 e2) m := by
  rw [hb]; dsimp only [wpRoInd, Arg.val]; exact ⟨fun _ => hk, fun h => Bool.noConfusion h⟩

private theorem with_mem_ext {P : Mem 64 → Prop} {m : Mem 64}
    (k : ∀ m', m' = m → P m') : P m := k m rfl

private theorem ext_store_cell_ro {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {aArg : Arg Val i64} {vArg : Arg Val i8}
    {a0 : BitVec 64} {vOld vNew : BitVec 8} {k : Expr Val Cont rs}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (ha : aArg.val = a0) (hv : vArg.val = vNew)
    (hm : (cell (t := i8) a0 vOld ⋆ Rest) m)
    (hk : ∀ m', (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      (cell (t := i8) a0 vNew ⋆ Rest) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i8) vArg aArg k) m := by
  obtain ⟨mF, hRest, hmF⟩ := sep_eq_frame_ext hm
  have hst := store_cell (t := i8) (a := aArg.val) (v := vArg.val) (by decide)
    (by rw [ha]; exact hmF)
  have hcell' : (cell (t := i8) a0 vNew ⋆ Eq mF) (storeMem m i8 aArg.val vArg.val) := by
    rw [← ha, ← hv]; exact hst.2
  refine ⟨hst.1, hk _ (fun hd => inter_ro_empty_of_region_upd_ext (a := a0) (n := 1) (mF := mF)
    (by framecalc using hmF) (by framecalc using hcell') hd)
    (sep_of_eq_frame_ext hRest hcell')⟩

private theorem step_u16_ext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {bs : List UInt8} {off : Nat} {aArg : Arg Val i64}
    {k : Tup Val [i16] → Expr Val Cont rs} {m : Mem 64}
    (hU16 : Γ.Has "chp_u16" (chpU16Spec ro))
    (ha : aArg.val = p + BitVec.ofNat 64 off) (hfit : off + 2 ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) (hbr : BytesReadable ro m p bs)
    (hk : wpRoInd ro Γ Ψ Q X (k (beU16 bs off, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64]) (bs := [i16]) "chp_u16" (aArg, ()) k) m := by
  have h2 := bytesReadable_of_two (off := off) hfit hmax hbr
  rw [← ha] at h2
  have hbe : beU16 [bs.getD off 0, bs.getD (off + 1) 0] 0 = beU16 bs off := by simp [beU16]
  refine ⟨fun r m' => r = (beU16 bs off, ()) ∧ m' = m, X,
    hU16 _ m _ X ⟨bs.getD off 0, bs.getD (off + 1) 0, h2, ⟨by rw [hbe], rfl⟩⟩, ?_,
    fun _ _ _ _ h => h⟩
  rintro ⟨v, ⟨⟩⟩ m' ⟨hv, hm'⟩; subst m'; cases hv; exact hk

private theorem step_has_u16_ext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {aArg nArg : Arg Val i64} {ndArg : Arg Val i16}
    {bs : List UInt8} {off len : Nat} {needle : BitVec 16}
    {k : Tup Val [i32] → Expr Val Cont rs} {m : Mem 64}
    (hHas : Γ.Has "chp_has_u16" (chpHasU16Spec ro))
    (ha : aArg.val = p + BitVec.ofNat 64 off) (hn : nArg.val = BitVec.ofNat 64 len)
    (hnd : ndArg.val = needle)
    (hfit : off + len ≤ bs.length) (hmax : bs.length < 2 ^ 64) (heven : len % 2 = 0)
    (hbr : BytesReadable ro m p bs)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (if chpHasU16Pure ((bs.drop off).take len) needle = true then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i16]) (bs := [i32]) "chp_has_u16"
      (aArg, nArg, ndArg, ()) k) m := by
  have hSl := bytesReadable_slice (off := off) (n := len) hfit hmax hbr
  rw [← ha] at hSl
  have hLenN : nArg.val.toNat = len := by rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hNeOdd : ¬ nArg.val.toNat % 2 ≠ 0 := by rw [hLenN]; omega
  refine ⟨fun r m' =>
      r = (if chpHasU16Pure ((bs.drop off).take len) needle = true then 1#32 else 0#32, ()) ∧
      m' = m, X, hHas _ m _ X (by
        dsimp only [vals, chpHasU16Spec]; rw [ite_eq_right hNeOdd]
        exact ⟨(bs.drop off).take len, by rw [List.length_take_of_le (by simp; omega), hLenN],
          hSl, ⟨by rw [hnd], rfl⟩⟩), ?_, fun _ _ _ _ h => h⟩
  rintro ⟨v, ⟨⟩⟩ m' ⟨hv, hm'⟩; subst m'; cases hv; exact hk

private theorem load_byte_getD_ext {ro : RoState} {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {off : Nat} (hfit : off < bs.length) (hmax : bs.length < 2 ^ 64)
    (hbr : BytesReadable ro m p bs) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) = some (bs.getD off 0).toBitVec := by
  simp only [List.getD, List.getElem?_eq_getElem hfit, Option.getD_some]
  exact load_byte_readable hfit hmax hbr

private theorem ext_br_of_disj {ro : RoState} {P R : Mem 64 → Prop} {m m0 : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (hm : (P ⋆ R) m) (hDm : m0.inter ro.mem = ∅ → m.inter ro.mem = ∅)
    (hBr : BytesReadableDisj ro R m0 p bs) : BytesReadable ro m p bs := by
  rcases hBr with hL | ⟨hd0, R_ro, hro⟩
  · exact bytesReadable_of_disj hm (Or.inl hL)
  · exact Or.inr ⟨hDm hd0, R_ro, hro⟩

private theorem ks_pre_to_three_regs (outX outP fp : BitVec 64) (ox' op' : Option (List UInt8))
    (a4 a5 : BitVec 8) (mRest m5 : Mem 64)
    (hm5 : ((if outX = 0#64 ∨ !ox'.isSome then emp else region outX 32) ⋆
            (if outP = 0#64 ∨ !op'.isSome then emp else region outP 65) ⋆
            cell (t := i8) (fp + 4#64) a4 ⋆ cell (t := i8) (fp + 5#64) a5 ⋆ Eq mRest) m5) :
    (region outX (if outX = 0#64 ∨ !ox'.isSome then 0 else 32) ⋆
     region outP (if outP = 0#64 ∨ !op'.isSome then 0 else 65) ⋆
     region (fp + 4#64) 2 ⋆ Eq mRest) m5 := by
  have h2r : region (fp + 4#64) 2 = (region (fp + 4#64) 1 ⋆ region (fp + 5#64) 1) := by
    have hsp := region_split (a := fp + 4#64) (n1 := 1) (n2 := 1) (by decide)
    simpa only [BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl] using hsp
  rw [h2r]
  by_cases hx : outX = 0#64 ∨ !ox'.isSome <;> by_cases hp : outP = 0#64 ∨ !op'.isSome
  all_goals
    simp only [hx, hp, ↓reduceIte, region_zero] at hm5 ⊢
    framecalc using hm5

private theorem ks_post_to_three_regs (outX outP fp : BitVec 64) (ox' op' : Option (List UInt8))
    (a4' a5' : BitVec 8) (mRest m6 : Mem 64)
    (hm6 : ((if outX = 0#64 then emp else extOptAt outX ox') ⋆
            (if outP = 0#64 then emp else extOptAt outP op') ⋆
            cell (t := i8) (fp + 4#64) a4' ⋆ cell (t := i8) (fp + 5#64) a5' ⋆ Eq mRest) m6)
    (hox'L : ∀ x, ox' = some x → x.length = 32) (hop'L : ∀ p2, op' = some p2 → p2.length = 65) :
    (region outX (if outX = 0#64 ∨ !ox'.isSome then 0 else 32) ⋆
     region outP (if outP = 0#64 ∨ !op'.isSome then 0 else 65) ⋆
     region (fp + 4#64) 2 ⋆ Eq mRest) m6 := by
  have h2r : region (fp + 4#64) 2 = (region (fp + 4#64) 1 ⋆ region (fp + 5#64) 1) := by
    have hsp := region_split (a := fp + 4#64) (n1 := 1) (n2 := 1) (by decide)
    simpa only [BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl] using hsp
  rw [h2r]
  cases ox' with
  | none =>
    cases op' with
    | none =>
      by_cases h0x : outX = 0#64 <;> by_cases h0p : outP = 0#64 <;>
        simp [extOptAt, h0x, h0p, region_zero] at hm6 ⊢ <;> framecalc using hm6
    | some p' =>
      have := hop'L p' rfl
      by_cases h0x : outX = 0#64 <;> by_cases h0p : outP = 0#64 <;>
        simp [extOptAt, h0x, h0p, region_zero] at hm6 ⊢ <;> framecalc using hm6
  | some x' =>
    have := hox'L x' rfl
    cases op' with
    | none =>
      by_cases h0x : outX = 0#64 <;> by_cases h0p : outP = 0#64 <;>
        simp [extOptAt, h0x, h0p, region_zero] at hm6 ⊢ <;> framecalc using hm6
    | some p' =>
      have := hop'L p' rfl
      by_cases h0x : outX = 0#64 <;> by_cases h0p : outP = 0#64 <;>
        simp [extOptAt, h0x, h0p, region_zero] at hm6 ⊢ <;> framecalc using hm6

private theorem br_lift_eq_frame {ro : RoState} {R P : Mem 64 → Prop} {m mRest : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (hRest : (P ⋆ R) mRest) (hBr : BytesReadableDisj ro R m p bs) :
    BytesReadableDisj ro (Eq mRest) m p bs := by
  rcases hBr with hL | ⟨hd0, R_ro, hro⟩
  · left; intro mr hmr; subst hmr
    obtain ⟨mP, mR, hu, hd, _, hR⟩ := sep_iff.mp hRest
    obtain ⟨R', hR'⟩ := hL mR hR
    exact ⟨Eq mP ⋆ R', by have h1 := sep_iff.mpr ⟨mP, mR, hu, hd, rfl, hR'⟩; fperm h1⟩
  · exact Or.inr ⟨hd0, R_ro, hro⟩

private theorem ext_slot_split (ptr : BitVec 64) (sz : Nat) (isOk : Bool)
    (fin cur upd : Option (List UInt8)) (mx : Mem 64)
    (hcurL : ∀ v, cur = some v → v.length = sz)
    (hFinT : upd.isSome = true → isOk = true → fin.isSome = true)
    (hmx : extSlot ptr sz isOk fin cur mx) :
    ((if ptr = 0#64 ∨ !upd.isSome then emp else region ptr sz) ⋆
     (if ptr = 0#64 ∨ upd.isSome then emp else extSlot ptr sz isOk fin cur)) mx := by
  by_cases h0 : ptr = 0#64
  · simp [extSlot, h0, sep_emp] at hmx ⊢; exact hmx
  · cases upd with
    | none => simp [h0, emp_sep]; exact hmx
    | some u =>
      simp only [h0, Option.isSome, Bool.not_true, Bool.false_eq_true, false_or, or_true,
        ↓reduceIte, sep_emp]
      dsimp only [extSlot] at hmx; rw [ite_eq_right h0] at hmx
      by_cases hok : isOk = true
      · simp only [hok, hFinT rfl hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmx
        cases cur with
        | none => exact hmx
        | some c => dsimp only at hmx; exact ⟨c, hcurL c rfl, hmx.symm⟩
      · rw [ite_eq_right hok] at hmx; exact hmx

private theorem ext_slot_join (ptr : BitVec 64) (sz : Nat) (isOk : Bool)
    (fin cur upd : Option (List UInt8)) (mx : Mem 64)
    (hupdL : ∀ v, upd = some v → v.length = sz)
    (hFinT : upd.isSome = true → isOk = true → fin.isSome = true)
    (hmx : ((if ptr = 0#64 then emp else extOptAt ptr upd) ⋆
            (if ptr = 0#64 ∨ upd.isSome then emp else extSlot ptr sz isOk fin cur)) mx) :
    extSlot ptr sz isOk fin (extOptUpd upd cur) mx := by
  by_cases h0 : ptr = 0#64
  · simp [extSlot, h0, sep_emp] at hmx ⊢; exact hmx
  · cases upd with
    | none => simp [extOptAt, extOptUpd, h0, emp_sep] at hmx ⊢; exact hmx
    | some u =>
      simp only [extOptAt, extOptUpd, h0, Option.isSome, or_true, ↓reduceIte, sep_emp] at hmx ⊢
      dsimp only [extSlot]; rw [ite_eq_right h0]
      by_cases hok : isOk = true
      · simp only [hok, hFinT rfl hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hmx
      · rw [ite_eq_right hok]; exact ⟨u, hupdL u rfl, hmx.symm⟩

private theorem ext_step_find_ks_err {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p outX outP flagsPtr pSeen : BitVec 64}
    {aArg lArg fArg : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {ksBs : List UInt8} {a0 a1 a2 a4 a5 : BitVec 8} {seenArr : List (BitVec 16)}
    {e : BitVec 32} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hKs : Γ.Has "chp_find_ks" (chpFindKsSpec ro))
    (ha : aArg.val = p) (hl : lArg.val.toNat = ksBs.length)
    (hMax : lArg.val.toNat + 65540 < 2 ^ 64) (hf : fArg.val = flagsPtr + 4#64)
    (hks : chpFindKsPure ksBs = .err e)
    (hm5 : ((if outX = 0#64 then emp else region outX 32) ⋆
            (if outP = 0#64 then emp else region outP 65) ⋆
            extFlagsMem flagsPtr a0 a1 a2 1#8 a4 a5 ⋆ array (t := i16) pSeen seenArr ⋆ R) m5)
    (hBr : BytesReadableDisj ro R m5 p ksBs)
    (hk : ∀ a4' a5' m6,
      ((if outX = 0#64 then emp else region outX 32) ⋆
       (if outP = 0#64 then emp else region outP 65) ⋆
       extFlagsMem flagsPtr a0 a1 a2 1#8 a4' a5' ⋆ array (t := i16) pSeen seenArr ⋆ R) m6 →
      wpRoInd ro Γ Ψ Q X (k (e, ())) m6) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i32]) "chp_find_ks"
      (aArg, lArg, Arg.var outX, Arg.var outP, fArg, ()) k) m5 := by
  let Rks : Mem 64 → Prop :=
    cell (t := i8) flagsPtr a0 ⋆ cell (t := i8) (flagsPtr + 1#64) a1 ⋆
    cell (t := i8) (flagsPtr + 2#64) a2 ⋆ cell (t := i8) (flagsPtr + 3#64) 1#8 ⋆
    array (t := i16) pSeen seenArr ⋆ R
  have hBrKs : BytesReadableDisj ro Rks m5 p ksBs :=
    bytesReadableDisj_weaken_frame (ro := ro) (m := m5)
      (P := cell (t := i8) flagsPtr a0 ⋆ cell (t := i8) (flagsPtr + 1#64) a1 ⋆
        cell (t := i8) (flagsPtr + 2#64) a2 ⋆ cell (t := i8) (flagsPtr + 3#64) 1#8 ⋆
        array (t := i16) pSeen seenArr) hBr
  have h41 : flagsPtr + 4#64 + 1#64 = flagsPtr + 5#64 := by simp only [BitVec.add_assoc]; rfl
  refine ⟨fun r m6 => r = (e, ()) ∧ ∃ a4' a5',
    ((if outX = 0#64 then emp else region outX 32) ⋆
     (if outP = 0#64 then emp else region outP 65) ⋆
     extFlagsMem flagsPtr a0 a1 a2 1#8 a4' a5' ⋆ array (t := i16) pSeen seenArr ⋆ R) m6, X,
    hKs _ m5 _ X ?_, fun ⟨_, ⟨⟩⟩ m6 ⟨hr, a4', a5', hm6⟩ => by cases hr; exact hk a4' a5' m6 hm6,
    fun _ _ _ _ h => h⟩
  dsimp only [vals, chpFindKsSpec]
  refine ⟨ksBs, a4, a5, Rks, hl.symm, hMax, ?_⟩
  simp only [hks]
  refine ⟨?_, fun _ => by dsimp only [Arg.val] at ha ⊢; rw [ha]; exact hBrKs,
    fun a4' a5' m' hm' => ⟨trivial, a4', a5', ?_⟩⟩
  · dsimp only [Arg.val] at hf ⊢; rw [hf, h41]
    dsimp only [extFlagsMem] at hm5; dsimp only [Rks]; framecalc using hm5
  · dsimp only [Arg.val] at hf hm'; rw [hf, h41] at hm'
    dsimp only [extFlagsMem, Rks] at hm' ⊢; framecalc using hm'

private theorem ext_step_find_ks_ok {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p outX outP flagsPtr pSeen : BitVec 64}
    {aArg lArg fArg : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {ksBs : List UInt8} {isOk : Bool} {oxFin opFin ox op ox' op' : Option (List UInt8)}
    {a0 a1 a2 a4 a5 : BitVec 8} {seenArr : List (BitVec 16)}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (hKs : Γ.Has "chp_find_ks" (chpFindKsSpec ro))
    (ha : aArg.val = p) (hl : lArg.val.toNat = ksBs.length)
    (hMax : lArg.val.toNat + 65540 < 2 ^ 64) (hf : fArg.val = flagsPtr + 4#64)
    (hks : chpFindKsPure ksBs = .ok ox' op')
    (hoxL : ∀ x, ox = some x → x.length = 32) (hopL : ∀ p2, op = some p2 → p2.length = 65)
    (hox'L : ∀ x, ox' = some x → x.length = 32) (hop'L : ∀ p2, op' = some p2 → p2.length = 65)
    (hOxFinT : ox'.isSome = true → isOk = true → oxFin.isSome = true)
    (hOpFinT : op'.isSome = true → isOk = true → opFin.isSome = true)
    (hm5 : (extSlot outX 32 isOk oxFin ox ⋆ extSlot outP 65 isOk opFin op ⋆
            extFlagsMem flagsPtr a0 a1 a2 1#8 a4 a5 ⋆ array (t := i16) pSeen seenArr ⋆ R) m5)
    (hBr : BytesReadableDisj ro R m5 p ksBs)
    (hk : ∀ m6, (m5.inter ro.mem = ∅ → m6.inter ro.mem = ∅) →
      (extSlot outX 32 isOk oxFin (extOptUpd ox' ox) ⋆
       extSlot outP 65 isOk opFin (extOptUpd op' op) ⋆
       extFlagsMem flagsPtr a0 a1 a2 1#8 (if ox'.isSome then 1#8 else a4)
         (if op'.isSome then 1#8 else a5) ⋆ array (t := i16) pSeen seenArr ⋆ R) m6 →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m6) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i32]) "chp_find_ks"
      (aArg, lArg, Arg.var outX, Arg.var outP, fArg, ()) k) m5 := by
  let xNeed : Mem 64 → Prop := if outX = 0#64 ∨ !ox'.isSome then emp else region outX 32
  let xHold : Mem 64 → Prop :=
    if outX = 0#64 ∨ ox'.isSome then emp else extSlot outX 32 isOk oxFin ox
  let pNeed : Mem 64 → Prop := if outP = 0#64 ∨ !op'.isSome then emp else region outP 65
  let pHold : Mem 64 → Prop :=
    if outP = 0#64 ∨ op'.isSome then emp else extSlot outP 65 isOk opFin op
  have hm5Sp : ((xNeed ⋆ pNeed ⋆ cell (t := i8) (flagsPtr + 4#64) a4 ⋆
      cell (t := i8) (flagsPtr + 5#64) a5) ⋆
      (xHold ⋆ pHold ⋆ cell (t := i8) flagsPtr a0 ⋆ cell (t := i8) (flagsPtr + 1#64) a1 ⋆
       cell (t := i8) (flagsPtr + 2#64) a2 ⋆ cell (t := i8) (flagsPtr + 3#64) 1#8 ⋆
       array (t := i16) pSeen seenArr ⋆ R)) m5 := by
    obtain ⟨mx, mrx, hu1, hd1, hmx, hmrx⟩ :=
      sep_iff.mp (show (extSlot outX 32 isOk oxFin ox ⋆ _) m5 by fperm hm5)
    obtain ⟨mp, mrp, hu2, hd2, hmp, hmrp⟩ :=
      sep_iff.mp (show (extSlot outP 65 isOk opFin op ⋆ _) mrx by fperm hmrx)
    have h1 := sep_iff.mpr ⟨mx, mrx, hu1, hd1,
      ext_slot_split outX 32 isOk oxFin ox ox' mx hoxL hOxFinT hmx,
      sep_iff.mpr ⟨mp, mrp, hu2, hd2,
        ext_slot_split outP 65 isOk opFin op op' mp hopL hOpFinT hmp, hmrp⟩⟩
    dsimp only [extFlagsMem] at h1; dsimp only [xNeed, xHold, pNeed, pHold]; framecalc using h1
  obtain ⟨mRest, hRest, hm5Rest⟩ := sep_eq_frame_ext hm5Sp
  have hBrKs : BytesReadableDisj ro (Eq mRest) m5 p ksBs :=
    br_lift_eq_frame (by fperm hRest : (_ ⋆ R) mRest) hBr
  have hPre3 := ks_pre_to_three_regs outX outP flagsPtr ox' op' a4 a5 mRest m5
    (by dsimp only [xNeed, pNeed] at hm5Rest; fperm hm5Rest)
  let a4' := if ox'.isSome then 1#8 else a4
  let a5' := if op'.isSome then 1#8 else a5
  have h41 : flagsPtr + 4#64 + 1#64 = flagsPtr + 5#64 := by simp only [BitVec.add_assoc]; rfl
  refine ⟨fun r m6 => r = (1#32, ()) ∧
    ((if outX = 0#64 then emp else extOptAt outX ox') ⋆
     (if outP = 0#64 then emp else extOptAt outP op') ⋆
     cell (t := i8) (flagsPtr + 4#64) a4' ⋆ cell (t := i8) (flagsPtr + 5#64) a5' ⋆
     Eq mRest) m6, X, hKs _ m5 _ X ?_, fun ⟨_, ⟨⟩⟩ m6 ⟨hr, hm6Rest⟩ => ?_, fun _ _ _ _ h => h⟩
  · dsimp only [vals, chpFindKsSpec]
    refine ⟨ksBs, a4, a5, Eq mRest, hl.symm, hMax, ?_⟩
    simp only [hks]
    refine ⟨?_, fun _ => by dsimp only [Arg.val] at ha ⊢; rw [ha]; exact hBrKs,
      fun m' hm' => ⟨trivial, ?_⟩⟩
    · dsimp only [Arg.val] at hf ⊢; rw [hf, h41]
      dsimp only [xNeed, pNeed] at hm5Rest; framecalc using hm5Rest
    · dsimp only [Arg.val] at hf hm'; rw [hf, h41] at hm'
      dsimp only [a4', a5']
      cases ox' <;> cases op' <;> simp only [extOptAt] at hm' ⊢ <;> framecalc using hm'
  · cases hr
    have hPost3 := ks_post_to_three_regs outX outP flagsPtr ox' op' a4' a5' mRest m6
      (by fperm hm6Rest) hox'L hop'L
    have hFull := sep_of_eq_frame_ext hRest (by fperm hm6Rest :
      (((if outX = 0#64 then emp else extOptAt outX ox') ⋆
        (if outP = 0#64 then emp else extOptAt outP op') ⋆
        cell (t := i8) (flagsPtr + 4#64) a4' ⋆ cell (t := i8) (flagsPtr + 5#64) a5') ⋆
       Eq mRest) m6)
    obtain ⟨mx, mrx, hu1, hd1, hmx, hmrx⟩ := sep_iff.mp
      (show (((if outX = 0#64 then emp else extOptAt outX ox') ⋆ xHold) ⋆ _) m6 by fperm hFull)
    obtain ⟨mp, mrp, hu2, hd2, hmp, hmrp⟩ := sep_iff.mp
      (show (((if outP = 0#64 then emp else extOptAt outP op') ⋆ pHold) ⋆ _) mrx by fperm hmrx)
    have hm6 : (extSlot outX 32 isOk oxFin (extOptUpd ox' ox) ⋆
        extSlot outP 65 isOk opFin (extOptUpd op' op) ⋆
        extFlagsMem flagsPtr a0 a1 a2 1#8 a4' a5' ⋆ array (t := i16) pSeen seenArr ⋆ R) m6 := by
      have h1 := sep_iff.mpr ⟨mx, mrx, hu1, hd1,
        ext_slot_join outX 32 isOk oxFin ox ox' mx hox'L hOxFinT hmx,
        sep_iff.mpr ⟨mp, mrp, hu2, hd2,
          ext_slot_join outP 65 isOk opFin op op' mp hop'L hOpFinT hmp, hmrp⟩⟩
      dsimp only [extFlagsMem]; framecalc using h1
    exact hk m6 (fun hd => inter_ro_empty_of_three_regs hPre3 hPost3 hd) hm6

private theorem ext_pre_unpack (ro : RoState) (p endPos outX outP flagsPtr : BitVec 64)
    (bs : List UInt8) (f0 f1 f2 f3 f4 f5 : BitVec 8) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i32])
    (hBody : match chpParseExtsPure bs f0 f1 f2 f3 with
      | .err code =>
        ((if outX = 0#64 then emp else region outX 32) ⋆
         (if outP = 0#64 then emp else region outP 65) ⋆
         extFlagsMem flagsPtr f0 f1 f2 f3 f4 f5 ⋆ R) m ∧
        (endPos ≠ 0#64 → BytesReadableDisj ro R m p bs) ∧
        ∀ m', ((if outX = 0#64 then emp else region outX 32) ⋆
          (if outP = 0#64 then emp else region outP 65) ⋆ region flagsPtr 6 ⋆ R) m' →
          Q (code, ()) m'
      | .ok g0 g1 g2 g3 ox op =>
        ((if outX = 0#64 ∨ !ox.isSome then emp else region outX 32) ⋆
         (if outP = 0#64 ∨ !op.isSome then emp else region outP 65) ⋆
         extFlagsMem flagsPtr f0 f1 f2 f3 f4 f5 ⋆ R) m ∧
        (endPos ≠ 0#64 → BytesReadableDisj ro R m p bs) ∧
        ∀ m', ((if outX = 0#64 then emp
                else match ox with | some x => Eq (x.At outX) | none => emp) ⋆
          (if outP = 0#64 then emp else match op with | some p2 => Eq (p2.At outP) | none => emp) ⋆
          extFlagsMem flagsPtr g0 g1 g2 g3 (if ox.isSome then 1#8 else f4)
            (if op.isSome then 1#8 else f5) ⋆ R) m' → Q (1#32, ()) m') :
    let isOk : Bool := match chpParseExtsPure bs f0 f1 f2 f3 with
      | .ok _ _ _ _ _ _ => true | .err _ => false
    let oxFin := match chpParseExtsPure bs f0 f1 f2 f3 with
      | .ok _ _ _ _ ox _ => ox | .err _ => none
    let opFin := match chpParseExtsPure bs f0 f1 f2 f3 with
      | .ok _ _ _ _ _ op => op | .err _ => none
    (extSlot outX 32 isOk oxFin none ⋆ extSlot outP 65 isOk opFin none ⋆
      extFlagsMem flagsPtr f0 f1 f2 f3 f4 f5 ⋆ R) m ∧
    (endPos ≠ 0#64 → BytesReadableDisj ro R m p bs) := by
  dsimp only
  cases hres : chpParseExtsPure bs f0 f1 f2 f3 with
  | err code =>
    rw [hres] at hBody
    refine ⟨?_, hBody.2.1⟩
    simp only [extSlot, Bool.false_eq_true, ↓reduceIte]; exact hBody.1
  | ok g0 g1 g2 g3 ox op =>
    rw [hres] at hBody
    refine ⟨?_, hBody.2.1⟩
    have hx : extSlot outX 32 true ox none =
        (if outX = 0#64 ∨ !ox.isSome then emp else region outX 32) := by
      dsimp only [extSlot]; by_cases h0 : outX = 0#64 <;> cases ox <;> simp [h0]
    have hp : extSlot outP 65 true op none =
        (if outP = 0#64 ∨ !op.isSome then emp else region outP 65) := by
      dsimp only [extSlot]; by_cases h0 : outP = 0#64 <;> cases op <;> simp [h0]
    rw [hx, hp]; exact hBody.1

private theorem ext_exit_err_aux (outX outP flagsPtr pSeen : BitVec 64)
    (a0 a1 a2 a3 a4 a5 : BitVec 8) (seenArr : List (BitVec 16))
    (ox op oxFin opFin : Option (List UInt8)) (R : Mem 64 → Prop) (ml : Mem 64)
    (Q : Post [i32]) (code : BitVec 32)
    (hArrL : seenArr.length = 32)
    (hml : (extSlot outX 32 false oxFin ox ⋆ extSlot outP 65 false opFin op ⋆
      extFlagsMem flagsPtr a0 a1 a2 a3 a4 a5 ⋆ array (t := i16) pSeen seenArr ⋆ R) ml)
    (hQ : ∀ m', ((if outX = 0#64 then emp else region outX 32) ⋆
      (if outP = 0#64 then emp else region outP 65) ⋆ region flagsPtr 6 ⋆ R) m' →
      Q (code, ()) m') :
    ∃ m', (Eq m' ⋆ region pSeen 64) ml ∧ Q (code, ()) m' := by
  simp only [extSlot, Bool.false_eq_true, ↓reduceIte] at hml
  have hmlReg := array_i16_to_region64 hArrL (by fperm hml)
  have hmlF := extFlagsMem_to_region6 (by fperm hmlReg)
  exact stackalloc_exit
    (H := (if outX = 0#64 then emp else region outX 32) ⋆
          (if outP = 0#64 then emp else region outP 65) ⋆ region flagsPtr 6 ⋆ R)
    (by fperm hmlF) (fun m' hm' => hQ m' (by framecalc using hm'))

private theorem ext_exit_ok_aux (outX outP flagsPtr pSeen : BitVec 64)
    (g0 g1 g2 g3 f4 f5 a4 a5 : BitVec 8) (seenArr : List (BitVec 16))
    (ox op : Option (List UInt8)) (R : Mem 64 → Prop) (ml : Mem 64) (Q : Post [i32])
    (hArrL : seenArr.length = 32)
    (ha4 : a4 = if ox.isSome then 1#8 else f4) (ha5 : a5 = if op.isSome then 1#8 else f5)
    (hml : (extSlot outX 32 true ox ox ⋆ extSlot outP 65 true op op ⋆
      extFlagsMem flagsPtr g0 g1 g2 g3 a4 a5 ⋆ array (t := i16) pSeen seenArr ⋆ R) ml)
    (hQ : ∀ m', ((if outX = 0#64 then emp else extOptAt outX ox) ⋆
      (if outP = 0#64 then emp else extOptAt outP op) ⋆
      extFlagsMem flagsPtr g0 g1 g2 g3 (if ox.isSome then 1#8 else f4)
        (if op.isSome then 1#8 else f5) ⋆ R) m' → Q (1#32, ()) m') :
    ∃ m', (Eq m' ⋆ region pSeen 64) ml ∧ Q (1#32, ()) m' := by
  have hx : extSlot outX 32 true ox ox = (if outX = 0#64 then emp else extOptAt outX ox) := by
    dsimp only [extSlot]; by_cases h0 : outX = 0#64 <;> cases ox <;> simp [h0, extOptAt]
  have hp : extSlot outP 65 true op op = (if outP = 0#64 then emp else extOptAt outP op) := by
    dsimp only [extSlot]; by_cases h0 : outP = 0#64 <;> cases op <;> simp [h0, extOptAt]
  rw [hx, hp, ha4, ha5] at hml
  have hmlReg := array_i16_to_region64 hArrL (by fperm hml)
  exact stackalloc_exit
    (H := (if outX = 0#64 then emp else extOptAt outX ox) ⋆
          (if outP = 0#64 then emp else extOptAt outP op) ⋆
          extFlagsMem flagsPtr g0 g1 g2 g3 (if ox.isSome then 1#8 else f4)
            (if op.isSome then 1#8 else f5) ⋆ R)
    (by fperm hmlReg) hQ

private c0_subexpr! extB002b from chp_parse_exts_body at
  [to_stackalloc, stackBody, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF,
   after_call "chp_u16", after_call "chp_u16", to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, body 0, to_group, entry, to_jnz, jnzT]

private c0_subexpr! extB000a from chp_parse_exts_body at
  [to_stackalloc, stackBody, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF,
   after_call "chp_u16", after_call "chp_u16", to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, body 0, to_group, entry, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT]

private c0_subexpr! extB000d from chp_parse_exts_body at
  [to_stackalloc, stackBody, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF,
   after_call "chp_u16", after_call "chp_u16", to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, body 0, to_group, entry, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! extB0033 from chp_parse_exts_body at
  [to_stackalloc, stackBody, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF,
   after_call "chp_u16", after_call "chp_u16", to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, body 0, to_group, entry, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private theorem ext_branch_002b_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hHas : Γ.Has "chp_has_u16" (chpHasU16Spec ro))
    (p flagsPtr pSeen el64 pos4 : BitVec 64) (bs : List UInt8)
    (posN el : Nat) (a0 a1 a2 a3 a4 a5 : BitVec 8)
    (R F0 : Mem 64 → Prop) (m m4 : Mem 64)
    (Q : Post [i32]) (X : XPost) (done : Cont [i32]) (Js : Tup Cont [[]])
    (hd : ∀ res m_out, (∃ m', (Eq m' ⋆ region pSeen 64) m_out ∧ Q res m') → done res m_out)
    (hbsMax : bs.length < 2 ^ 64) (hel64 : el64.toNat = el) (helLt : el < 65536)
    (hfit : posN + 4 + el ≤ bs.length) (hOffP4 : p + pos4 = p + BitVec.ofNat 64 (posN + 4))
    (hDm4 : m.inter ro.mem = ∅ → m4.inter ro.mem = ∅)
    (hBr0 : BytesReadableDisj ro R m p bs)
    (hm4 : (F0 ⋆ extFlagsMem flagsPtr a0 a1 a2 a3 a4 a5 ⋆ R) m4)
    (hErr : (el < 3 ∨ 1 + (bs.getD (posN + 4) 0).toNat ≠ el ∨ (el - 1) % 2 ≠ 0) →
      ∃ m', (Eq m' ⋆ region pSeen 64) m4 ∧ Q (-50#32, ()) m')
    (hDone : ¬ (el < 3 ∨ 1 + (bs.getD (posN + 4) 0).toNat ≠ el ∨ (el - 1) % 2 ≠ 0) →
      let a0' := (a0 ||| 1#8) |||
        (if chpHasU16Pure ((bs.drop (posN + 4 + 1)).take (el - 1)) 0x0304#16 then 2#8 else 0#8)
      ∀ m5, (m.inter ro.mem = ∅ → m5.inter ro.mem = ∅) →
        (F0 ⋆ extFlagsMem flagsPtr a0' a1 a2 a3 a4 a5 ⋆ R) m5 → Js.fst () m5) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pSeen 64) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region pSeen 64) m_out)
      (extB002b p flagsPtr done el64 pos4 Js) m4 := by
  have hBr4 : BytesReadable ro m4 p bs := ext_br_of_disj (by fperm hm4) hDm4 hBr0
  have hByte64 : (BitVec.setWidth 64 (bs.getD (posN + 4) 0).toBitVec).toNat =
      (bs.getD (posN + 4) 0).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans
      (bs.getD (posN + 4) 0).toBitVec.isLt (by decide))]; rfl
  dsimp only [extB002b]
  by_cases hBad1 : el < 3 ∨ 1 + (bs.getD (posN + 4) 0).toNat ≠ el ∨ (el - 1) % 2 ≠ 0
  · have hErr50 := hErr hBad1
    fsteps_straight
    refine join_group_ext (as := []) (fun _ m' => m' = m4)
      (fun _ _ m' hm' => by subst hm'; sym => fsteps_nogrp; tactic => exact hErr50)
      (fun JsE hJE => by
        by_cases hel3 : el < 3
        · fsteps_straight
          refine step_jnz_true_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, hel64, show (3 : BitVec 64).toNat = 3 from rfl]
            exact decide_eq_true hel3) (hJE () m4 rfl)
        · fsteps_straight
          refine step_jnz_false_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, hel64, show (3 : BitVec 64).toNat = 3 from rfl]
            exact decide_eq_false hel3) ?_
          fsteps_straight
          refine ⟨(bs.getD (posN + 4) 0).toBitVec, by
            dsimp only [lift2, Arg.val]; rw [hOffP4]
            exact load_byte_getD_ext (off := posN + 4) (by omega) hbsMax hBr4, ?_⟩
          by_cases hlen1 : 1 + (bs.getD (posN + 4) 0).toNat ≠ el
          · fsteps_straight
            refine step_jnz_true_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              exact decide_eq_true (fun heq => hlen1 (by
                have h1 := congrArg BitVec.toNat heq
                rw [BitVec.toNat_add, hByte64, hel64, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by have := (bs.getD (posN + 4) 0).toBitVec.isLt; omega)] at h1
                exact h1))) (hJE () m4 rfl)
          · have heq1 : 1 + (bs.getD (posN + 4) 0).toNat = el := Classical.not_not.mp hlen1
            have hodd1 : (el - 1) % 2 ≠ 0 := by rcases hBad1 with h1 | h2 | h3 <;> omega
            fsteps_straight
            refine step_jnz_false_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              have hEq : (1 : BitVec 64) + BitVec.setWidth 64 (bs.getD (posN + 4) 0).toBitVec =
                  el64 := BitVec.eq_of_toNat_eq (by
                rw [BitVec.toNat_add, hByte64, hel64, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]; exact heq1)
              rw [hEq]; exact decide_eq_false (by simp)) ?_
            fsteps_straight
            refine step_jnz_true_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              rw [show (1 : BitVec 64) = 1#64 from rfl]
              refine decide_eq_true ((bv64_and1_ne0_iff _).mpr ?_)
              rw [BitVec.toNat_sub, hel64, show (1#64 : BitVec 64).toNat = 1 from rfl,
                show (2 ^ 64 - 1 + el) % 2 ^ 64 = el - 1 by omega]; exact hodd1) (hJE () m4 rfl))
  · have hel3 : ¬ el < 3 := fun h => hBad1 (Or.inl h)
    have heq1 : 1 + (bs.getD (posN + 4) 0).toNat = el :=
      Classical.not_not.mp fun h => hBad1 (Or.inr (Or.inl h))
    have heven1 : (el - 1) % 2 = 0 := Classical.not_not.mp fun h => hBad1 (Or.inr (Or.inr h))
    have hD := hDone hBad1
    fsteps_straight
    refine join_group_ext (as := []) (fun _ _ => False) (fun _ _ _ h => False.elim h)
      (fun _ _ => ?_)
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
      rw [BitVec.ult, hel64, show (3 : BitVec 64).toNat = 3 from rfl]
      exact decide_eq_false hel3) ?_
    fsteps_straight
    refine ⟨(bs.getD (posN + 4) 0).toBitVec, by
      dsimp only [lift2, Arg.val]; rw [hOffP4]
      exact load_byte_getD_ext (off := posN + 4) (by omega) hbsMax hBr4, ?_⟩
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
      have hEq : (1 : BitVec 64) + BitVec.setWidth 64 (bs.getD (posN + 4) 0).toBitVec = el64 :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, hByte64, hel64, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; exact heq1)
      rw [hEq]; exact decide_eq_false (by simp)) ?_
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
      have hEv : ((el64 - 1#64) &&& 1#64) = 0#64 := Classical.not_not.mp fun hne => by
        have h1 := (bv64_and1_ne0_iff _).mp hne
        rw [BitVec.toNat_sub, hel64, show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (2 ^ 64 - 1 + el) % 2 ^ 64 = el - 1 by omega] at h1; exact h1 heven1
      rw [show (1 : BitVec 64) = 1#64 from rfl, hEv]; rfl) ?_
    fsteps_straight
    refine ⟨a0, by
      dsimp only [lift2, Arg.val]
      rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl, BitVec.add_zero]
      exact loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8) (a := flagsPtr)
        (v := a0) (by decide) (by dsimp only [extFlagsMem] at hm4; fperm hm4)), ?_⟩
    fsteps_straight
    refine ext_store_cell_ro (a0 := flagsPtr) (vOld := a0) (vNew := a0 ||| 1#8)
      (by dsimp only [lift2, Arg.val]; simp)
      (by dsimp only [lift2, Arg.val]
          rw [show (1 : BitVec 32) = BitVec.setWidth 32 1#8 from rfl, bv8_or_zext32])
      (by dsimp only [extFlagsMem] at hm4; fperm hm4) fun m5 hDm5S hm5 => ?_
    have hDm5 : m.inter ro.mem = ∅ → m5.inter ro.mem = ∅ := fun h => hDm5S (hDm4 h)
    have hBr5 : BytesReadable ro m5 p bs := ext_br_of_disj (by fperm hm5) hDm5 hBr0
    fsteps_straight
    refine unwrap_noop_join_ext fun _ hJ0 => ?_
    fsteps_straight
    refine step_has_u16_ext hHas (off := posN + 4 + 1) (len := el - 1) (needle := 0x0304#16)
      (by dsimp only [lift2, Arg.val]; rw [hOffP4, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (1 : BitVec 64).toNat = 1 from rfl]; omega)
      (by dsimp only [lift2, Arg.val]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, hel64, BitVec.toNat_ofNat,
            show (1 : BitVec 64).toNat = 1 from rfl]; omega)
      rfl (by omega) hbsMax heven1 hBr5 ?_
    by_cases hHasT : chpHasU16Pure ((bs.drop (posN + 4 + 1)).take (el - 1)) 0x0304#16 = true
    · rw [hHasT] at hD ⊢; simp only [↓reduceIte] at hD
      fsteps_straight
      refine step_jnz_true_ext (by decide) ?_
      fsteps_straight
      refine ⟨a0 ||| 1#8, by
        dsimp only [lift2, Arg.val]
        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl, BitVec.add_zero]
        exact loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8) (a := flagsPtr)
          (v := a0 ||| 1#8) (by decide) (by fperm hm5)), ?_⟩
      fsteps_straight
      refine ext_store_cell_ro (a0 := flagsPtr) (vOld := a0 ||| 1#8) (vNew := (a0 ||| 1#8) ||| 2#8)
        (by dsimp only [lift2, Arg.val]; simp)
        (by dsimp only [lift2, Arg.val]
            rw [show (2 : BitVec 32) = BitVec.setWidth 32 2#8 from rfl, bv8_or_zext32])
        (by fperm hm5) fun m6 hDm6S hm6 => ?_
      fsteps_straight
      exact hJ0 m6 (hD m6 (fun h => hDm6S (hDm5 h)) (by dsimp only [extFlagsMem]; fperm hm6))
    · have hHasF : chpHasU16Pure ((bs.drop (posN + 4 + 1)).take (el - 1)) 0x0304#16 = false :=
        Bool.eq_false_iff.mpr hHasT
      rw [hHasF] at hD ⊢; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero] at hD
      fsteps_straight
      refine step_jnz_false_ext (by decide) ?_
      fsteps_straight
      exact hJ0 m5 (hD m5 hDm5 (by dsimp only [extFlagsMem]; fperm hm5))

private theorem ext_branch_000a_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "chp_u16" (chpU16Spec ro))
    (hHas : Γ.Has "chp_has_u16" (chpHasU16Spec ro))
    (p flagsPtr pSeen el64 pos4 : BitVec 64) (bs : List UInt8)
    (posN el : Nat) (a0 a1 a2 a3 a4 a5 : BitVec 8)
    (R F0 : Mem 64 → Prop) (m m4 : Mem 64)
    (Q : Post [i32]) (X : XPost) (done : Cont [i32]) (Js : Tup Cont [[]])
    (hd : ∀ res m_out, (∃ m', (Eq m' ⋆ region pSeen 64) m_out ∧ Q res m') → done res m_out)
    (hbsMax : bs.length < 2 ^ 64) (hel64 : el64.toNat = el) (helLt : el < 65536)
    (hfit : posN + 4 + el ≤ bs.length) (hOffP4 : p + pos4 = p + BitVec.ofNat 64 (posN + 4))
    (hOff2 : p + pos4 + (2 : BitVec 64) = p + BitVec.ofNat 64 (posN + 4 + 2))
    (hDm4 : m.inter ro.mem = ∅ → m4.inter ro.mem = ∅)
    (hBr0 : BytesReadableDisj ro R m p bs)
    (hm4 : (F0 ⋆ extFlagsMem flagsPtr a0 a1 a2 a3 a4 a5 ⋆ R) m4)
    (hErr : (el < 4 ∨ 2 + (beU16 bs (posN + 4)).toNat ≠ el ∨ (el - 2) % 2 ≠ 0) →
      ∃ m', (Eq m' ⋆ region pSeen 64) m4 ∧ Q (-50#32, ()) m')
    (hDone : ¬ (el < 4 ∨ 2 + (beU16 bs (posN + 4)).toNat ≠ el ∨ (el - 2) % 2 ≠ 0) →
      let g1 := a1 ||| 1#8
      let g2 := if chpHasU16Pure ((bs.drop (posN + 4 + 2)).take (el - 2)) 0x001d#16
        then g1 ||| 2#8 else g1
      let a1' := if chpHasU16Pure ((bs.drop (posN + 4 + 2)).take (el - 2)) 0x0017#16
        then g2 ||| 4#8 else g2
      ∀ m5, (m.inter ro.mem = ∅ → m5.inter ro.mem = ∅) →
        (F0 ⋆ extFlagsMem flagsPtr a0 a1' a2 a3 a4 a5 ⋆ R) m5 → Js.fst () m5) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pSeen 64) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region pSeen 64) m_out)
      (extB000a p flagsPtr done el64 pos4 Js) m4 := by
  have hBr4 : BytesReadable ro m4 p bs := ext_br_of_disj (by fperm hm4) hDm4 hBr0
  dsimp only [extB000a]
  by_cases hBad2 : el < 4 ∨ 2 + (beU16 bs (posN + 4)).toNat ≠ el ∨ (el - 2) % 2 ≠ 0
  · have hErr50 := hErr hBad2
    fsteps_straight
    refine join_group_ext (as := []) (fun _ m' => m' = m4)
      (fun _ _ m' hm' => by subst hm'; sym => fsteps_nogrp; tactic => exact hErr50)
      (fun JsE hJE => by
        by_cases hel4 : el < 4
        · fsteps_straight
          refine step_jnz_true_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, hel64, show (4 : BitVec 64).toNat = 4 from rfl]
            exact decide_eq_true hel4) (hJE () m4 rfl)
        · fsteps_straight
          refine step_jnz_false_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, hel64, show (4 : BitVec 64).toNat = 4 from rfl]
            exact decide_eq_false hel4) ?_
          fsteps_straight
          refine step_u16_ext hU16 (off := posN + 4)
            (by dsimp only [lift2, Arg.val]; exact hOffP4) (by omega) hbsMax hBr4 ?_
          by_cases hlen2 : 2 + (beU16 bs (posN + 4)).toNat ≠ el
          · fsteps_straight
            refine step_jnz_true_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              exact decide_eq_true (fun heq => hlen2 (by
                have h1 := congrArg BitVec.toNat heq
                rw [BitVec.toNat_add, BitVec.toNat_setWidth, hel64,
                  show (2 : BitVec 64).toNat = 2 from rfl,
                  Nat.mod_eq_of_lt (Nat.lt_trans (beU16 bs (posN + 4)).isLt (by decide)),
                  Nat.mod_eq_of_lt (by have := (beU16 bs (posN + 4)).isLt; omega)] at h1
                exact h1))) (hJE () m4 rfl)
          · have heq2 : 2 + (beU16 bs (posN + 4)).toNat = el := Classical.not_not.mp hlen2
            have hodd2 : (el - 2) % 2 ≠ 0 := by rcases hBad2 with h1 | h2 | h3 <;> omega
            fsteps_straight
            refine step_jnz_false_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              have hEq : (2 : BitVec 64) + BitVec.setWidth 64 (beU16 bs (posN + 4)) = el64 :=
                BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_add, BitVec.toNat_setWidth, hel64,
                    show (2 : BitVec 64).toNat = 2 from rfl,
                    Nat.mod_eq_of_lt (Nat.lt_trans (beU16 bs (posN + 4)).isLt (by decide)),
                    Nat.mod_eq_of_lt (by omega)]; exact heq2)
              rw [hEq]; exact decide_eq_false (by simp)) ?_
            fsteps_straight
            refine step_jnz_true_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              rw [show (2 : BitVec 64) = 2#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl]
              refine decide_eq_true ((bv64_and1_ne0_iff _).mpr ?_)
              rw [BitVec.toNat_sub, hel64, show (2#64 : BitVec 64).toNat = 2 from rfl,
                show (2 ^ 64 - 2 + el) % 2 ^ 64 = el - 2 by omega]; exact hodd2) (hJE () m4 rfl))
  · have hel4 : ¬ el < 4 := fun h => hBad2 (Or.inl h)
    have heq2 : 2 + (beU16 bs (posN + 4)).toNat = el :=
      Classical.not_not.mp fun h => hBad2 (Or.inr (Or.inl h))
    have heven2 : (el - 2) % 2 = 0 := Classical.not_not.mp fun h => hBad2 (Or.inr (Or.inr h))
    have hD := hDone hBad2
    fsteps_straight
    refine join_group_ext (as := []) (fun _ _ => False) (fun _ _ _ h => False.elim h)
      (fun _ _ => ?_)
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
      rw [BitVec.ult, hel64, show (4 : BitVec 64).toNat = 4 from rfl]
      exact decide_eq_false hel4) ?_
    fsteps_straight
    refine step_u16_ext hU16 (off := posN + 4)
      (by dsimp only [lift2, Arg.val]; exact hOffP4) (by omega) hbsMax hBr4 ?_
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
      have hEq : (2 : BitVec 64) + BitVec.setWidth 64 (beU16 bs (posN + 4)) = el64 :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, BitVec.toNat_setWidth, hel64,
            show (2 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_trans (beU16 bs (posN + 4)).isLt (by decide)),
            Nat.mod_eq_of_lt (by omega)]; exact heq2)
      rw [hEq]; exact decide_eq_false (by simp)) ?_
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
      have hEv : ((el64 - 2#64) &&& 1#64) = 0#64 := Classical.not_not.mp fun hne => by
        have h1 := (bv64_and1_ne0_iff _).mp hne
        rw [BitVec.toNat_sub, hel64, show (2#64 : BitVec 64).toNat = 2 from rfl,
          show (2 ^ 64 - 2 + el) % 2 ^ 64 = el - 2 by omega] at h1; exact h1 heven2
      rw [show (2 : BitVec 64) = 2#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl, hEv]; rfl) ?_
    fsteps_straight
    refine ⟨a1, by
      dsimp only [lift2, Arg.val]; rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from rfl]
      exact loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
        (a := flagsPtr + 1#64) (v := a1) (by decide)
        (by dsimp only [extFlagsMem] at hm4; fperm hm4)), ?_⟩
    fsteps_straight
    refine ext_store_cell_ro (a0 := flagsPtr + 1#64) (vOld := a1) (vNew := a1 ||| 1#8)
      (by dsimp only [lift2, Arg.val]; rfl)
      (by dsimp only [lift2, Arg.val]
          rw [show (1 : BitVec 32) = BitVec.setWidth 32 1#8 from rfl, bv8_or_zext32])
      (by dsimp only [extFlagsMem] at hm4; fperm hm4) fun m5 hDm5S hm5 => ?_
    have hDm5 : m.inter ro.mem = ∅ → m5.inter ro.mem = ∅ := fun h => hDm5S (hDm4 h)
    have hBr5 : BytesReadable ro m5 p bs := ext_br_of_disj (by fperm hm5) hDm5 hBr0
    have hLen2Bv : el64 - (2 : BitVec 64) = BitVec.ofNat 64 (el - 2) := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_sub, hel64, BitVec.toNat_ofNat,
        show (2 : BitVec 64).toNat = 2 from rfl]; omega)
    let g1 := a1 ||| 1#8
    let g2 := if chpHasU16Pure ((bs.drop (posN + 4 + 2)).take (el - 2)) 0x001d#16
      then g1 ||| 2#8 else g1
    fsteps_straight
    refine join_group_ext (as := []) (fun () m6 =>
      (m.inter ro.mem = ∅ → m6.inter ro.mem = ∅) ∧
      (F0 ⋆ extFlagsMem flagsPtr a0 g2 a2 a3 a4 a5 ⋆ R) m6) ?_ (fun Js1d hJ1d => by
      fsteps_straight
      refine step_has_u16_ext hHas (off := posN + 4 + 2) (len := el - 2) (needle := 0x001d#16)
        (by dsimp only [lift2, Arg.val]; exact hOff2)
        (by dsimp only [lift2, Arg.val]; exact hLen2Bv) rfl (by omega) hbsMax heven2 hBr5 ?_
      by_cases h1d : chpHasU16Pure ((bs.drop (posN + 4 + 2)).take (el - 2)) 0x001d#16 = true
      · rw [h1d]; fsteps_straight
        refine step_jnz_true_ext (by decide) ?_
        fsteps_straight
        refine ⟨g1, by
          dsimp only [lift2, Arg.val]
          rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from rfl]
          exact loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
            (a := flagsPtr + 1#64) (v := g1) (by decide) (by fperm hm5)), ?_⟩
        fsteps_straight
        refine ext_store_cell_ro (a0 := flagsPtr + 1#64) (vOld := g1) (vNew := g1 ||| 2#8)
          (by dsimp only [lift2, Arg.val]; rfl)
          (by dsimp only [lift2, Arg.val]
              rw [show (2 : BitVec 32) = BitVec.setWidth 32 2#8 from rfl, bv8_or_zext32])
          (by fperm hm5) fun m6 hDm6S hm6 => ?_
        fsteps_straight
        exact hJ1d () m6 ⟨fun h => hDm6S (hDm5 h), by
          dsimp only [g2, extFlagsMem]; rw [ite_eq_left h1d]; fperm hm6⟩
      · have h1dF : chpHasU16Pure ((bs.drop (posN + 4 + 2)).take (el - 2)) 0x001d#16 = false :=
          Bool.eq_false_iff.mpr h1d
        rw [h1dF]; fsteps_straight
        refine step_jnz_false_ext (by decide) ?_
        fsteps_straight
        exact hJ1d () m5 ⟨hDm5, by dsimp only [g2, extFlagsMem]; rw [ite_eq_right h1d]; fperm hm5⟩)
    rintro _ ⟨⟩ m6 ⟨hDm6, hm6⟩
    have hBr6 : BytesReadable ro m6 p bs := ext_br_of_disj (by fperm hm6) hDm6 hBr0
    fsteps_straight
    refine unwrap_noop_join_ext fun _ hJ17 => ?_
    fsteps_straight
    refine step_has_u16_ext hHas (off := posN + 4 + 2) (len := el - 2) (needle := 0x0017#16)
      (by dsimp only [lift2, Arg.val]; exact hOff2)
      (by dsimp only [lift2, Arg.val]; exact hLen2Bv) rfl (by omega) hbsMax heven2 hBr6 ?_
    by_cases h17 : chpHasU16Pure ((bs.drop (posN + 4 + 2)).take (el - 2)) 0x0017#16 = true
    · rw [h17] at hD ⊢; simp only [↓reduceIte] at hD
      fsteps_straight
      refine step_jnz_true_ext (by decide) ?_
      fsteps_straight
      refine ⟨g2, by
        dsimp only [lift2, Arg.val]
        rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from rfl]
        exact loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
          (a := flagsPtr + 1#64) (v := g2) (by decide)
          (by dsimp only [extFlagsMem] at hm6; fperm hm6)), ?_⟩
      fsteps_straight
      refine ext_store_cell_ro (a0 := flagsPtr + 1#64) (vOld := g2) (vNew := g2 ||| 4#8)
        (by dsimp only [lift2, Arg.val]; rfl)
        (by dsimp only [lift2, Arg.val]
            rw [show (4 : BitVec 32) = BitVec.setWidth 32 4#8 from rfl, bv8_or_zext32])
        (by dsimp only [extFlagsMem] at hm6; fperm hm6) fun m7 hDm7S hm7 => ?_
      fsteps_straight
      exact hJ17 m7 (hD m7 (fun h => hDm7S (hDm6 h)) (by dsimp only [extFlagsMem]; fperm hm7))
    · have h17F : chpHasU16Pure ((bs.drop (posN + 4 + 2)).take (el - 2)) 0x0017#16 = false :=
        Bool.eq_false_iff.mpr h17
      rw [h17F] at hD ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hD
      fsteps_straight
      refine step_jnz_false_ext (by decide) ?_
      fsteps_straight
      exact hJ17 m6 (hD m6 hDm6 hm6)

private theorem ext_branch_000d_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "chp_u16" (chpU16Spec ro))
    (hHas : Γ.Has "chp_has_u16" (chpHasU16Spec ro))
    (p flagsPtr pSeen el64 pos4 : BitVec 64) (bs : List UInt8)
    (posN el : Nat) (a0 a1 a2 a3 a4 a5 : BitVec 8)
    (R F0 : Mem 64 → Prop) (m m4 : Mem 64)
    (Q : Post [i32]) (X : XPost) (done : Cont [i32]) (Js : Tup Cont [[]])
    (hd : ∀ res m_out, (∃ m', (Eq m' ⋆ region pSeen 64) m_out ∧ Q res m') → done res m_out)
    (hbsMax : bs.length < 2 ^ 64) (hel64 : el64.toNat = el) (helLt : el < 65536)
    (hfit : posN + 4 + el ≤ bs.length) (hOffP4 : p + pos4 = p + BitVec.ofNat 64 (posN + 4))
    (hOff2 : p + pos4 + (2 : BitVec 64) = p + BitVec.ofNat 64 (posN + 4 + 2))
    (hDm4 : m.inter ro.mem = ∅ → m4.inter ro.mem = ∅)
    (hBr0 : BytesReadableDisj ro R m p bs)
    (hm4 : (F0 ⋆ extFlagsMem flagsPtr a0 a1 a2 a3 a4 a5 ⋆ R) m4)
    (hErr : (el < 4 ∨ 2 + (beU16 bs (posN + 4)).toNat ≠ el ∨ (el - 2) % 2 ≠ 0) →
      ∃ m', (Eq m' ⋆ region pSeen 64) m4 ∧ Q (-50#32, ()) m')
    (hDone : ¬ (el < 4 ∨ 2 + (beU16 bs (posN + 4)).toNat ≠ el ∨ (el - 2) % 2 ≠ 0) →
      let a2' := (a2 ||| 1#8) |||
        (if chpHasU16Pure ((bs.drop (posN + 4 + 2)).take (el - 2)) 0x0807#16 then 2#8 else 0#8)
      ∀ m5, (m.inter ro.mem = ∅ → m5.inter ro.mem = ∅) →
        (F0 ⋆ extFlagsMem flagsPtr a0 a1 a2' a3 a4 a5 ⋆ R) m5 → Js.fst () m5) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pSeen 64) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region pSeen 64) m_out)
      (extB000d p flagsPtr done el64 pos4 Js) m4 := by
  have hBr4 : BytesReadable ro m4 p bs := ext_br_of_disj (by fperm hm4) hDm4 hBr0
  dsimp only [extB000d]
  by_cases hBad3 : el < 4 ∨ 2 + (beU16 bs (posN + 4)).toNat ≠ el ∨ (el - 2) % 2 ≠ 0
  · have hErr50 := hErr hBad3
    fsteps_straight
    refine join_group_ext (as := []) (fun _ m' => m' = m4)
      (fun _ _ m' hm' => by subst hm'; sym => fsteps_nogrp; tactic => exact hErr50)
      (fun JsE hJE => by
        by_cases hel4 : el < 4
        · fsteps_straight
          refine step_jnz_true_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, hel64, show (4 : BitVec 64).toNat = 4 from rfl]
            exact decide_eq_true hel4) (hJE () m4 rfl)
        · fsteps_straight
          refine step_jnz_false_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, hel64, show (4 : BitVec 64).toNat = 4 from rfl]
            exact decide_eq_false hel4) ?_
          fsteps_straight
          refine step_u16_ext hU16 (off := posN + 4)
            (by dsimp only [lift2, Arg.val]; exact hOffP4) (by omega) hbsMax hBr4 ?_
          by_cases hlen3 : 2 + (beU16 bs (posN + 4)).toNat ≠ el
          · fsteps_straight
            refine step_jnz_true_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              exact decide_eq_true (fun heq => hlen3 (by
                have h1 := congrArg BitVec.toNat heq
                rw [BitVec.toNat_add, BitVec.toNat_setWidth, hel64,
                  show (2 : BitVec 64).toNat = 2 from rfl,
                  Nat.mod_eq_of_lt (Nat.lt_trans (beU16 bs (posN + 4)).isLt (by decide)),
                  Nat.mod_eq_of_lt (by have := (beU16 bs (posN + 4)).isLt; omega)] at h1
                exact h1))) (hJE () m4 rfl)
          · have heq3 : 2 + (beU16 bs (posN + 4)).toNat = el := Classical.not_not.mp hlen3
            have hodd3 : (el - 2) % 2 ≠ 0 := by rcases hBad3 with h1 | h2 | h3 <;> omega
            fsteps_straight
            refine step_jnz_false_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              have hEq : (2 : BitVec 64) + BitVec.setWidth 64 (beU16 bs (posN + 4)) = el64 :=
                BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_add, BitVec.toNat_setWidth, hel64,
                    show (2 : BitVec 64).toNat = 2 from rfl,
                    Nat.mod_eq_of_lt (Nat.lt_trans (beU16 bs (posN + 4)).isLt (by decide)),
                    Nat.mod_eq_of_lt (by omega)]; exact heq3)
              rw [hEq]; exact decide_eq_false (by simp)) ?_
            fsteps_straight
            refine step_jnz_true_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              rw [show (2 : BitVec 64) = 2#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl]
              refine decide_eq_true ((bv64_and1_ne0_iff _).mpr ?_)
              rw [BitVec.toNat_sub, hel64, show (2#64 : BitVec 64).toNat = 2 from rfl,
                show (2 ^ 64 - 2 + el) % 2 ^ 64 = el - 2 by omega]; exact hodd3) (hJE () m4 rfl))
  · have hel4 : ¬ el < 4 := fun h => hBad3 (Or.inl h)
    have heq3 : 2 + (beU16 bs (posN + 4)).toNat = el :=
      Classical.not_not.mp fun h => hBad3 (Or.inr (Or.inl h))
    have heven3 : (el - 2) % 2 = 0 := Classical.not_not.mp fun h => hBad3 (Or.inr (Or.inr h))
    have hD := hDone hBad3
    fsteps_straight
    refine join_group_ext (as := []) (fun _ _ => False) (fun _ _ _ h => False.elim h)
      (fun _ _ => ?_)
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
      rw [BitVec.ult, hel64, show (4 : BitVec 64).toNat = 4 from rfl]
      exact decide_eq_false hel4) ?_
    fsteps_straight
    refine step_u16_ext hU16 (off := posN + 4)
      (by dsimp only [lift2, Arg.val]; exact hOffP4) (by omega) hbsMax hBr4 ?_
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
      have hEq : (2 : BitVec 64) + BitVec.setWidth 64 (beU16 bs (posN + 4)) = el64 :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, BitVec.toNat_setWidth, hel64,
            show (2 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_trans (beU16 bs (posN + 4)).isLt (by decide)),
            Nat.mod_eq_of_lt (by omega)]; exact heq3)
      rw [hEq]; exact decide_eq_false (by simp)) ?_
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
      have hEv : ((el64 - 2#64) &&& 1#64) = 0#64 := Classical.not_not.mp fun hne => by
        have h1 := (bv64_and1_ne0_iff _).mp hne
        rw [BitVec.toNat_sub, hel64, show (2#64 : BitVec 64).toNat = 2 from rfl,
          show (2 ^ 64 - 2 + el) % 2 ^ 64 = el - 2 by omega] at h1; exact h1 heven3
      rw [show (2 : BitVec 64) = 2#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl, hEv]; rfl) ?_
    fsteps_straight
    refine ⟨a2, by
      dsimp only [lift2, Arg.val]; rw [show BitVec.signExtend 64 (2 : BitVec 32) = 2#64 from rfl]
      exact loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
        (a := flagsPtr + 2#64) (v := a2) (by decide)
        (by dsimp only [extFlagsMem] at hm4; fperm hm4)), ?_⟩
    fsteps_straight
    refine ext_store_cell_ro (a0 := flagsPtr + 2#64) (vOld := a2) (vNew := a2 ||| 1#8)
      (by dsimp only [lift2, Arg.val]; rfl)
      (by dsimp only [lift2, Arg.val]
          rw [show (1 : BitVec 32) = BitVec.setWidth 32 1#8 from rfl, bv8_or_zext32])
      (by dsimp only [extFlagsMem] at hm4; fperm hm4) fun m5 hDm5S hm5 => ?_
    have hDm5 : m.inter ro.mem = ∅ → m5.inter ro.mem = ∅ := fun h => hDm5S (hDm4 h)
    have hBr5 : BytesReadable ro m5 p bs := ext_br_of_disj (by fperm hm5) hDm5 hBr0
    fsteps_straight
    refine unwrap_noop_join_ext fun _ hJ08 => ?_
    fsteps_straight
    refine step_has_u16_ext hHas (off := posN + 4 + 2) (len := el - 2) (needle := 0x0807#16)
      (by dsimp only [lift2, Arg.val]; exact hOff2)
      (by dsimp only [lift2, Arg.val]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, hel64, BitVec.toNat_ofNat,
            show (2 : BitVec 64).toNat = 2 from rfl]; omega)
      rfl (by omega) hbsMax heven3 hBr5 ?_
    by_cases hHasT : chpHasU16Pure ((bs.drop (posN + 4 + 2)).take (el - 2)) 0x0807#16 = true
    · rw [hHasT] at hD ⊢; simp only [↓reduceIte] at hD
      fsteps_straight
      refine step_jnz_true_ext (by decide) ?_
      fsteps_straight
      refine ⟨a2 ||| 1#8, by
        dsimp only [lift2, Arg.val]
        rw [show BitVec.signExtend 64 (2 : BitVec 32) = 2#64 from rfl]
        exact loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
          (a := flagsPtr + 2#64) (v := a2 ||| 1#8) (by decide) (by fperm hm5)), ?_⟩
      fsteps_straight
      refine ext_store_cell_ro (a0 := flagsPtr + 2#64) (vOld := a2 ||| 1#8)
        (vNew := (a2 ||| 1#8) ||| 2#8)
        (by dsimp only [lift2, Arg.val]; rfl)
        (by dsimp only [lift2, Arg.val]
            rw [show (2 : BitVec 32) = BitVec.setWidth 32 2#8 from rfl, bv8_or_zext32])
        (by fperm hm5) fun m6 hDm6S hm6 => ?_
      fsteps_straight
      exact hJ08 m6 (hD m6 (fun h => hDm6S (hDm5 h)) (by dsimp only [extFlagsMem]; fperm hm6))
    · have hHasF : chpHasU16Pure ((bs.drop (posN + 4 + 2)).take (el - 2)) 0x0807#16 = false :=
        Bool.eq_false_iff.mpr hHasT
      rw [hHasF] at hD ⊢; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero] at hD
      fsteps_straight
      refine step_jnz_false_ext (by decide) ?_
      fsteps_straight
      exact hJ08 m5 (hD m5 hDm5 (by dsimp only [extFlagsMem]; fperm hm5))

private theorem ext_branch_0033_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "chp_u16" (chpU16Spec ro))
    (hKs : Γ.Has "chp_find_ks" (chpFindKsSpec ro))
    (p outX outP flagsPtr pSeen el64 pos4 : BitVec 64) (bs : List UInt8)
    (posN el fuelRem : Nat) (seen' : List (BitVec 16)) (seenArr' : List (BitVec 16))
    (f0 f1 f2 f3 a0 a1 a2 a3 a4 a5 : BitVec 8)
    (ox op : Option (List UInt8)) (R : Mem 64 → Prop) (m m4 : Mem 64)
    (Q : Post [i32]) (X : XPost) (done : Cont [i32]) (Js : Tup Cont [[]])
    (hd : ∀ res m_out, (∃ m', (Eq m' ⋆ region pSeen 64) m_out ∧ Q res m') → done res m_out)
    (hbsMax : bs.length < 2 ^ 64) (hel64 : el64.toNat = el) (helLt : el < 65536)
    (hfit : posN + 4 + el ≤ bs.length) (hOffP4 : p + pos4 = p + BitVec.ofNat 64 (posN + 4))
    (hOff2 : p + pos4 + (2 : BitVec 64) = p + BitVec.ofNat 64 (posN + 4 + 2))
    (hDm4 : m.inter ro.mem = ∅ → m4.inter ro.mem = ∅)
    (hBr0 : BytesReadableDisj ro R m p bs)
    (hoxL : ∀ x, ox = some x → x.length = 32) (hopL : ∀ p2, op = some p2 → p2.length = 65)
    (hPureEq : chpParseExtsPure bs f0 f1 f2 f3 =
      if el < 2 || 2 + (beU16 bs (posN + 4)).toNat != el then .err (-50#32)
      else match chpFindKsPure ((bs.drop (posN + 4 + 2)).take (el - 2)) with
        | .err e => .err e
        | .ok ox' op' =>
          chpParseExtsGo bs fuelRem (posN + 4 + el) seen' a0 a1 a2 1#8
            (match ox' with | some x => some x | none => ox)
            (match op' with | some p2 => some p2 | none => op))
    (hm4 : (extSlot outX 32 (match chpParseExtsPure bs f0 f1 f2 f3 with
              | .ok _ _ _ _ _ _ => true | .err _ => false)
            (match chpParseExtsPure bs f0 f1 f2 f3 with | .ok _ _ _ _ ox _ => ox | .err _ => none)
            ox ⋆
            extSlot outP 65 (match chpParseExtsPure bs f0 f1 f2 f3 with
              | .ok _ _ _ _ _ _ => true | .err _ => false)
            (match chpParseExtsPure bs f0 f1 f2 f3 with | .ok _ _ _ _ _ op => op | .err _ => none)
            op ⋆ extFlagsMem flagsPtr a0 a1 a2 a3 a4 a5 ⋆ array (t := i16) pSeen seenArr' ⋆ R) m4)
    (hExitErr : ∀ code b3 b4 b5 ml, chpParseExtsPure bs f0 f1 f2 f3 = .err code →
      (extSlot outX 32 (match chpParseExtsPure bs f0 f1 f2 f3 with
          | .ok _ _ _ _ _ _ => true | .err _ => false)
        (match chpParseExtsPure bs f0 f1 f2 f3 with | .ok _ _ _ _ ox _ => ox | .err _ => none) ox ⋆
       extSlot outP 65 (match chpParseExtsPure bs f0 f1 f2 f3 with
          | .ok _ _ _ _ _ _ => true | .err _ => false)
        (match chpParseExtsPure bs f0 f1 f2 f3 with | .ok _ _ _ _ _ op => op | .err _ => none) op ⋆
       extFlagsMem flagsPtr a0 a1 a2 b3 b4 b5 ⋆ array (t := i16) pSeen seenArr' ⋆ R) ml →
      ∃ m', (Eq m' ⋆ region pSeen 64) ml ∧ Q (code, ()) m')
    (hDone : ∀ ox' op' m6,
      chpFindKsPure ((bs.drop (posN + 4 + 2)).take (el - 2)) = .ok ox' op' →
      chpParseExtsGo bs fuelRem (posN + 4 + el) seen' a0 a1 a2 1#8
        (extOptUpd ox' ox) (extOptUpd op' op) = chpParseExtsPure bs f0 f1 f2 f3 →
      (m.inter ro.mem = ∅ → m6.inter ro.mem = ∅) →
      (∀ x, extOptUpd ox' ox = some x → x.length = 32) →
      (∀ p2, extOptUpd op' op = some p2 → p2.length = 65) →
      (extSlot outX 32 (match chpParseExtsPure bs f0 f1 f2 f3 with
          | .ok _ _ _ _ _ _ => true | .err _ => false)
        (match chpParseExtsPure bs f0 f1 f2 f3 with | .ok _ _ _ _ ox _ => ox | .err _ => none)
        (extOptUpd ox' ox) ⋆
       extSlot outP 65 (match chpParseExtsPure bs f0 f1 f2 f3 with
          | .ok _ _ _ _ _ _ => true | .err _ => false)
        (match chpParseExtsPure bs f0 f1 f2 f3 with | .ok _ _ _ _ _ op => op | .err _ => none)
        (extOptUpd op' op) ⋆
       extFlagsMem flagsPtr a0 a1 a2 1#8 (if ox'.isSome then 1#8 else a4)
         (if op'.isSome then 1#8 else a5) ⋆ array (t := i16) pSeen seenArr' ⋆ R) m6 →
      Js.fst () m6) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pSeen 64) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region pSeen 64) m_out)
      (extB0033 p outX outP flagsPtr done el64 pos4 Js) m4 := by
  let isOk : Bool := match chpParseExtsPure bs f0 f1 f2 f3 with
    | .ok _ _ _ _ _ _ => true | .err _ => false
  let oxFin := match chpParseExtsPure bs f0 f1 f2 f3 with
    | .ok _ _ _ _ ox _ => ox | .err _ => none
  let opFin := match chpParseExtsPure bs f0 f1 f2 f3 with
    | .ok _ _ _ _ _ op => op | .err _ => none
  have hBr4 : BytesReadable ro m4 p bs := ext_br_of_disj (by fperm hm4) hDm4 hBr0
  dsimp only [extB0033]
  by_cases hBad4 : el < 2 ∨ 2 + (beU16 bs (posN + 4)).toNat ≠ el
  · have hC4 : (decide (el < 2) || 2 + (beU16 bs (posN + 4)).toNat != el) = true := by
      rcases hBad4 with h1 | h2
      · simp [h1]
      · rw [show (2 + (beU16 bs (posN + 4)).toNat != el) = true from bne_iff_ne.mpr h2]; simp
    rw [hC4, ite_eq_left rfl] at hPureEq
    have hErr50 := hExitErr (-50#32) a3 a4 a5 m4 hPureEq hm4
    fsteps_straight
    refine join_group_ext (as := []) (fun _ m' => m' = m4)
      (fun _ _ m' hm' => by subst hm'; sym => fsteps_nogrp; tactic => exact hErr50)
      (fun JsE hJE => by
        by_cases hel2 : el < 2
        · fsteps_straight
          refine step_jnz_true_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, hel64, show (2 : BitVec 64).toNat = 2 from rfl]
            exact decide_eq_true hel2) (hJE () m4 rfl)
        · have hlen4 : 2 + (beU16 bs (posN + 4)).toNat ≠ el := by
            rcases hBad4 with h1 | h2
            · exact absurd h1 hel2
            · exact h2
          fsteps_straight
          refine step_jnz_false_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, hel64, show (2 : BitVec 64).toNat = 2 from rfl]
            exact decide_eq_false hel2) ?_
          fsteps_straight
          refine step_u16_ext hU16 (off := posN + 4)
            (by dsimp only [lift2, Arg.val]; exact hOffP4) (by omega) hbsMax hBr4 ?_
          fsteps_straight
          refine step_jnz_true_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
            exact decide_eq_true (fun heq => hlen4 (by
              have h1 := congrArg BitVec.toNat heq
              rw [BitVec.toNat_add, BitVec.toNat_setWidth, hel64,
                show (2 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (Nat.lt_trans (beU16 bs (posN + 4)).isLt (by decide)),
                Nat.mod_eq_of_lt (by have := (beU16 bs (posN + 4)).isLt; omega)] at h1
              exact h1))) (hJE () m4 rfl))
  · have hel2 : ¬ el < 2 := fun h => hBad4 (Or.inl h)
    have heq4 : 2 + (beU16 bs (posN + 4)).toNat = el :=
      Classical.not_not.mp fun h => hBad4 (Or.inr h)
    have hC4 : (decide (el < 2) || 2 + (beU16 bs (posN + 4)).toNat != el) = false := by
      rw [decide_eq_false hel2, show (2 + (beU16 bs (posN + 4)).toNat != el) = false
        by rw [heq4]; exact bne_self_eq_false el]; rfl
    rw [hC4, ite_eq_right (by decide)] at hPureEq
    fsteps_straight
    refine join_group_ext (as := []) (fun _ _ => False) (fun _ _ _ h => False.elim h)
      (fun _ _ => ?_)
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
      rw [BitVec.ult, hel64, show (2 : BitVec 64).toNat = 2 from rfl]
      exact decide_eq_false hel2) ?_
    fsteps_straight
    refine step_u16_ext hU16 (off := posN + 4)
      (by dsimp only [lift2, Arg.val]; exact hOffP4) (by omega) hbsMax hBr4 ?_
    fsteps_straight
    refine step_jnz_false_ext (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
      have hEq : (2 : BitVec 64) + BitVec.setWidth 64 (beU16 bs (posN + 4)) = el64 :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, BitVec.toNat_setWidth, hel64,
            show (2 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_trans (beU16 bs (posN + 4)).isLt (by decide)),
            Nat.mod_eq_of_lt (by omega)]; exact heq4)
      rw [hEq]; exact decide_eq_false (by simp)) ?_
    fsteps_straight
    refine ext_store_cell_ro (a0 := flagsPtr + 3#64) (vOld := a3) (vNew := 1#8)
      (by dsimp only [lift2, Arg.val]; rfl) rfl
      (by dsimp only [extFlagsMem] at hm4; fperm hm4) fun m5 hDm5S hm5 => ?_
    have hDm5 : m.inter ro.mem = ∅ → m5.inter ro.mem = ∅ := fun h => hDm5S (hDm4 h)
    let ksBs := (bs.drop (posN + 4 + 2)).take (el - 2)
    have hKsLen : (el64 - 2#64).toNat = ksBs.length := by
      rw [List.length_take_of_le (by simp; omega), BitVec.toNat_sub, hel64,
        show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
    have hKsBrSl : BytesReadableDisj ro R m5 (p + BitVec.ofNat 64 (posN + 4 + 2)) ksBs := by
      have hSl := bytesReadableDisj_slice (off := posN + 4 + 2) (n := el - 2) (by omega) hbsMax hBr0
      rcases hSl with hL | ⟨hd0, R_ro, hro⟩
      · exact Or.inl hL
      · exact Or.inr ⟨hDm5 hd0, R_ro, hro⟩
    have hKsPr := chpFindKsGo_props ksBs ksBs.length 0 [] none none
      (fun _ h => nomatch h) (fun _ h => nomatch h)
    fsteps_straight
    cases hks : chpFindKsPure ksBs with
    | err e =>
      rw [hks] at hPureEq; unfold chpFindKsPure at hks; rw [hks] at hKsPr
      have hIsOkF : isOk = false := by simp [isOk, hPureEq]
      refine ext_step_find_ks_err hKs
        (by dsimp only [lift2, Arg.val]; exact hOff2)
        (by dsimp only [lift2, Arg.val]; rw [show (2 : BitVec 64) = 2#64 from rfl]; exact hKsLen)
        (by dsimp only [lift2, Arg.val]; rw [show (2 : BitVec 64) = 2#64 from rfl, hKsLen]
            dsimp only [ksBs]; simp; omega)
        (by dsimp only [lift2, Arg.val]; rfl) (by unfold chpFindKsPure; exact hks)
        (by have hm5' : (extSlot outX 32 isOk oxFin ox ⋆ extSlot outP 65 isOk opFin op ⋆
              extFlagsMem flagsPtr a0 a1 a2 1#8 a4 a5 ⋆
              array (t := i16) pSeen seenArr' ⋆ R) m5 := by
              dsimp only [isOk, oxFin, opFin, extFlagsMem]; fperm hm5
            rw [hIsOkF] at hm5'
            simp only [extSlot, Bool.false_eq_true, ↓reduceIte] at hm5'
            exact hm5')
        hKsBrSl fun a4' a5' m6 hm6 => ?_
      fsteps_straight
      refine step_jnz_true_ext (by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
        rw [BitVec.slt]; exact decide_eq_true hKsPr) ?_
      fsteps_straight
      exact hd (e, ()) m6 (hExitErr e 1#8 a4' a5' m6 hPureEq (by
        have h1 : (extSlot outX 32 isOk oxFin ox ⋆ extSlot outP 65 isOk opFin op ⋆
            extFlagsMem flagsPtr a0 a1 a2 1#8 a4' a5' ⋆
            array (t := i16) pSeen seenArr' ⋆ R) m6 := by
          rw [hIsOkF]; simp only [extSlot, Bool.false_eq_true, ↓reduceIte]; exact hm6
        exact h1))
    | ok ox' op' =>
      rw [hks] at hPureEq; unfold chpFindKsPure at hks; rw [hks] at hKsPr
      let nx := extOptUpd ox' ox; let np := extOptUpd op' op
      have hnxL : ∀ x, nx = some x → x.length = 32 := fun x hx => by
        cases hox'E : ox' <;> simp [nx, extOptUpd, hox'E] at hx
        · exact hoxL x hx
        · subst hx; exact hKsPr.1 _ hox'E
      have hnpL : ∀ p2, np = some p2 → p2.length = 65 := fun p2 hp2 => by
        cases hop'E : op' <;> simp [np, extOptUpd, hop'E] at hp2
        · exact hopL p2 hp2
        · subst hp2; exact hKsPr.2.1 _ hop'E
      have hGoEq' : chpParseExtsGo bs fuelRem (posN + 4 + el) seen' a0 a1 a2 1#8 nx np =
          chpParseExtsPure bs f0 f1 f2 f3 := by
        cases ox' <;> cases op' <;> simpa [nx, np, extOptUpd] using hPureEq.symm
      have hPrGo := chpParseExtsGo_props bs fuelRem (posN + 4 + el) seen' a0 a1 a2 1#8 nx np
        hnxL hnpL
      rw [hGoEq'] at hPrGo
      have hOxFinT : ox'.isSome = true → isOk = true → oxFin.isSome = true := fun h1 h2 => by
        cases hfin : chpParseExtsPure bs f0 f1 f2 f3 with
        | err _ => simp [isOk, hfin] at h2
        | ok _ _ _ _ oxF _ =>
          rw [hfin] at hPrGo; dsimp only [oxFin]; rw [hfin]
          exact hPrGo.2.2.1 (by cases ox' <;> simp [nx, extOptUpd] at h1 ⊢)
      have hOpFinT : op'.isSome = true → isOk = true → opFin.isSome = true := fun h1 h2 => by
        cases hfin : chpParseExtsPure bs f0 f1 f2 f3 with
        | err _ => simp [isOk, hfin] at h2
        | ok _ _ _ _ _ opF =>
          rw [hfin] at hPrGo; dsimp only [opFin]; rw [hfin]
          exact hPrGo.2.2.2 (by cases op' <;> simp [np, extOptUpd] at h1 ⊢)
      refine ext_step_find_ks_ok hKs
        (by dsimp only [lift2, Arg.val]; exact hOff2)
        (by dsimp only [lift2, Arg.val]; rw [show (2 : BitVec 64) = 2#64 from rfl]; exact hKsLen)
        (by dsimp only [lift2, Arg.val]; rw [show (2 : BitVec 64) = 2#64 from rfl, hKsLen]
            dsimp only [ksBs]; simp; omega)
        (by dsimp only [lift2, Arg.val]; rfl) (by unfold chpFindKsPure; exact hks)
        hoxL hopL hKsPr.1 hKsPr.2.1 hOxFinT hOpFinT
        (by dsimp only [isOk, oxFin, opFin, extFlagsMem]; fperm hm5)
        hKsBrSl fun m6 hDm6S hm6 => ?_
      fsteps_straight
      refine step_jnz_false_ext (by decide) ?_
      fsteps_straight
      exact hDone ox' op' m6 (by unfold chpFindKsPure; exact hks) hGoEq'
        (fun h => hDm6S (hDm5 h)) hnxL hnpL hm6

private theorem ext_bad3_true {a b c d : Nat} (h : a < b ∨ c ≠ a ∨ d ≠ 0) :
    (decide (a < b) || c != a || (d != 0)) = true := by
  rcases h with h1 | h2 | h3
  · simp [h1]
  · rw [show (c != a) = true from bne_iff_ne.mpr h2]; simp
  · rw [show (d != 0) = true from bne_iff_ne.mpr h3]; simp

private theorem ext_bad3_false {a b c d : Nat} (h : ¬ (a < b ∨ c ≠ a ∨ d ≠ 0)) :
    (decide (a < b) || c != a || (d != 0)) = false := by
  have h1 : ¬ a < b := fun x => h (Or.inl x)
  have h2 : c = a := Classical.not_not.mp fun x => h (Or.inr (Or.inl x))
  have h3 : d = 0 := Classical.not_not.mp fun x => h (Or.inr (Or.inr x))
  rw [decide_eq_false h1, show (c != a) = false by rw [h2]; exact bne_self_eq_false a,
    show (d != 0) = false by rw [h3]; rfl]; rfl

private theorem chpParseExtsGo_unfold_step (bs : List UInt8) (fuel posN : Nat)
    (seen : List (BitVec 16)) (a0 a1 a2 a3 : BitVec 8) (ox op : Option (List UInt8))
    (hf : 0 < fuel) (hlt : posN < bs.length) :
    chpParseExtsGo bs fuel posN seen a0 a1 a2 a3 ox op =
      if posN + 4 > bs.length then .err (-50#32)
      else
        let et := beU16 bs posN; let el := (beU16 bs (posN + 2)).toNat
        let p' := posN + 4
        if p' + el > bs.length then .err (-50#32)
        else if seen.contains et then .err (-47#32)
        else
          let seen' := if seen.length < 32 then seen ++ [et] else seen
          let extData := (bs.drop p').take el
          if et == 0x002b#16 then
            if el < 3 || 1 + (bs.getD p' 0).toNat != el || ((el - 1) % 2 != 0) then .err (-50#32)
            else chpParseExtsGo bs (fuel - 1) (p' + el) seen'
              ((a0 ||| 1#8) ||| (if chpHasU16Pure (extData.drop 1) 0x0304#16 then 2#8 else 0#8))
              a1 a2 a3 ox op
          else if et == 0x000a#16 then
            if el < 4 || 2 + (beU16 bs p').toNat != el || ((el - 2) % 2 != 0) then .err (-50#32)
            else
              let g1 := a1 ||| 1#8
              let g2 := if chpHasU16Pure (extData.drop 2) 0x001d#16 then g1 ||| 2#8 else g1
              let a1' := if chpHasU16Pure (extData.drop 2) 0x0017#16 then g2 ||| 4#8 else g2
              chpParseExtsGo bs (fuel - 1) (p' + el) seen' a0 a1' a2 a3 ox op
          else if et == 0x000d#16 then
            if el < 4 || 2 + (beU16 bs p').toNat != el || ((el - 2) % 2 != 0) then .err (-50#32)
            else chpParseExtsGo bs (fuel - 1) (p' + el) seen' a0 a1
              ((a2 ||| 1#8) ||| (if chpHasU16Pure (extData.drop 2) 0x0807#16 then 2#8 else 0#8))
              a3 ox op
          else if et == 0x0033#16 then
            if el < 2 || 2 + (beU16 bs p').toNat != el then .err (-50#32)
            else match chpFindKsPure (extData.drop 2) with
              | .err e => .err e
              | .ok ox' op' =>
                chpParseExtsGo bs (fuel - 1) (p' + el) seen' a0 a1 a2 1#8
                  (match ox' with | some x => some x | none => ox)
                  (match op' with | some p2 => some p2 | none => op)
          else chpParseExtsGo bs (fuel - 1) (p' + el) seen' a0 a1 a2 a3 ox op := by
  conv => lhs; rw [show fuel = (fuel - 1) + 1 by omega]; unfold chpParseExtsGo
  simp only [hlt, ↓reduceIte]; rfl

public theorem chp_parse_exts_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "chp_u16" (chpU16Spec ro))
    (hHas : Γ.Has "chp_has_u16" (chpHasU16Spec ro))
    (hKs : Γ.Has "chp_find_ks" (chpFindKsSpec ro)) :
    ∀ xs m Q X, chpParseExtsSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ chp_parse_exts_body xs m Q X := by
  rintro ⟨p, endPos, outX, outP, flagsPtr, ⟨⟩⟩ m Q X hPre
  obtain ⟨bs, f0, f1, f2, f3, f4, f5, R, hbsL, hEndMax, hBody⟩ := hPre
  have hbsMax : bs.length < 2 ^ 64 := by omega
  let isOk : Bool := match chpParseExtsPure bs f0 f1 f2 f3 with
    | .ok _ _ _ _ _ _ => true | .err _ => false
  let oxFin := match chpParseExtsPure bs f0 f1 f2 f3 with
    | .ok _ _ _ _ ox _ => ox | .err _ => none
  let opFin := match chpParseExtsPure bs f0 f1 f2 f3 with
    | .ok _ _ _ _ _ op => op | .err _ => none
  obtain ⟨hm0, hBr0⟩ := ext_pre_unpack ro p endPos outX outP flagsPtr bs f0 f1 f2 f3 f4 f5 R m Q
    (by dsimp only [extFlagsMem]; exact hBody)
  dsimp only [Func.wpRoInd, chp_parse_exts_body]
  refine ⟨⟨by decide, by decide, by decide⟩,
    fun pSeen bsSeen _ hlSeen hSeenRo m1 hm1Eq done hd => ?_⟩
  have hm1 : (extSlot outX 32 isOk oxFin none ⋆ extSlot outP 65 isOk opFin none ⋆
      extFlagsMem flagsPtr f0 f1 f2 f3 f4 f5 ⋆ R ⋆ region pSeen 64) m1 := by
    have h := sep_of_eq_m hm0 hm1Eq; framecalc using h
  have hExitErr : ∀ code a0 a1 a2 a3 a4 a5 (seenArr : List (BitVec 16))
      (ox op : Option (List UInt8)) ml,
      chpParseExtsPure bs f0 f1 f2 f3 = .err code → seenArr.length = 32 →
      (extSlot outX 32 isOk oxFin ox ⋆ extSlot outP 65 isOk opFin op ⋆
        extFlagsMem flagsPtr a0 a1 a2 a3 a4 a5 ⋆ array (t := i16) pSeen seenArr ⋆ R) ml →
      ∃ m', (Eq m' ⋆ region pSeen 64) ml ∧ Q (code, ()) m' := by
    intro code a0 a1 a2 a3 a4 a5 seenArr ox op ml hres hArrL hml
    rw [hres] at hBody
    have hIsOkF : isOk = false := by simp [isOk, hres]
    rw [hIsOkF] at hml
    exact ext_exit_err_aux outX outP flagsPtr pSeen a0 a1 a2 a3 a4 a5 seenArr ox op oxFin opFin
      R ml Q code hArrL hml hBody.2.2
  have hExitOk : ∀ g0 g1 g2 g3 a4 a5 (seenArr : List (BitVec 16))
      (ox op : Option (List UInt8)) ml,
      chpParseExtsPure bs f0 f1 f2 f3 = .ok g0 g1 g2 g3 ox op → seenArr.length = 32 →
      a4 = (if ox.isSome then 1#8 else f4) → a5 = (if op.isSome then 1#8 else f5) →
      (extSlot outX 32 isOk oxFin ox ⋆ extSlot outP 65 isOk opFin op ⋆
        extFlagsMem flagsPtr g0 g1 g2 g3 a4 a5 ⋆ array (t := i16) pSeen seenArr ⋆ R) ml →
      ∃ m', (Eq m' ⋆ region pSeen 64) ml ∧ Q (1#32, ()) m' := by
    intro g0 g1 g2 g3 a4 a5 seenArr ox op ml hres hArrL ha4 ha5 hml
    rw [hres] at hBody
    have hIsOkT : isOk = true := by simp [isOk, hres]
    have hOxE : oxFin = ox := by simp [oxFin, hres]
    have hOpE : opFin = op := by simp [opFin, hres]
    rw [hIsOkT, hOxE, hOpE] at hml
    exact ext_exit_ok_aux outX outP flagsPtr pSeen g0 g1 g2 g3 f4 f5 a4 a5 seenArr ox op R ml Q
      hArrL ha4 ha5 hml (fun m' hm' => hBody.2.2 m' (by
        dsimp only [extFlagsMem] at hm' ⊢
        cases ox <;> cases op <;> simp only [extOptAt] at hm' <;> framecalc using hm'))
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun fuel (pos, nSeen, ()) ml =>
    pos.toNat ≤ endPos.toNat ∧ fuel = endPos.toNat - pos.toNat ∧ nSeen.toNat ≤ 32 ∧
    (m.inter ro.mem = ∅ → ml.inter ro.mem = ∅) ∧
    ∃ (seenArr : List (BitVec 16)) (a0 a1 a2 a3 a4 a5 : BitVec 8)
      (ox op : Option (List UInt8)),
      seenArr.length = 32 ∧ (∀ x, ox = some x → x.length = 32) ∧
      (∀ p2, op = some p2 → p2.length = 65) ∧
      a4 = (if ox.isSome then 1#8 else f4) ∧ a5 = (if op.isSome then 1#8 else f5) ∧
      chpParseExtsGo bs fuel pos.toNat (seenArr.take nSeen.toNat) a0 a1 a2 a3 ox op =
        chpParseExtsPure bs f0 f1 f2 f3 ∧
      (extSlot outX 32 isOk oxFin ox ⋆ extSlot outP 65 isOk opFin op ⋆
        extFlagsMem flagsPtr a0 a1 a2 a3 a4 a5 ⋆ array (t := i16) pSeen seenArr ⋆ R) ml
  sym =>
    fsteps_nogrp
    ftactic =>
      refine with_mem_ext fun mZero hmZeroEq => ?_
      have hmZero : (extSlot outX 32 isOk oxFin none ⋆ extSlot outP 65 isOk opFin none ⋆
          extFlagsMem flagsPtr f0 f1 f2 f3 f4 f5 ⋆ R ⋆ region pSeen 64) mZero := by
        subst hmZeroEq; framecalc
      have hDmZero : m.inter ro.mem = ∅ → mZero.inter ro.mem = ∅ := fun hdm => by
        obtain ⟨_, _, hu, hdisj, rfl, rfl⟩ := sep_iff.mp hm1Eq
        exact inter_ro_empty_of_region_upd_ext (a := pSeen) (n := 64) (mF := m)
          (by fperm (sep_iff.mpr ⟨m, bsSeen.At pSeen, hu, hdisj, rfl, ⟨bsSeen, hlSeen, rfl⟩⟩ :
            (Eq m ⋆ region pSeen 64) m1))
          (by subst hmZeroEq; framecalc) (by rw [← hu]; exact inter_union_empty hdm hSeenRo)
      obtain ⟨seen0, hseen0L, hmZeroArr⟩ := array_i16_of_region64 (by fperm hmZero)
      refine wpRoInd_loop_group _ _ Inv ?_ (fun Js hEntry => by
        fsteps_straight
        exact hEntry endPos.toNat (0#64, 0#64, ()) mZero
          ⟨Nat.zero_le _, by simp, by decide, hDmZero, seen0, f0, f1, f2, f3, f4, f5, none, none,
           hseen0L, (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, rfl,
           by simp [chpParseExtsPure, hbsL], by fperm hmZeroArr⟩)
      rintro Js fuel ⟨pos, nSeen, ⟨⟩⟩ ml hRec
        ⟨hposLe, rfl, hnsLe, hDm, seenArr, a0, a1, a2, a3, a4, a5, ox, op,
         hArrL, hoxL, hopL, ha4, ha5, hGoEq, hml⟩
      by_cases hlt : pos.toNat < endPos.toNat
      · have hEndNz : endPos ≠ 0#64 := fun h => by subst h; simp at hlt
        have hBrCur : BytesReadable ro ml p bs :=
          ext_br_of_disj (by fperm hml) hDm (hBr0 hEndNz)
        have hUnf := chpParseExtsGo_unfold_step bs (endPos.toNat - pos.toNat) pos.toNat
          (seenArr.take nSeen.toNat) a0 a1 a2 a3 ox op (by omega) (by omega)
        have hpos4NoOv : (pos + 4#64).toNat = pos.toNat + 4 := by
          rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        fsteps_straight
        refine step_jnz_true_ext (by
          dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
          rw [BitVec.ult]; exact decide_eq_true hlt) ?_
        by_cases h4 : pos.toNat + 4 > bs.length
        · rw [ite_eq_left h4] at hUnf
          fsteps_straight
          refine step_jnz_true_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
            rw [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, hpos4NoOv]
            exact decide_eq_true (by omega)) ?_
          sym => fsteps_nogrp; tactic =>
            exact hExitErr (-50#32) a0 a1 a2 a3 a4 a5 seenArr ox op ml
              (hGoEq.symm.trans hUnf) hArrL hml
        · rw [ite_eq_right h4] at hUnf; dsimp only at hUnf
          fsteps_straight
          refine step_jnz_false_ext (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
            rw [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, hpos4NoOv]
            exact decide_eq_false (by omega)) ?_
          fsteps_straight
          refine step_u16_ext hU16 (off := pos.toNat)
            (by dsimp only [lift2, Arg.val]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
            (by omega) hbsMax hBrCur ?_
          fsteps_straight
          refine step_u16_ext hU16 (off := pos.toNat + 2)
            (by dsimp only [lift2, Arg.val]; apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (2 : BitVec 64).toNat = 2 from rfl,
                  Nat.mod_eq_of_lt (by omega : pos.toNat + 2 < 2 ^ 64),
                  Nat.mod_add_mod, Nat.add_assoc])
            (by omega) hbsMax hBrCur ?_
          let et := beU16 bs pos.toNat; let el := (beU16 bs (pos.toNat + 2)).toNat
          have helLt : el < 65536 := (beU16 bs (pos.toNat + 2)).isLt
          have hel64 : (BitVec.setWidth 64 (beU16 bs (pos.toNat + 2))).toNat = el := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          have hp'Add : (pos + 4#64 + BitVec.setWidth 64 (beU16 bs (pos.toNat + 2))).toNat =
              pos.toNat + 4 + el := by
            rw [BitVec.toNat_add, hpos4NoOv, hel64, Nat.mod_eq_of_lt (by omega)]
          by_cases helBad : pos.toNat + 4 + el > bs.length
          · rw [ite_eq_left helBad] at hUnf
            fsteps_straight
            refine step_jnz_true_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              rw [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, hp'Add]
              exact decide_eq_true (by omega)) ?_
            sym => fsteps_nogrp; tactic =>
              exact hExitErr (-50#32) a0 a1 a2 a3 a4 a5 seenArr ox op ml
                (hGoEq.symm.trans hUnf) hArrL hml
          · rw [ite_eq_right helBad] at hUnf
            let seen := seenArr.take nSeen.toNat
            have hSeenL : seen.length = nSeen.toNat := List.length_take_of_le (by omega)
            fsteps_straight
            refine step_jnz_false_ext (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              rw [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, hp'Add]
              exact decide_eq_false (by omega)) ?_
            let JInv : Nat → Tup Val [i64] → Mem 64 → Prop := fun k (j, ()) mj =>
              k = nSeen.toNat - j.toNat ∧ j.toNat ≤ nSeen.toNat ∧
              seen.contains et = (seen.drop j.toNat).contains et ∧ mj = ml
            fsteps_straight
            refine wpRoInd_loop_group _ _ JInv ?_ (fun Js2 hJ2 => by
              fsteps_straight; exact hJ2 nSeen.toNat (0#64, ()) ml ⟨by simp, by simp, by simp, rfl⟩)
            rintro Js2 k ⟨j, ⟨⟩⟩ mj hRec2 ⟨rfl, hjLe, hjCont, hmj⟩; subst mj
            by_cases hjLt : j.toNat < nSeen.toNat
            · have hultJ : BitVec.ult j nSeen = true := by
                rw [BitVec.ult, decide_eq_true_eq]; exact hjLt
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hHit : seen[j.toNat]'(by omega) = et := by
                      have hE : seenArr[j.toNat]'(by omega) = seen[j.toNat]'(by omega) := by
                        simp only [seen, List.getElem_take]
                      exact (bv16_zext32_eq_iff_ext _ _).mp (by rw [← hE]; assumption)
                    have hStepC := list_contains_drop_step_ext seen j.toNat et (by omega)
                    rw [hHit, beq_self_eq_true, Bool.true_or] at hStepC
                    change seen.contains et = (seen.drop j.toNat).contains et at hjCont
                    rw [hStepC] at hjCont
                    have hContT : List.elem (beU16 bs pos.toNat) (seenArr.take nSeen.toNat) =
                        true := hjCont
                    rw [hContT, ite_eq_left rfl] at hUnf
                    exact hExitErr (-47#32) a0 a1 a2 a3 a4 a5 seenArr ox op ml
                      (hGoEq.symm.trans hUnf) hArrL hml
                · tactic =>
                    have hNe : seen[j.toNat]'(by omega) ≠ et := fun hEq => by
                      have hE : seenArr[j.toNat]'(by omega) = seen[j.toNat]'(by omega) := by
                        simp only [seen, List.getElem_take]
                      have hZ : BitVec.setWidth 32 (seenArr[j.toNat]'(by omega)) =
                          BitVec.setWidth 32 et := by rw [hE, hEq]
                      contradiction
                    have hStepC := list_contains_drop_step_ext seen j.toNat et (by omega)
                    rw [beq_false_of_ne hNe, Bool.false_or] at hStepC
                    have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    change seen.contains et = (seen.drop j.toNat).contains et at hjCont
                    exact hRec2 (nSeen.toNat - (j + 1#64).toNat) (j + 1#64, ()) ml (by omega)
                      ⟨rfl, by omega, by rw [hj1]; exact hjCont.trans hStepC, rfl⟩
            · have hNotCont : (seenArr.take nSeen.toNat).contains (beU16 bs pos.toNat) = false := by
                change seen.contains et = (seen.drop j.toNat).contains et at hjCont
                change seen.contains et = false
                rw [hjCont, List.drop_eq_nil_of_le (by omega)]; rfl
              rw [hNotCont, ite_eq_right (by decide)] at hUnf
              fsteps_straight
              refine step_jnz_false_ext (by
                dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                rw [BitVec.ult]; exact decide_eq_false (by omega)) ?_
              fsteps_straight
              refine join_group_ext (as := [i64]) (fun (nSeen', ()) m4 =>
                nSeen'.toNat ≤ 32 ∧ (m.inter ro.mem = ∅ → m4.inter ro.mem = ∅) ∧
                ∃ seenArr', seenArr'.length = 32 ∧
                  seenArr'.take nSeen'.toNat = (if seen.length < 32 then seen ++ [et] else seen) ∧
                  (extSlot outX 32 isOk oxFin ox ⋆ extSlot outP 65 isOk opFin op ⋆
                    extFlagsMem flagsPtr a0 a1 a2 a3 a4 a5 ⋆
                    array (t := i16) pSeen seenArr' ⋆ R) m4)
                ?_ (fun Js3 hJ3 => by
                  obtain ⟨mF, hRest, hMlF⟩ := sep_eq_frame_ext (by fperm hml :
                    (array (t := i16) pSeen seenArr ⋆ (extSlot outX 32 isOk oxFin ox ⋆
                      extSlot outP 65 isOk opFin op ⋆
                      extFlagsMem flagsPtr a0 a1 a2 a3 a4 a5 ⋆ R)) ml)
                  clear hml
                  by_cases hnsLt : nSeen.toNat < 32
                  · fsteps_straight
                    refine step_jnz_true_ext (by
                      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                      rw [BitVec.ult, show (32 : BitVec 64).toNat = 32 from rfl]
                      exact decide_eq_true hnsLt) ?_
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        have hns1 : (nSeen + 1#64).toNat = nSeen.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hIdx2 : (nSeen * 2#64).toNat / 2 = nSeen.toNat := by
                          rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
                        have hArrLNew : (seenArr.set ((nSeen * 2#64).toNat / 2) et).length =
                            32 := by simp [hArrL]
                        refine hJ3 (nSeen + 1#64, ()) _ ⟨by omega,
                          fun hd => inter_ro_empty_of_region_upd_ext (a := pSeen) (n := 64)
                            (mF := mF) (array_i16_to_region64 hArrL hMlF)
                            (array_i16_to_region64 hArrLNew (by framecalc)) (hDm hd),
                          seenArr.set ((nSeen * 2#64).toNat / 2) et, hArrLNew,
                          by rw [hns1, hIdx2, list_take_set_append_ext seenArr nSeen.toNat et
                              (by omega), ite_eq_left (by omega)], ?_⟩
                        have hPerm : ∀ mx, (array (t := i16) pSeen
                            (seenArr.set ((nSeen * 2#64).toNat / 2) et) ⋆ Eq mF) mx →
                            (extSlot outX 32 isOk oxFin ox ⋆ extSlot outP 65 isOk opFin op ⋆
                              extFlagsMem flagsPtr a0 a1 a2 a3 a4 a5 ⋆
                              array (t := i16) pSeen (seenArr.set ((nSeen * 2#64).toNat / 2) et) ⋆
                              R) mx := fun mx hmx => by
                          have h1 := sep_of_eq_frame_ext hRest hmx; framecalc using h1
                        exact hPerm _ (by framecalc)
                  · fsteps_straight
                    refine step_jnz_false_ext (by
                      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                      rw [BitVec.ult, show (32 : BitVec 64).toNat = 32 from rfl]
                      exact decide_eq_false hnsLt) ?_
                    fsteps_straight
                    exact hJ3 (nSeen, ()) ml ⟨hnsLe, hDm, seenArr, hArrL,
                      by rw [ite_eq_right (by omega)],
                      by have h1 := sep_of_eq_frame_ext hRest hMlF; framecalc using h1⟩)
              rintro _ ⟨nSeen', ⟨⟩⟩ m4 ⟨hnsLe', hDm4, seenArr', hArrL', hTake', hm4⟩
              rw [← hTake'] at hUnf
              have hBr4 : BytesReadable ro m4 p bs :=
                ext_br_of_disj (by fperm hm4) hDm4 (hBr0 hEndNz)
              have hOffP4 : p + (pos + (4 : BitVec 64)) = p + BitVec.ofNat 64 (pos.toNat + 4) := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (4 : BitVec 64).toNat = 4 from rfl]
              have hOff2 : p + (pos + (4 : BitVec 64)) + (2 : BitVec 64) =
                  p + BitVec.ofNat 64 (pos.toNat + 4 + 2) := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (4 : BitVec 64).toNat = 4 from rfl,
                  show (2 : BitVec 64).toNat = 2 from rfl]; omega
              -- Outer `et` join point! Shared `pos = pos + el; jump Js`!
              fsteps_straight
              refine join_group_ext (as := []) (fun () mEnd =>
                (m.inter ro.mem = ∅ → mEnd.inter ro.mem = ∅) ∧
                ∃ b0 b1 b2 b3 b4 b5 nx np,
                  (∀ x, nx = some x → x.length = 32) ∧ (∀ p2, np = some p2 → p2.length = 65) ∧
                  b4 = (if nx.isSome then 1#8 else f4) ∧ b5 = (if np.isSome then 1#8 else f5) ∧
                  chpParseExtsGo bs (endPos.toNat - pos.toNat - 1) (pos.toNat + 4 + el)
                    (seenArr'.take nSeen'.toNat) b0 b1 b2 b3 nx np =
                    chpParseExtsPure bs f0 f1 f2 f3 ∧
                  (extSlot outX 32 isOk oxFin nx ⋆ extSlot outP 65 isOk opFin np ⋆
                    extFlagsMem flagsPtr b0 b1 b2 b3 b4 b5 ⋆
                    array (t := i16) pSeen seenArr' ⋆ R) mEnd)
                (fun _ _ mEnd ⟨hDmE, b0, b1, b2, b3, b4, b5, nx, np,
                    hnxL, hnpL, hb4, hb5, hGoE, hmE⟩ => by
                  fsteps_straight
                  change Js.fst (pos + 4#64 + BitVec.setWidth 64 (beU16 bs (pos.toNat + 2)),
                    nSeen', ()) mEnd
                  refine hRec _ (_, nSeen', ()) mEnd (by omega)
                    ⟨by omega, rfl, hnsLe', hDmE, seenArr', b0, b1, b2, b3, b4, b5, nx, np,
                     hArrL', hnxL, hnpL, hb4, hb5, ?_, hmE⟩
                  rw [hp'Add, ← hGoE]
                  exact chpParseExtsGo_fuel_mono bs _ _ _ _ _ _ _ _ _ _ (by omega) (by omega))
                (fun JsEt hJEt => by
                  have hDone4 : ∀ b0 b1 b2 b3 b4 b5 nx np m5,
                      (m.inter ro.mem = ∅ → m5.inter ro.mem = ∅) →
                      (∀ x, nx = some x → x.length = 32) → (∀ p2, np = some p2 → p2.length = 65) →
                      b4 = (if nx.isSome then 1#8 else f4) → b5 = (if np.isSome then 1#8 else f5) →
                      chpParseExtsGo bs (endPos.toNat - pos.toNat - 1) (pos.toNat + 4 + el)
                        (seenArr'.take nSeen'.toNat) b0 b1 b2 b3 nx np =
                        chpParseExtsPure bs f0 f1 f2 f3 →
                      (extSlot outX 32 isOk oxFin nx ⋆ extSlot outP 65 isOk opFin np ⋆
                        extFlagsMem flagsPtr b0 b1 b2 b3 b4 b5 ⋆
                        array (t := i16) pSeen seenArr' ⋆ R) m5 → JsEt.fst () m5 :=
                    fun b0 b1 b2 b3 b4 b5 nx np m5 hD5 hnxL hnpL hb4 hb5 hGo5 hm5 =>
                      hJEt () m5 ⟨hD5, b0, b1, b2, b3, b4, b5, nx, np,
                        hnxL, hnpL, hb4, hb5, hGo5, hm5⟩
                  by_cases het1 : et = 0x002b#16
                  · rw [show (et == 0x002b#16) = true by simp [het1], ite_eq_left rfl] at hUnf
                    fsteps_straight
                    refine step_jnz_true_ext (by
                      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                      change decide (BitVec.setWidth 32 et = 43) = true; rw [het1]; rfl) ?_
                    exact ext_branch_002b_wp ro Γ Ψ hHas p flagsPtr pSeen _ _ bs pos.toNat el
                      a0 a1 a2 a3 a4 a5 R (extSlot outX 32 isOk oxFin ox ⋆
                        extSlot outP 65 isOk opFin op ⋆ array (t := i16) pSeen seenArr')
                      m m4 Q X done JsEt hd hbsMax hel64 helLt (by omega) hOffP4 hDm4 (hBr0 hEndNz)
                      (by fperm hm4)
                      (fun hBad => by
                        rw [ext_bad3_true hBad, ite_eq_left rfl] at hUnf
                        exact hExitErr (-50#32) a0 a1 a2 a3 a4 a5 seenArr' ox op m4
                          (hGoEq.symm.trans hUnf) hArrL' hm4)
                      (fun hGood m5 hDm5 hm5 => by
                        rw [ext_bad3_false hGood, ite_eq_right (by decide),
                          list_drop_take_drop] at hUnf
                        exact hDone4 _ a1 a2 a3 a4 a5 ox op m5 hDm5 hoxL hopL ha4 ha5
                          (hGoEq.symm.trans hUnf).symm (by fperm hm5))
                  · rw [show (et == 0x002b#16) = false by simp [beq_eq_false_iff_ne, het1],
                      ite_eq_right (by decide)] at hUnf
                    fsteps_straight
                    refine step_jnz_false_ext (by
                      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                      rw [show (43 : BitVec 32) = BitVec.setWidth 32 0x002b#16 from rfl]
                      exact decide_eq_false (fun h => het1
                        ((bv16_zext32_eq_iff_ext et 0x002b#16).mp h))) ?_
                    fsteps_straight
                    refine unwrap_noop_join_ext fun JsA hJA => ?_
                    by_cases het2 : et = 0x000a#16
                    · rw [show (et == 0x000a#16) = true by simp [het2], ite_eq_left rfl] at hUnf
                      fsteps_straight
                      refine step_jnz_true_ext (by
                        dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                        change decide (BitVec.setWidth 32 et = 10) = true; rw [het2]; rfl) ?_
                      exact ext_branch_000a_wp ro Γ Ψ hU16 hHas p flagsPtr pSeen _ _ bs pos.toNat el
                        a0 a1 a2 a3 a4 a5 R (extSlot outX 32 isOk oxFin ox ⋆
                          extSlot outP 65 isOk opFin op ⋆ array (t := i16) pSeen seenArr')
                        m m4 Q X done JsA hd hbsMax hel64 helLt (by omega) hOffP4 hOff2 hDm4
                        (hBr0 hEndNz) (by fperm hm4)
                        (fun hBad => by
                          rw [ext_bad3_true hBad, ite_eq_left rfl] at hUnf
                          exact hExitErr (-50#32) a0 a1 a2 a3 a4 a5 seenArr' ox op m4
                            (hGoEq.symm.trans hUnf) hArrL' hm4)
                        (fun hGood m5 hDm5 hm5 => by
                          rw [ext_bad3_false hGood, ite_eq_right (by decide)] at hUnf
                          simp only [list_drop_take_drop] at hUnf
                          exact hJA m5 (hDone4 a0 _ a2 a3 a4 a5 ox op m5 hDm5 hoxL hopL ha4 ha5
                            (hGoEq.symm.trans hUnf).symm (by fperm hm5)))
                    · rw [show (et == 0x000a#16) = false by simp [beq_eq_false_iff_ne, het2],
                        ite_eq_right (by decide)] at hUnf
                      fsteps_straight
                      refine step_jnz_false_ext (by
                        dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                        rw [show (10 : BitVec 32) = BitVec.setWidth 32 0x000a#16 from rfl]
                        exact decide_eq_false (fun h => het2
                          ((bv16_zext32_eq_iff_ext et 0x000a#16).mp h))) ?_
                      fsteps_straight
                      refine unwrap_noop_join_ext fun JsD hJD => ?_
                      by_cases het3 : et = 0x000d#16
                      · rw [show (et == 0x000d#16) = true by simp [het3], ite_eq_left rfl] at hUnf
                        fsteps_straight
                        refine step_jnz_true_ext (by
                          dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                          change decide (BitVec.setWidth 32 et = 13) = true; rw [het3]; rfl) ?_
                        exact ext_branch_000d_wp ro Γ Ψ hU16 hHas p flagsPtr pSeen _ _ bs pos.toNat
                          el a0 a1 a2 a3 a4 a5 R (extSlot outX 32 isOk oxFin ox ⋆
                            extSlot outP 65 isOk opFin op ⋆ array (t := i16) pSeen seenArr')
                          m m4 Q X done JsD hd hbsMax hel64 helLt (by omega) hOffP4 hOff2 hDm4
                          (hBr0 hEndNz) (by fperm hm4)
                          (fun hBad => by
                            rw [ext_bad3_true hBad, ite_eq_left rfl] at hUnf
                            exact hExitErr (-50#32) a0 a1 a2 a3 a4 a5 seenArr' ox op m4
                              (hGoEq.symm.trans hUnf) hArrL' hm4)
                          (fun hGood m5 hDm5 hm5 => by
                            rw [ext_bad3_false hGood, ite_eq_right (by decide),
                              list_drop_take_drop] at hUnf
                            exact hJD m5 (hJA m5 (hDone4 a0 a1 _ a3 a4 a5 ox op m5 hDm5 hoxL hopL
                              ha4 ha5 (hGoEq.symm.trans hUnf).symm (by fperm hm5))))
                      · rw [show (et == 0x000d#16) = false by simp [beq_eq_false_iff_ne, het3],
                          ite_eq_right (by decide)] at hUnf
                        fsteps_straight
                        refine step_jnz_false_ext (by
                          dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                          rw [show (13 : BitVec 32) = BitVec.setWidth 32 0x000d#16 from rfl]
                          exact decide_eq_false (fun h => het3
                            ((bv16_zext32_eq_iff_ext et 0x000d#16).mp h))) ?_
                        fsteps_straight
                        refine unwrap_noop_join_ext fun JsK hJK => ?_
                        by_cases het4 : et = 0x0033#16
                        · rw [show (et == 0x0033#16) = true by simp [het4], ite_eq_left rfl] at hUnf
                          fsteps_straight
                          refine step_jnz_true_ext (by
                            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                            change decide (BitVec.setWidth 32 et = 51) = true; rw [het4]; rfl) ?_
                          have hP33 : chpParseExtsPure bs f0 f1 f2 f3 =
                              if el < 2 || 2 + (beU16 bs (pos.toNat + 4)).toNat != el then
                                .err (-50#32)
                              else match chpFindKsPure
                                  ((bs.drop (pos.toNat + 4 + 2)).take (el - 2)) with
                                | .err e => .err e
                                | .ok ox' op' =>
                                  chpParseExtsGo bs (endPos.toNat - pos.toNat - 1)
                                    (pos.toNat + 4 + el) (seenArr'.take nSeen'.toNat) a0 a1 a2 1#8
                                    (match ox' with | some x => some x | none => ox)
                                    (match op' with | some p2 => some p2 | none => op) := by
                            rw [← hGoEq, hUnf, list_drop_take_drop]
                          exact ext_branch_0033_wp ro Γ Ψ hU16 hKs p outX outP flagsPtr pSeen _ _
                            bs pos.toNat el (endPos.toNat - pos.toNat - 1)
                            (seenArr'.take nSeen'.toNat) seenArr' f0 f1 f2 f3 a0 a1 a2 a3 a4 a5
                            ox op R m m4 Q X done JsK hd hbsMax hel64 helLt (by omega) hOffP4 hOff2
                            hDm4 (hBr0 hEndNz) hoxL hopL hP33 hm4
                            (fun c b3 b4 b5 ml hc hml =>
                              hExitErr c a0 a1 a2 b3 b4 b5 seenArr' ox op ml hc hArrL' hml)
                            (fun ox' op' m6 _ hGo6 hDm6 hnxL hnpL hm6 =>
                              hJK m6 (hJD m6 (hJA m6 (hDone4 a0 a1 a2 1#8
                                (if ox'.isSome then 1#8 else a4) (if op'.isSome then 1#8 else a5)
                                (extOptUpd ox' ox) (extOptUpd op' op) m6 hDm6 hnxL hnpL
                                (by rw [ha4]; cases ox' <;> cases ox <;> rfl)
                                (by rw [ha5]; cases op' <;> cases op <;> rfl) hGo6 hm6))))
                        · rw [show (et == 0x0033#16) = false by simp [beq_eq_false_iff_ne, het4],
                            ite_eq_right (by decide)] at hUnf
                          fsteps_straight
                          refine step_jnz_false_ext (by
                            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                            rw [show (51 : BitVec 32) = BitVec.setWidth 32 0x0033#16 from rfl]
                            exact decide_eq_false (fun h => het4
                              ((bv16_zext32_eq_iff_ext et 0x0033#16).mp h))) ?_
                          fsteps_straight
                          exact hJK m4 (hJD m4 (hJA m4 (hDone4 a0 a1 a2 a3 a4 a5 ox op m4 hDm4
                            hoxL hopL ha4 ha5 (hGoEq.symm.trans hUnf).symm hm4))))
      · have hDone : chpParseExtsPure bs f0 f1 f2 f3 = .ok a0 a1 a2 a3 ox op := by
          rw [← hGoEq, show endPos.toNat - pos.toNat = 0 by omega, chpParseExtsGo]
        fsteps_straight
        refine step_jnz_false_ext (by
          dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
          rw [BitVec.ult]; exact decide_eq_false hlt) ?_
        fsteps_straight
        exact hd (1#32, ()) ml (hExitOk a0 a1 a2 a3 a4 a5 seenArr ox op ml hDone hArrL ha4 ha5 hml)

#assert_std3 chp_parse_exts_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
