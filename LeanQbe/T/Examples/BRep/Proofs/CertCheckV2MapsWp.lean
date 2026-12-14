/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.CertCheckV2
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
import LeanQbe.T.Examples.BRep.Proofs.CertCheckV2Wp
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2 WP Proofs — Cond2/Cond3 Sheet & Face Bijection Maps + Full `CertCheckV2` `SegCert`
  (`BRep/Proofs/CertCheckV2MapsWp.lean`)

Completes all `5` pure-GPR dual-arch proof-carrying verifiers in `BRep/Src/CertCheckV2.lean`
(`<= std3`, `0 sorry`, `#assert_std3`):
* `brep_check_disjoint_sheet_map_wp` (`3`)
* `brep_check_uv_face_cover_wp` (`5`)
* `brepCertCheckV2SegCert` (all `5/5` functions!)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Spec

/-! ## Private BitVec, Load & Filter-Length Helpers -/

private theorem bv32_zext64_toNat_m (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

private theorem zext32_le {x k : Nat} (hx : x < 2 ^ 32)
    (h : (BitVec.zeroExtend 64 (BitVec.ofNat 32 x)).toNat ≤ k) : x ≤ k := by
  rwa [bv32_zext64_toNat_m x hx] at h

private theorem bv32_eq_nat {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h : BitVec.ofNat 32 x = BitVec.ofNat 32 y) : x = y := by
  have h1 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1

private theorem zext32_eq_toNat {x : Nat} {y : BitVec 64} (hx : x < 2 ^ 32)
    (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = y) : x = y.toNat := by
  have h1 := congrArg BitVec.toNat h
  rwa [bv32_zext64_toNat_m x hx] at h1

private theorem bv64_pos_of_ne {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

private theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem not_le1_add2 (n : Nat) : ¬ n + 2 ≤ 1 :=
  Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ _))

private theorem eq0_of_le1 {n : Nat} (hle : n ≤ 1) (h1 : n ≠ 1) : n = 0 := by
  match n with
  | 0 => rfl
  | 1 => exact absurd rfl h1
  | k + 2 => exact absurd hle (not_le1_add2 k)

private theorem eq1_of_le1 {n : Nat} (hle : n ≤ 1) (h0 : n ≠ 0) : n = 1 := by
  match n with
  | 0 => exact absurd rfl h0
  | 1 => rfl
  | k + 2 => exact absurd hle (not_le1_add2 k)

private theorem bv64_op2_of_le2 {op : BitVec 64} (hle : op.toNat ≤ 2)
    (hne0 : op ≠ 0#64) (hne1 : op ≠ 1#64) : op = 2#64 := by
  apply BitVec.eq_of_toNat_eq
  have h0 : op.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
  have h1 : op.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
  change op.toNat = 2
  match h : op.toNat with
  | 0 => exact absurd h h0
  | 1 => exact absurd h h1
  | 2 => rfl
  | _ + 3 =>
      exact absurd (h ▸ hle) (Nat.not_le_of_gt
        (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))

private theorem zext32_iff_of_bit {x : Nat} {w : BitVec 64} {P : Prop}
    (hx : x < 2 ^ 32) (hw : w = 0#64 ∨ w = 1#64)
    (heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = w) (hiff : w = 1#64 ↔ P) :
    x = 1 ↔ P := by
  rw [zext32_eq_toNat hx heq, ← hiff]; rcases hw with rfl | rfl <;> decide

private theorem zext32_bit_id {o : Nat} (ho : o ≤ 1) :
    let v := BitVec.zeroExtend 64 (BitVec.ofNat 32 o)
    (v = 0#64 ∨ v = 1#64) ∧ (v = 1#64 ↔ o = 1) := by
  match o with
  | 0 => exact ⟨Or.inl rfl, by decide⟩
  | 1 => exact ⟨Or.inr rfl, by decide⟩
  | k + 2 => exact absurd ho (not_le1_add2 k)

private theorem zext32_bit_inv {o : Nat} (ho : o ≤ 1) :
    let v := 1#64 - BitVec.zeroExtend 64 (BitVec.ofNat 32 o)
    (v = 0#64 ∨ v = 1#64) ∧ (v = 1#64 ↔ o = 0) := by
  match o with
  | 0 => exact ⟨Or.inr rfl, by decide⟩
  | 1 => exact ⟨Or.inl rfl, by decide⟩
  | k + 2 => exact absurd ho (not_le1_add2 k)

private theorem wp_load32_m {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X e1 m) (hf : a ≠ b → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz (Arg.var (CmpOp.evalBits .eq a b)) e1 e2) m :=
  ⟨fun h => ht (beq_iff_eq.mp (evalBits_eq_beq a b ▸ h)),
   fun h => hf (beq_eq_false_iff_ne.mp (evalBits_eq_beq a b ▸ h))⟩

private theorem wp_jnz_zext_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : Nat} (hx : x < 2 ^ 32) {b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (ht : x = b.toNat → wp Γ Q X e1 m) (hf : x ≠ b.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz (Arg.var (CmpOp.evalBits .eq
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 x)) b)) e1 e2) m :=
  wp_jnz_eq (fun h => ht (zext32_eq_toNat hx h))
    (fun h => hf fun heq => h (BitVec.eq_of_toNat_eq (by rw [bv32_zext64_toNat_m x hx]; exact heq)))

private theorem uv_cls_or_copl {wk : BitVec 64} {cls sh tgt : Nat}
    (h0 : wk = 1#64 ↔ cls = tgt) (hneq : ¬ (cls = 2 ∧ sh = 0)) :
    wk = 1#64 ↔ cls = tgt ∨ (cls = 2 ∧ sh = 0) :=
  ⟨fun h => Or.inl (h0.mp h), fun h => h.elim h0.mpr fun h2 => False.elim (hneq h2)⟩

private theorem wp_jnz_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X e1 m) (hf : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz (Arg.var (CmpOp.evalBits .ult a b)) e1 e2) m :=
  ⟨fun h => ht (bv_c0_ult_true a b ▸ h),
   fun h => hf (Nat.le_of_not_lt (bv_c0_ult_false a b ▸ h))⟩

private theorem wp_jnz_ne_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {e1 e2 : Expr Val Cont rs} (hf : wp Γ Q X e2 m) :
    wp Γ Q X (.jnz (Arg.var (CmpOp.evalBits .ne 1#64 1#64)) e1 e2) m :=
  ⟨fun h => absurd h (by decide), fun _ => hf⟩

private theorem wp_jnz_ne_6 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {e1 e2 : Expr Val Cont rs} (ht : wp Γ Q X e1 m) :
    wp Γ Q X (.jnz (Arg.var (CmpOp.evalBits .ne 6#64 1#64)) e1 e2) m :=
  ⟨fun _ => ht, fun h => absurd h (by decide)⟩

private theorem wp_join_fwd2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J : Cont [i64, i64]}
    {entry : Tup Cont [[i64, i64]] → Expr Val Cont rs}
    (h : ∀ J2 : Cont [i64, i64], (∀ wk wf, J (wk, wf, ()) m → J2 (wk, wf, ()) m) →
      wp Γ Q X (entry (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64]])
      (fun _ => .cons (fun p => .jump (J, ()).fst (Arg.var p.fst, Arg.var p.snd.fst, ())) .nil)
      entry) m :=
  wp_join_state_pure (fun (st : BitVec 64 × BitVec 64) => (st.1, st.2, ()))
    (fun (wk, wf) => J (wk, wf, ()) m)
    (fun _ ⟨_, _⟩ hx => hx)
    (fun J2 hJ2 => h J2 fun wk wf hx => hJ2 (wk, wf) hx)

private theorem filter_take_succ_len {α : Type} (p : α → Bool) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    ((xs.take (i + 1)).filter p).length =
      ((xs.take i).filter p).length + (if p (xs[i]'hi) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases hp : p (xs[i]'hi) <;> simp [hp]

private theorem exists_take_succ_iff {α : Type} {P : α → Prop} {xs : List α} {i : Nat}
    (hi : i < xs.length) :
    (∃ x ∈ xs.take (i + 1), P x) ↔ (∃ x ∈ xs.take i, P x) ∨ P (xs[i]'hi) := by
  rw [List.take_succ_eq_append_getElem hi]
  constructor
  · rintro ⟨x, hx, hPx⟩
    rcases List.mem_append.mp hx with hL | hR
    · exact Or.inl ⟨x, hL, hPx⟩
    · rw [List.mem_singleton] at hR; subst hR; exact Or.inr hPx
  · rintro (⟨x, hx, hPx⟩ | hPi)
    · exact ⟨x, List.mem_append_left _ hx, hPx⟩
    · exact ⟨xs[i]'hi, List.mem_append_right _ (List.mem_singleton.mpr rfl), hPi⟩

private theorem bv64_add_mul32 (p : BitVec 64) (n : Nat) :
    p + 32#64 + BitVec.ofNat 64 (32 * n) = p + BitVec.ofNat 64 (32 * (n + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_succ, Nat.add_comm]

private theorem bv64_ptr_mul32 (p k : BitVec 64) :
    p + k * 32#64 = p + BitVec.ofNat 64 (32 * k.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_comm]

private theorem array32_split {α : Type}
    (Elem : BitVec 64 → α → Mem 64 → Prop)
    (Arr : BitVec 64 → List α → Mem 64 → Prop)
    (hNil : ∀ p, Arr p [] = emp)
    (hCons : ∀ p e rest, Arr p (e :: rest) = (Elem p e ⋆ Arr (p + 32#64) rest)) :
    ∀ {p : BitVec 64} (es : List α) (i : Nat) (hi : i < es.length),
      Arr p es =
        (Elem (p + BitVec.ofNat 64 (32 * i)) (es[i]'hi) ⋆
         (Arr p (es.take i) ⋆
          Arr (p + BitVec.ofNat 64 (32 * (i + 1))) (es.drop (i + 1))))
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | p, e :: rest, 0, _ => by
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        List.getElem_cons_zero, List.take_zero, List.drop_succ_cons, List.drop_zero,
        hCons, hNil, sep_comm emp, sep_emp]
  | p, e :: rest, i + 1, hi => by
      have ih := array32_split Elem Arr hNil hCons (p := p + 32#64) rest i
        (Nat.lt_of_succ_lt_succ hi)
      rw [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons,
        hCons, hCons, ih, bv64_add_mul32, bv64_add_mul32, sep_comm_l]
      congr 1; exact (sep_assoc _ _ _).symm

private theorem loadVal_array8_i32 {p : BitVec 64} {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array (t := i32) p [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ R) m) :
    loadVal m i32 p = some v0 ∧
    loadVal m i32 (p + 4#64) = some v1 ∧
    loadVal m i32 (p + 8#64) = some v2 ∧
    loadVal m i32 (p + 12#64) = some v3 ∧
    loadVal m i32 (p + 16#64) = some v4 ∧
    loadVal m i32 (p + 20#64) = some v5 ∧
    loadVal m i32 (p + 24#64) = some v6 ∧
    loadVal m i32 (p + 28#64) = some v7 := by
  let xs : List (BitVec 32) := [v0, v1, v2, v3, v4, v5, v6, v7]
  exact ⟨by
      have h0 := loadVal_array (t := i32) (xs := xs) (i := 0) (by decide) (show 0 < 8 by decide) h
      rwa [show BitVec.ofNat 64 (i32.bytes * 0) = 0#64 from rfl, BitVec.add_zero] at h0,
    loadVal_array (t := i32) (xs := xs) (i := 1) (by decide) (show 1 < 8 by decide) h,
    loadVal_array (t := i32) (xs := xs) (i := 2) (by decide) (show 2 < 8 by decide) h,
    loadVal_array (t := i32) (xs := xs) (i := 3) (by decide) (show 3 < 8 by decide) h,
    loadVal_array (t := i32) (xs := xs) (i := 4) (by decide) (show 4 < 8 by decide) h,
    loadVal_array (t := i32) (xs := xs) (i := 5) (by decide) (show 5 < 8 by decide) h,
    loadVal_array (t := i32) (xs := xs) (i := 6) (by decide) (show 6 < 8 by decide) h,
    loadVal_array (t := i32) (xs := xs) (i := 7) (by decide) (show 7 < 8 by decide) h⟩

private theorem sheetMapArrayAt_loads {p : BitVec 64} {es : List SheetMapEntryModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SheetMapArrayAt p es ⋆ R) m) (k : BitVec 64) (hk : k.toNat < es.length) :
    let e := es[k.toNat]'hk
    let q := p + k * 32#64
    e.originShell < 2 ^ 32 ∧ e.originSheet < 2 ^ 32 ∧ e.inOther < 2 ^ 32 ∧ e.kept < 2 ^ 32 ∧
    e.outSheet < 2 ^ 32 ∧ e.flipOrient < 2 ^ 32 ∧ e.rayInA < 2 ^ 32 ∧ e.rayInC < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 e.originShell) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 e.originSheet) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 e.inOther) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 e.kept) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 e.outSheet) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 e.flipOrient) ∧
    loadVal m i32 (q + 24#64) = some (BitVec.ofNat 32 e.rayInA) ∧
    loadVal m i32 (q + 28#64) = some (BitVec.ofNat 32 e.rayInC) := by
  dsimp only
  rw [bv64_ptr_mul32]
  rw [array32_split SheetMapEntryAt SheetMapArrayAt (fun _ => rfl) (fun _ _ _ => rfl) es k.toNat hk,
    sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨mE, mR, hd, hu, ⟨h0, h1, h2, h3, h4, h5, h6, h7, hArr⟩, hmR⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    loadVal_array8_i32 (sep_iff.mpr ⟨mE, mR, hd, hu, hArr, hmR⟩)⟩

private theorem faceMapArrayAt_loads {p : BitVec 64} {es : List FaceMapEntryModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FaceMapArrayAt p es ⋆ R) m) (k : BitVec 64) (hk : k.toNat < es.length) :
    let e := es[k.toNat]'hk
    let q := p + k * 32#64
    e.originShell < 2 ^ 32 ∧ e.originFace < 2 ^ 32 ∧ e.inOther < 2 ^ 32 ∧ e.kept < 2 ^ 32 ∧
    e.outFace < 2 ^ 32 ∧ e.flipOrient < 2 ^ 32 ∧ e.uvLoopsOk < 2 ^ 32 ∧ e.noCrossOk < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 e.originShell) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 e.originFace) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 e.inOther) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 e.kept) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 e.outFace) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 e.flipOrient) ∧
    loadVal m i32 (q + 24#64) = some (BitVec.ofNat 32 e.uvLoopsOk) ∧
    loadVal m i32 (q + 28#64) = some (BitVec.ofNat 32 e.noCrossOk) := by
  dsimp only
  rw [bv64_ptr_mul32]
  rw [array32_split FaceMapEntryAt FaceMapArrayAt (fun _ => rfl) (fun _ _ _ => rfl) es k.toNat hk,
    sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨mE, mR, hd, hu, ⟨h0, h1, h2, h3, h4, h5, h6, h7, hArr⟩, hmR⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    loadVal_array8_i32 (sep_iff.mpr ⟨mE, mR, hd, hu, hArr, hmR⟩)⟩

/-! ## Private Entry Predicates & Loop Step Helpers -/

private def UvFaceEntryOk (opNat : Nat) (entries : List FaceMapEntryModel)
    (j : Nat) (hjL : j < entries.length) : Prop :=
  let e := entries[j]'hjL
  e.originShell ≤ 1 ∧ e.inOther ≤ 3 ∧ e.kept ≤ 1 ∧ e.flipOrient ≤ 1 ∧
  e.uvLoopsOk = 1 ∧ e.noCrossOk = 1 ∧
  (e.kept = 1 → e.outFace = ((entries.take j).filter fun x => x.kept == 1).length) ∧
  (e.kept = 1 ↔
    match opNat with
    | 0 => e.inOther = 0 ∨ (e.inOther = 2 ∧ e.originShell = 0)
    | 1 => e.inOther = 1 ∨ (e.inOther = 2 ∧ e.originShell = 0)
    | _ => (e.originShell = 0 ∧ (e.inOther = 0 ∨ e.inOther = 3)) ∨
           (e.originShell = 1 ∧ e.inOther = 1)) ∧
  (e.flipOrient = 1 ↔ opNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1)

private def SheetMapEntryOk (opNat nA : Nat) (entries : List SheetMapEntryModel)
    (j : Nat) (hjL : j < entries.length) : Prop :=
  let e := entries[j]'hjL
  (j < nA → e.originShell = 0 ∧ e.originSheet = j) ∧
  (nA ≤ j → e.originShell = 1 ∧ e.originSheet = j - nA) ∧
  e.inOther ≤ 1 ∧ e.kept ≤ 1 ∧ e.flipOrient ≤ 1 ∧
  e.rayInA ≤ 1 ∧ e.rayInC ≤ 1 ∧
  e.rayInA = (if e.originShell = 0 then 1 else e.inOther) ∧
  decide (e.rayInC = 1) =
    regOpBitBool opNat (decide (e.rayInA = 1))
      (decide ((if e.originShell = 0 then e.inOther else 1) = 1)) ∧
  (e.kept = 1 → e.outSheet = ((entries.take j).filter fun x => x.kept == 1).length) ∧
  (e.kept = 1 ↔
    match opNat with
    | 0 => e.inOther = 0
    | 1 => e.inOther = 1
    | _ => if e.originShell = 0 then e.inOther = 0 else e.inOther = 1) ∧
  (e.flipOrient = 1 ↔ opNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1)

private theorem outCnt_add1_toNat {α : Type} {p : α → Bool} {xs : List α}
    {outCnt i : BitVec 64} (hiLt : i.toNat < xs.length) (hLen56 : xs.length < 2 ^ 56)
    (hOutEq : outCnt.toNat = ((xs.take i.toNat).filter p).length) :
    (outCnt + 1#64).toNat = outCnt.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_trans
    (Nat.succ_lt_succ (Nat.lt_of_le_of_lt (hOutEq ▸
      Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)) hiLt))
    (Nat.lt_trans (Nat.succ_lt_succ hLen56) (by decide)))

private theorem uv_step_inv {opNat : Nat} {entries : List FaceMapEntryModel}
    {outCnt outNxt i : BitVec 64}
    (hiLt : i.toNat < entries.length) (hLen56 : entries.length < 2 ^ 56)
    (hOutEq : outCnt.toNat = ((entries.take i.toNat).filter fun e => e.kept == 1).length)
    (hOutN : outNxt.toNat =
      outCnt.toNat + (if (entries[i.toNat]'hiLt).kept == 1 then 1 else 0))
    (hOkCur : ∀ (j : Nat), j < i.toNat → ∀ (hjL : j < entries.length),
      UvFaceEntryOk opNat entries j hjL)
    (hOkI : UvFaceEntryOk opNat entries i.toNat hiLt) :
    entries.length - (i + 1#64).toNat < entries.length - i.toNat ∧
    (i + 1#64).toNat ≤ entries.length ∧
    outNxt.toNat = ((entries.take (i + 1#64).toNat).filter fun e => e.kept == 1).length ∧
    ∀ (j : Nat), j < (i + 1#64).toNat → ∀ (hjL : j < entries.length),
      UvFaceEntryOk opNat entries j hjL := by
  have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ hiLt)
      (Nat.lt_trans (Nat.succ_lt_succ hLen56) (by decide)))
  refine ⟨hi1 ▸ Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _), hi1 ▸ hiLt, ?_, fun j hj hjL => ?_⟩
  · rw [hi1, filter_take_succ_len _ entries i.toNat hiLt, ← hOutEq]; exact hOutN
  · rw [hi1] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hOkCur j hlt hjL
    · exact hOkI

private theorem sheet_step_inv {opNat nA : Nat} {entries : List SheetMapEntryModel}
    {outCnt outNxt anyOut' i : BitVec 64}
    (hiLt : i.toNat < entries.length) (hLen56 : entries.length < 2 ^ 56)
    (hOutEq : outCnt.toNat = ((entries.take i.toNat).filter fun e => e.kept == 1).length)
    (hOutN : outNxt.toNat =
      outCnt.toNat + (if (entries[i.toNat]'hiLt).kept == 1 then 1 else 0))
    (hOutAnyNxt : anyOut' ≠ 0#64 ↔ ∃ x ∈ entries.take (i.toNat + 1), x.inOther = 0)
    (hOkCur : ∀ (j : Nat), j < i.toNat → ∀ (hjL : j < entries.length),
      SheetMapEntryOk opNat nA entries j hjL)
    (hOkI : SheetMapEntryOk opNat nA entries i.toNat hiLt) :
    entries.length - (i + 1#64).toNat < entries.length - i.toNat ∧
    (i + 1#64).toNat ≤ entries.length ∧
    outNxt.toNat = ((entries.take (i + 1#64).toNat).filter fun e => e.kept == 1).length ∧
    (anyOut' ≠ 0#64 ↔ ∃ x ∈ entries.take (i + 1#64).toNat, x.inOther = 0) ∧
    ∀ (j : Nat), j < (i + 1#64).toNat → ∀ (hjL : j < entries.length),
      SheetMapEntryOk opNat nA entries j hjL := by
  have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ hiLt)
      (Nat.lt_trans (Nat.succ_lt_succ hLen56) (by decide)))
  refine ⟨hi1 ▸ Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _), hi1 ▸ hiLt, ?_,
    hi1 ▸ hOutAnyNxt, fun j hj hjL => ?_⟩
  · rw [hi1, filter_take_succ_len _ entries i.toNat hiLt, ← hOutEq]; exact hOutN
  · rw [hi1] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hOkCur j hlt hjL
    · exact hOkI

private theorem sheet_any_out_step {entries : List SheetMapEntryModel}
    {i anyOut anyOut' : BitVec 64}
    (hiLt : i.toNat < entries.length)
    (hCur : anyOut ≠ 0#64 ↔ ∃ x ∈ entries.take i.toNat, x.inOther = 0)
    (hStep : anyOut' ≠ 0#64 ↔ (anyOut ≠ 0#64) ∨ (entries[i.toNat]'hiLt).inOther = 0) :
    anyOut' ≠ 0#64 ↔ ∃ x ∈ entries.take (i.toNat + 1), x.inOther = 0 := by
  rw [exists_take_succ_iff hiLt, hStep, ← hCur]

/-! ## 1. `brep_check_uv_face_cover_wp` (`5`) -/

public theorem brep_check_uv_face_cover_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckUvFaceCoverSpec xs m Q X →
      Func.wp Γ brep_check_uv_face_cover.body xs m Q X := by
  dsimp [brep_check_uv_face_cover]
  rintro ⟨op, fmapPtr, nFmap, nFacesC, ⟨⟩⟩ m Q X ⟨entries, R, hLen, hLen56, hm, hQ⟩
  have hFail : Q (6#64, ()) m := hQ 6#64 (Or.inr rfl) fun h => absurd h (by decide)
  unfold Func.wp brep_check_uv_face_cover_body
  fguard_ok hFail => hopLe
  fguard_ok hFail => hnFmapNe
  have hFmapPos := bv64_pos_of_ne hnFmapNe
  fsteps_straight
  refine wp_join_state_pure (fun () => ()) (fun _ => op.toNat = 0 → 0 < nFacesC.toNat)
    (fun _Ju _ hUnionPos => ?_) (fun Ju hJu => ?_)
  · dsimp only [Blocks.get_here]
    fsteps_straight
    refine wp_while_record_pure
      (fun (st : BitVec 64 × BitVec 64) => (st.1, st.2, ()))
      (fun st => entries.length - st.2.toNat)
      (fun (outCnt, i) =>
        i.toNat ≤ entries.length ∧
        outCnt.toNat = ((entries.take i.toNat).filter fun e => e.kept == 1).length ∧
        ∀ (j : Nat) (hj : j < i.toNat) (hjL : j < entries.length),
          UvFaceEntryOk op.toNat entries j hjL)
      (fun J hJ => by
        fsteps_straight
        exact hJ (0#64, 0#64) ⟨Nat.zero_le _, rfl, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩)
      (fun J ⟨outCnt, i⟩ ⟨hiLe, hOutEq, hOkCur⟩ ih => ?_)
    dsimp only [Blocks.get_here]
    fsteps_straight
    refine wp_jnz_ult (fun hiLtRaw => ?_) (fun hiGeRaw => ?_)
    · have hiLt : i.toNat < entries.length := hLen ▸ hiLtRaw
      have hOut1 := outCnt_add1_toNat hiLt hLen56 hOutEq
      rcases faceMapArrayAt_loads hm i hiLt with
        ⟨hSh32, _, hCls32, hKp32, hOut32, hFl32, hUv32, hNc32,
          hLdSh, _, hLdCls, hLdKp, hLdOut, hLdFl, hLdUv, hLdNc⟩
      let e := entries[i.toNat]'hiLt
      fsteps_straight; apply wp_load32_m hLdSh
      fsteps_straight; apply wp_load32_m hLdCls
      fsteps_straight; apply wp_load32_m hLdKp
      fsteps_straight; apply wp_load32_m hLdFl
      fguard_ok hFail => hShLe0
      fguard_ok hFail => hClsLe0
      fguard_ok hFail => hKpLe0
      fguard_ok hFail => hFlLe0
      fsteps_straight; apply wp_load32_m hLdUv
      fguard_ok hFail => hUvEq0
      fsteps_straight; apply wp_load32_m hLdNc
      fguard_ok hFail => hNcEq0
      have hShLe := zext32_le hSh32 hShLe0
      have hClsLe := zext32_le hCls32 hClsLe0
      have hKpLe := zext32_le hKp32 hKpLe0
      have hFlLe := zext32_le hFl32 hFlLe0
      have hUv1 := bv32_eq_nat hUv32 (by decide) hUvEq0
      have hNc1 := bv32_eq_nat hNc32 (by decide) hNcEq0
      let uvRuleK : Prop :=
        match op.toNat with
        | 0 => e.inOther = 0 ∨ (e.inOther = 2 ∧ e.originShell = 0)
        | 1 => e.inOther = 1 ∨ (e.inOther = 2 ∧ e.originShell = 0)
        | _ => (e.originShell = 0 ∧ (e.inOther = 0 ∨ e.inOther = 3)) ∨
               (e.originShell = 1 ∧ e.inOther = 1)
      let uvRuleF : Prop := op.toNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1
      fsteps_straight
      refine wp_join_state_pure (fun (st : BitVec 64 × BitVec 64) => (st.1, st.2, ()))
        (fun (wk, wf) => (wk = 0#64 ∨ wk = 1#64) ∧ (wf = 0#64 ∨ wf = 1#64) ∧
          (wk = 1#64 ↔ uvRuleK) ∧ (wf = 1#64 ↔ uvRuleF))
        (fun _J ⟨wk, wf⟩ ⟨hwk, hwf, hwkIff, hwfIff⟩ => ?_) (fun Jw hJw => ?_)
      · dsimp only [Blocks.get_here]
        fguard_ok hFail => hKpEqRaw
        fguard_ok hFail => hFlEqRaw
        have hKpIff := zext32_iff_of_bit hKp32 hwk hKpEqRaw hwkIff
        have hFlIff := zext32_iff_of_bit hFl32 hwf hFlEqRaw hwfIff
        fsteps_straight
        refine wp_join_state_pure (fun x => (x, ()))
          (fun outNxt =>
            outNxt.toNat = outCnt.toNat + (if e.kept == 1 then 1 else 0) ∧
            (e.kept = 1 → e.outFace = outCnt.toNat))
          (fun _ outNxt ⟨hOutN, hOutF⟩ => ?_) (fun Jo hJo => ?_)
        · dsimp only [Blocks.get_here]
          fsteps_straight
          have hst := uv_step_inv hiLt hLen56 hOutEq hOutN hOkCur
            ⟨hShLe, hClsLe, hKpLe, hFlLe, hUv1, hNc1,
              fun hk1 => (hOutF hk1).trans hOutEq, hKpIff, hFlIff⟩
          exact ih (outNxt, i + 1#64) hst.1 hst.2
        · fsteps_straight
          refine wp_jnz_zext_eq hKp32 (fun hKp1 => ?_) (fun hKpNe1 => ?_)
          · fsteps_straight; apply wp_load32_m hLdOut
            fguard_ok hFail => hOutEqRaw
            fsteps_straight
            exact hJo (outCnt + 1#64)
              ⟨by rw [hOut1, show (e.kept == 1) = true from beq_iff_eq.mpr hKp1]; rfl,
               fun _ => zext32_eq_toNat hOut32 hOutEqRaw⟩
          · have hKp0 := eq0_of_le1 hKpLe hKpNe1
            fsteps_straight
            exact hJo outCnt
              ⟨by rw [show (e.kept == 1) = false from by rw [hKp0]; rfl]; rfl,
               fun h => absurd (hKp0.symm.trans h) (by decide)⟩
      · fsteps_straight
        refine wp_jnz_eq (fun hop0 => ?_) (fun hopNe0 => ?_)
        · subst hop0
          have hF0 : (0#64 : BitVec 64) = 1#64 ↔ uvRuleF :=
            ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩
          fsteps_straight
          refine wp_join_state_pure (fun (st : BitVec 64 × BitVec 64) => (st.1, st.2, ()))
            (fun (wk, wf) => (wk = 0#64 ∨ wk = 1#64) ∧ wf = 0#64 ∧ (wk = 1#64 ↔ e.inOther = 0))
            (fun _ ⟨wk0, wf0⟩ ⟨hwk0, hwf0, hwk0Iff⟩ => ?_) (fun Jc hJc => ?_)
          · dsimp only [Blocks.get_here]; subst hwf0; fsteps_straight
            refine wp_join_fwd2 fun J2 hJ2 => ?_
            fsteps_straight
            refine wp_jnz_zext_eq hCls32 (fun hC2 => ?_) (fun hC2Ne => ?_)
            · fsteps_straight
              refine wp_jnz_zext_eq hSh32 (fun hS0 => ?_) (fun hS0Ne => ?_)
              · fsteps_straight
                exact hJ2 1#64 0#64 (hJw (1#64, 0#64) ⟨Or.inr rfl, Or.inl rfl,
                  ⟨fun _ => Or.inr ⟨hC2, hS0⟩, fun _ => rfl⟩, hF0⟩)
              · fsteps_straight
                exact hJ2 wk0 0#64 (hJw (wk0, 0#64) ⟨hwk0, Or.inl rfl,
                  uv_cls_or_copl hwk0Iff fun h2 => hS0Ne h2.2, hF0⟩)
            · fsteps_straight
              exact hJ2 wk0 0#64 (hJw (wk0, 0#64) ⟨hwk0, Or.inl rfl,
                uv_cls_or_copl hwk0Iff fun h2 => hC2Ne h2.1, hF0⟩)
          · fsteps_straight
            refine wp_jnz_zext_eq hCls32 (fun hC0 => ?_) (fun hC0Ne => ?_)
            · fsteps_straight
              exact hJc (1#64, 0#64) ⟨Or.inr rfl, rfl, ⟨fun _ => hC0, fun _ => rfl⟩⟩
            · fsteps_straight
              exact hJc (0#64, 0#64) ⟨Or.inl rfl, rfl,
                ⟨fun h => absurd h (by decide), fun h => False.elim (hC0Ne h)⟩⟩
        · fsteps_straight
          refine wp_join_fwd2 fun J2 hJ2 => ?_
          fsteps_straight
          refine wp_jnz_eq (fun hop1 => ?_) (fun hopNe1 => ?_)
          · subst hop1
            have hF1 : (0#64 : BitVec 64) = 1#64 ↔ uvRuleF :=
              ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩
            fsteps_straight
            refine wp_join_state_pure (fun (st : BitVec 64 × BitVec 64) => (st.1, st.2, ()))
              (fun (wk, wf) => (wk = 0#64 ∨ wk = 1#64) ∧ wf = 0#64 ∧ (wk = 1#64 ↔ e.inOther = 1))
              (fun _ ⟨wk0, wf0⟩ ⟨hwk0, hwf0, hwk0Iff⟩ => ?_) (fun Jc hJc => ?_)
            · dsimp only [Blocks.get_here]; subst hwf0; fsteps_straight
              refine wp_join_fwd2 fun J3 hJ3 => ?_
              fsteps_straight
              refine wp_jnz_zext_eq hCls32 (fun hC2 => ?_) (fun hC2Ne => ?_)
              · fsteps_straight
                refine wp_jnz_zext_eq hSh32 (fun hS0 => ?_) (fun hS0Ne => ?_)
                · fsteps_straight
                  exact hJ3 1#64 0#64 (hJ2 1#64 0#64 (hJw (1#64, 0#64) ⟨Or.inr rfl, Or.inl rfl,
                    ⟨fun _ => Or.inr ⟨hC2, hS0⟩, fun _ => rfl⟩, hF1⟩))
                · fsteps_straight
                  exact hJ3 wk0 0#64 (hJ2 wk0 0#64 (hJw (wk0, 0#64) ⟨hwk0, Or.inl rfl,
                    uv_cls_or_copl hwk0Iff fun h2 => hS0Ne h2.2, hF1⟩))
              · fsteps_straight
                exact hJ3 wk0 0#64 (hJ2 wk0 0#64 (hJw (wk0, 0#64) ⟨hwk0, Or.inl rfl,
                  uv_cls_or_copl hwk0Iff fun h2 => hC2Ne h2.1, hF1⟩))
            · fsteps_straight
              refine wp_jnz_zext_eq hCls32 (fun hC1 => ?_) (fun hC1Ne => ?_)
              · fsteps_straight
                exact hJc (1#64, 0#64) ⟨Or.inr rfl, rfl, ⟨fun _ => hC1, fun _ => rfl⟩⟩
              · fsteps_straight
                exact hJc (0#64, 0#64) ⟨Or.inl rfl, rfl,
                  ⟨fun h => absurd h (by decide), fun h => False.elim (hC1Ne h)⟩⟩
          · have hop2 := bv64_op2_of_le2 hopLe hopNe0 hopNe1
            subst hop2
            fsteps_straight
            refine wp_join_fwd2 fun J3 hJ3 => ?_
            fsteps_straight
            refine wp_jnz_zext_eq hSh32 (fun hS0 => ?_) (fun hS0Ne => ?_)
            · have hF2 : (0#64 : BitVec 64) = 1#64 ↔ uvRuleF :=
                ⟨fun h => absurd h (by decide),
                  fun h => absurd (hS0.symm.trans h.2.1) (by decide)⟩
              fsteps_straight
              refine wp_join_fwd2 fun J4 hJ4 => ?_
              have hEnd (wk wf : BitVec 64) h := hJ4 wk wf (hJ3 wk wf (hJ2 wk wf (hJw (wk, wf) h)))
              fsteps_straight
              refine wp_jnz_zext_eq hCls32 (fun hC0 => ?_) (fun hC0Ne => ?_)
              · fsteps_straight
                exact hEnd 1#64 0#64 ⟨Or.inr rfl, Or.inl rfl,
                  ⟨fun _ => Or.inl ⟨hS0, Or.inl hC0⟩, fun _ => rfl⟩, hF2⟩
              · fsteps_straight
                refine wp_jnz_zext_eq hCls32 (fun hC3 => ?_) (fun hC3Ne => ?_)
                · fsteps_straight
                  exact hEnd 1#64 0#64 ⟨Or.inr rfl, Or.inl rfl,
                    ⟨fun _ => Or.inl ⟨hS0, Or.inr hC3⟩, fun _ => rfl⟩, hF2⟩
                · fsteps_straight
                  exact hEnd 0#64 0#64 ⟨Or.inl rfl, Or.inl rfl,
                    ⟨fun h => absurd h (by decide), fun h => False.elim (h.elim
                      (fun hL => hL.2.elim hC0Ne hC3Ne)
                      (fun hR => absurd (hS0.symm.trans hR.1) (by decide)))⟩, hF2⟩
            · have hS1 := eq1_of_le1 hShLe hS0Ne
              fsteps_straight
              refine wp_join_fwd2 fun J4 hJ4 => ?_
              have hEnd (wk wf : BitVec 64) h := hJ4 wk wf (hJ3 wk wf (hJ2 wk wf (hJw (wk, wf) h)))
              fsteps_straight
              refine wp_jnz_zext_eq hCls32 (fun hC1 => ?_) (fun hC1Ne => ?_)
              · fsteps_straight
                exact hEnd 1#64 1#64 ⟨Or.inr rfl, Or.inr rfl,
                  ⟨fun _ => Or.inr ⟨hS1, hC1⟩, fun _ => rfl⟩,
                  ⟨fun _ => ⟨rfl, hS1, hC1⟩, fun _ => rfl⟩⟩
              · fsteps_straight
                exact hEnd 0#64 0#64 ⟨Or.inl rfl, Or.inl rfl,
                  ⟨fun h => absurd h (by decide), fun h => False.elim (h.elim
                    (fun hL => absurd (hS1.symm.trans hL.1) (by decide))
                    (fun hR => hC1Ne hR.2))⟩,
                  ⟨fun h => absurd h (by decide), fun h => False.elim (hC1Ne h.2.2)⟩⟩
    · fguard_ok hFail => hOutC
      fsteps_straight
      exact hQ 1#64 (Or.inl rfl) fun _ => by
        have hiEq : i.toNat = entries.length := Nat.le_antisymm hiLe (hLen ▸ hiGeRaw)
        have hFiltEq : (entries.filter fun e => e.kept == 1).length = nFacesC.toNat := by
          rw [← hOutC, hOutEq, hiEq, List.take_length]
        exact ⟨hopLe, hFmapPos, hUnionPos, hFiltEq, fun j hj => hOkCur j (hiEq ▸ hj) hj⟩
  · fsteps_straight
    refine wp_jnz_eq (fun _ => ?_) (fun hopNe0 => ?_)
    · fguard_ok hFail => hncNe
      fsteps_straight
      exact hJu () fun _ => bv64_pos_of_ne hncNe
    · fsteps_straight
      exact hJu () fun h => absurd (BitVec.eq_of_toNat_eq h) hopNe0

#assert_std3 brep_check_uv_face_cover_wp

/-! ## 2. `brep_check_disjoint_sheet_map_wp` (`3`) -/

public theorem brep_check_disjoint_sheet_map_wp (Γ : Env)
    (hBit : Γ.Has "brep_check_regop_bit" brepCheckRegopBitSpec) :
    ∀ xs m Q X, brepCheckDisjointSheetMapSpec xs m Q X →
      Func.wp Γ brep_check_disjoint_sheet_map.body xs m Q X := by
  dsimp [brep_check_disjoint_sheet_map]
  rintro ⟨op, mapPtr, nMap, nSheetsA, nSheetsB, nSheetsC, ⟨⟩⟩ m Q X
    ⟨entries, R, hLen, hLen56, hm, hQ⟩
  have hFail : Q (6#64, ()) m := hQ 6#64 (Or.inr rfl) fun h => absurd h (by decide)
  unfold Func.wp brep_check_disjoint_sheet_map_body
  fguard_ok hFail => hopLe
  fguard_ok hFail => hnMapNe
  fguard_ok hFail => hnANe
  fguard_ok hFail => hnBNe
  fguard_ok hFail => hALe
  fguard_ok hFail => hBLe
  have hMapPos := bv64_pos_of_ne hnMapNe
  have hAPos := bv64_pos_of_ne hnANe
  have hBPos := bv64_pos_of_ne hnBNe
  fsteps_straight
  refine wp_join_state_pure (fun () => ()) (fun _ => op.toNat = 0 → 0 < nSheetsC.toNat)
    (fun _Ju _ hUnionPos => ?_) (fun Ju hJu => ?_)
  · dsimp only [Blocks.get_here]
    fguard_ok hFail => hMapEqRaw
    have hMapEqSum : entries.length = nSheetsA.toNat + nSheetsB.toNat := by
      have h1 := congrArg BitVec.toNat hMapEqRaw
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.add_le_add hALe hBLe) (by decide))] at h1
      exact hLen.trans h1
    fsteps_straight
    refine wp_while_record_pure
      (fun (st : BitVec 64 × BitVec 64 × BitVec 64) => (st.1, st.2.1, st.2.2, ()))
      (fun st => entries.length - st.2.2.toNat)
      (fun (outCnt, anyOut, i) =>
        i.toNat ≤ entries.length ∧
        outCnt.toNat = ((entries.take i.toNat).filter fun e => e.kept == 1).length ∧
        (anyOut ≠ 0#64 ↔ ∃ x ∈ entries.take i.toNat, x.inOther = 0) ∧
        ∀ (j : Nat) (hj : j < i.toNat) (hjL : j < entries.length),
          SheetMapEntryOk op.toNat nSheetsA.toNat entries j hjL)
      (fun J hJ => by
        fsteps_straight
        exact hJ (0#64, 0#64, 0#64) ⟨Nat.zero_le _, rfl,
          ⟨fun h => absurd rfl h, fun ⟨_, hx, _⟩ => nomatch hx⟩,
          fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩)
      (fun J ⟨outCnt, anyOut, i⟩ ⟨hiLe, hOutEq, hOutAnyCur, hOkCur⟩ ih => ?_)
    dsimp only [Blocks.get_here]
    fsteps_straight
    refine wp_jnz_ult (fun hiLtRaw => ?_) (fun hiGeRaw => ?_)
    · have hiLt : i.toNat < entries.length := hLen ▸ hiLtRaw
      have hOut1 := outCnt_add1_toNat hiLt hLen56 hOutEq
      rcases sheetMapArrayAt_loads hm i hiLt with
        ⟨hSh32, hIdx32, hOth32, hKp32, hOut32, hFl32, hRa32, hRc32,
          hLdSh, hLdIdx, hLdOth, hLdKp, hLdOut, hLdFl, hLdRa, hLdRc⟩
      let e := entries[i.toNat]'hiLt
      fsteps_straight; apply wp_load32_m hLdSh
      fsteps_straight; apply wp_load32_m hLdIdx
      fsteps_straight; apply wp_load32_m hLdOth
      fsteps_straight; apply wp_load32_m hLdKp
      fsteps_straight; apply wp_load32_m hLdFl
      fguard_ok hFail => hOthLe0
      fguard_ok hFail => hKpLe0
      fguard_ok hFail => hFlLe0
      have hOthLe := zext32_le hOth32 hOthLe0
      have hKpLe := zext32_le hKp32 hKpLe0
      have hFlLe := zext32_le hFl32 hFlLe0
      fsteps_straight
      -- Join 1: shell/sheet ordering check
      refine wp_join_state_pure (fun () => ())
        (fun _ => e.originShell ≤ 1 ∧
          (i.toNat < nSheetsA.toNat → e.originShell = 0 ∧ e.originSheet = i.toNat) ∧
          (nSheetsA.toNat ≤ i.toNat →
            e.originShell = 1 ∧ e.originSheet = i.toNat - nSheetsA.toNat))
        (fun _J0 _ ⟨hShLe, hOrdA, hOrdB⟩ => ?_) (fun J0 hJ0 => ?_)
      · dsimp only [Blocks.get_here]
        fsteps_straight
        -- Join 1b: any_outside flag update
        refine wp_join_state_pure (fun x => (x, ()))
          (fun anyOut' => anyOut' ≠ 0#64 ↔ ∃ x ∈ entries.take (i.toNat + 1), x.inOther = 0)
          (fun _Ja anyOut' hOutAnyNxt => ?_) (fun Ja hJa => ?_)
        · dsimp only [Blocks.get_here]
          let shRuleK : Prop :=
            match op.toNat with
            | 0 => e.inOther = 0
            | 1 => e.inOther = 1
            | _ => if e.originShell = 0 then e.inOther = 0 else e.inOther = 1
          let shRuleF : Prop := op.toNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1
          fsteps_straight
          -- Join 2: want_kept, want_flip
          refine wp_join_state_pure (fun (st : BitVec 64 × BitVec 64) => (st.1, st.2, ()))
            (fun (wk, wf) => (wk = 0#64 ∨ wk = 1#64) ∧ (wf = 0#64 ∨ wf = 1#64) ∧
              (wk = 1#64 ↔ shRuleK) ∧ (wf = 1#64 ↔ shRuleF))
            (fun _J1 ⟨wk, wf⟩ ⟨hwk, hwf, hwkIff, hwfIff⟩ => ?_) (fun J1 hJ1 => ?_)
          · dsimp only [Blocks.get_here]
            fguard_ok hFail => hKpEqRaw
            fguard_ok hFail => hFlEqRaw
            have hKpIff := zext32_iff_of_bit hKp32 hwk hKpEqRaw hwkIff
            have hFlIff := zext32_iff_of_bit hFl32 hwf hFlEqRaw hwfIff
            fsteps_straight
            -- Join 3: if (kept == 1) check out_sheet == outCnt; outCnt++
            refine wp_join_state_pure (fun x => (x, ()))
              (fun outNxt =>
                outNxt.toNat = outCnt.toNat + (if e.kept == 1 then 1 else 0) ∧
                (e.kept = 1 → e.outSheet = outCnt.toNat))
              (fun _J2 outNxt ⟨hOutN, hOutS⟩ => ?_) (fun J2 hJ2 => ?_)
            · dsimp only [Blocks.get_here]
              fsteps_straight; apply wp_load32_m hLdRa
              fsteps_straight; apply wp_load32_m hLdRc
              fsteps_straight
              -- Join 4: exp_ra = (sh == 0) ? 1 : in_oth
              refine wp_join_state_pure (fun x => (x, ()))
                (fun expRa => expRa.toNat = if e.originShell = 0 then 1 else e.inOther)
                (fun _J3 expRa hExpRa => ?_) (fun J3 hJ3 => ?_)
              · dsimp only [Blocks.get_here]
                fguard_ok hFail => hRaEqRaw
                have hRaEq : e.rayInA = if e.originShell = 0 then 1 else e.inOther :=
                  (zext32_eq_toNat hRa32 hRaEqRaw).trans hExpRa
                fsteps_straight
                -- Join 5: rb = (sh == 0) ? in_oth : 1
                refine wp_join_state_pure (fun x => (x, ()))
                  (fun rb => rb.toNat = if e.originShell = 0 then e.inOther else 1)
                  (fun _J4 rb hRb => ?_) (fun J4 hJ4 => ?_)
                · dsimp only [Blocks.get_here]
                  fsteps_straight
                  apply wp_call_of_spec; apply hBit; dsimp only [vals, Arg.val]
                  intro rc hrc hiff
                  rcases hrc with rfl | rfl
                  · have hbitOk := hiff.mp rfl
                    rw [bv32_zext64_toNat_m _ hRa32, hRb, bv32_zext64_toNat_m _ hRc32] at hbitOk
                    fsteps_straight; refine wp_jnz_ne_1 ?_; fsteps_straight
                    have hst := sheet_step_inv hiLt hLen56 hOutEq hOutN hOutAnyNxt hOkCur
                      ⟨hOrdA, hOrdB, hOthLe, hKpLe, hFlLe, hbitOk.2.1, hbitOk.2.2.2.1,
                        hRaEq, hbitOk.2.2.2.2, fun hk1 => (hOutS hk1).trans hOutEq, hKpIff, hFlIff⟩
                    exact ih (outNxt, anyOut', i + 1#64) hst.1 hst.2
                  · fsteps_straight; refine wp_jnz_ne_6 ?_; fsteps_straight; exact hFail
                · fsteps_straight
                  refine wp_jnz_zext_eq hSh32 (fun hSh0 => ?_) (fun hShNe0 => ?_)
                  · fsteps_straight
                    exact hJ4 _ (by rw [bv32_zext64_toNat_m _ hOth32, hSh0]; rfl)
                  · fsteps_straight
                    exact hJ4 _ (by
                      rw [ite_eq_right fun (h : e.originShell = 0) => absurd h hShNe0]; rfl)
              · fsteps_straight
                refine wp_jnz_zext_eq hSh32 (fun hSh0 => ?_) (fun hShNe0 => ?_)
                · fsteps_straight; exact hJ3 _ (by rw [hSh0]; rfl)
                · fsteps_straight
                  exact hJ3 _ (by rw [bv32_zext64_toNat_m _ hOth32,
                    ite_eq_right fun (h : e.originShell = 0) => absurd h hShNe0])
            · fsteps_straight
              refine wp_jnz_zext_eq hKp32 (fun hKp1 => ?_) (fun hKpNe1 => ?_)
              · fsteps_straight; apply wp_load32_m hLdOut
                fguard_ok hFail => hOutEqRaw
                fsteps_straight
                exact hJ2 (outCnt + 1#64)
                  ⟨by rw [hOut1, show (e.kept == 1) = true from beq_iff_eq.mpr hKp1]; rfl,
                   fun _ => zext32_eq_toNat hOut32 hOutEqRaw⟩
              · have hKp0 := eq0_of_le1 hKpLe hKpNe1
                fsteps_straight
                exact hJ2 outCnt
                  ⟨by rw [show (e.kept == 1) = false from by rw [hKp0]; rfl]; rfl,
                   fun h => absurd (hKp0.symm.trans h) (by decide)⟩
          · have hF01 : ∀ (k : BitVec 64), k.toNat ≠ 2 →
                ((0#64 : BitVec 64) = 1#64 ↔ k.toNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1) :=
              fun _ hk => ⟨fun h => absurd h (by decide), fun h => False.elim (hk h.1)⟩
            fsteps_straight
            refine wp_jnz_eq (fun hop0 => ?_) (fun hopNe0 => ?_)
            · subst hop0
              fsteps_straight
              have hi := zext32_bit_inv hOthLe
              exact hJ1 (_, 0#64) ⟨hi.1, Or.inl rfl, hi.2, hF01 0#64 (by decide)⟩
            · fsteps_straight
              refine wp_join_fwd2 fun J2 hJ2 => ?_
              fsteps_straight
              refine wp_jnz_eq (fun hop1 => ?_) (fun hopNe1 => ?_)
              · subst hop1
                fsteps_straight
                have hi := zext32_bit_id hOthLe
                exact hJ2 _ 0#64 (hJ1 (_, 0#64) ⟨hi.1, Or.inl rfl, hi.2, hF01 1#64 (by decide)⟩)
              · have hop2 := bv64_op2_of_le2 hopLe hopNe0 hopNe1
                subst hop2
                fsteps_straight
                refine wp_join_fwd2 fun J3 hJ3 => ?_
                fsteps_straight
                refine wp_jnz_zext_eq hSh32 (fun hSh0 => ?_) (fun hShNe0 => ?_)
                · fsteps_straight
                  have hi := zext32_bit_inv hOthLe
                  exact hJ3 _ 0#64 (hJ2 _ 0#64 (hJ1
                    (1#64 - BitVec.zeroExtend 64 (BitVec.ofNat 32 e.inOther), 0#64)
                    ⟨hi.1, Or.inl rfl,
                      by dsimp only [shRuleK]; rw [hSh0]; exact hi.2,
                      ⟨fun h => absurd h (by decide),
                        fun h => absurd (hSh0.symm.trans h.2.1) (by decide)⟩⟩))
                · have hSh1 := eq1_of_le1 hShLe hShNe0
                  fsteps_straight
                  have hi := zext32_bit_id hOthLe
                  exact hJ3 _ _ (hJ2 _ _ (hJ1
                    (BitVec.zeroExtend 64 (BitVec.ofNat 32 e.inOther),
                      BitVec.zeroExtend 64 (BitVec.ofNat 32 e.inOther))
                    ⟨hi.1, hi.1,
                      by dsimp only [shRuleK]; rw [hSh1]; exact hi.2,
                      by dsimp only [shRuleF]
                         exact hi.2.trans ⟨fun h => ⟨rfl, hSh1, h⟩, fun h => h.2.2⟩⟩))
        · fsteps_straight
          refine wp_jnz_zext_eq hOth32 (fun hOth0 => ?_) (fun hOthNe0 => ?_)
          · fsteps_straight
            exact hJa 1#64 (sheet_any_out_step hiLt hOutAnyCur
              ⟨fun _ => Or.inr hOth0, fun _ => by decide⟩)
          · fsteps_straight
            exact hJa anyOut (sheet_any_out_step hiLt hOutAnyCur
              ⟨fun h => Or.inl h, fun h => h.elim id (fun h0 => absurd h0 hOthNe0)⟩)
      · fsteps_straight
        refine wp_jnz_ult (fun hiLtA => ?_) (fun hiGeA => ?_)
        · fguard_ok hFail => hSh0Raw
          fguard_ok hFail => hIdxRaw
          have hSh0 : e.originShell = 0 := zext32_eq_toNat hSh32 hSh0Raw
          have hIdxEq := zext32_eq_toNat hIdx32 hIdxRaw
          fsteps_straight
          exact hJ0 () ⟨hSh0 ▸ Nat.zero_le 1, fun _ => ⟨hSh0, hIdxEq⟩,
            fun h => absurd hiLtA (Nat.not_lt_of_ge h)⟩
        · fguard_ok hFail => hSh1Raw
          fguard_ok hFail => hIdxRaw
          have hSh1 : e.originShell = 1 := zext32_eq_toNat hSh32 hSh1Raw
          have hIdxEq : e.originSheet = i.toNat - nSheetsA.toNat := by
            have h1 := zext32_eq_toNat hIdx32 hIdxRaw
            rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hiGeA)] at h1
          fsteps_straight
          exact hJ0 () ⟨hSh1 ▸ Nat.le_refl 1,
            fun h => absurd h (Nat.not_lt_of_ge hiGeA), fun _ => ⟨hSh1, hIdxEq⟩⟩
    · fguard_ok hFail => hAnyNe
      fguard_ok hFail => hOutC
      fsteps_straight
      exact hQ 1#64 (Or.inl rfl) fun _ => by
        have hiEq : i.toNat = entries.length := Nat.le_antisymm hiLe (hLen ▸ hiGeRaw)
        have hFiltEq : (entries.filter fun e => e.kept == 1).length = nSheetsC.toNat := by
          rw [← hOutC, hOutEq, hiEq, List.take_length]
        have hAnyOut : ∃ e ∈ entries, e.inOther = 0 := by
          rw [hiEq, List.take_length] at hOutAnyCur
          exact hOutAnyCur.mp hAnyNe
        exact ⟨hopLe, hMapPos, hAPos, hBPos, hUnionPos, hMapEqSum, hFiltEq,
          hAnyOut, fun j hj => hOkCur j (hiEq ▸ hj) hj⟩
  · fsteps_straight
    refine wp_jnz_eq (fun _ => ?_) (fun hopNe0 => ?_)
    · fguard_ok hFail => hncNe
      fsteps_straight
      exact hJu () fun _ => bv64_pos_of_ne hncNe
    · fsteps_straight
      exact hJu () fun h => absurd (BitVec.eq_of_toNat_eq h) hopNe0

#assert_std3 brep_check_disjoint_sheet_map_wp

/-! ## 3. Full `SegCert` for All `5` Stage-2a Proof-Carrying Boolean Verifiers -/

public theorem brepCertCheckV2SegCert :
    SegCert [] brepCertCheckV2_fns brepCertCheckV2Specs := by
  intro Γ _ hOwn
  have hBit : Γ.Has "brep_check_regop_bit" brepCheckRegopBitSpec :=
    hOwn.has (e := ⟨"brep_check_regop_bit", [i64, i64, i64, i64], [i64],
      brepCheckRegopBitSpec, false⟩)
      (by simp [brepCertCheckV2Specs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_check_regop_bit_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_check_bvh_cover_tree_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_check_disjoint_sheet_map_wp Γ hBit⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_check_ray_samples_all_wp Γ hBit⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_check_uv_face_cover_wp Γ⟩,
         trivial⟩

#assert_std3 brepCertCheckV2SegCert

end LeanQbe.T.Examples.BRep.Proofs
