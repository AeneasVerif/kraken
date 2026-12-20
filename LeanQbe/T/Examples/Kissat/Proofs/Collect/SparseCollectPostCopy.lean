/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPost
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.C0Ast
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Post-Copy Continuation Combinators & Proofs (`Proofs.Collect.SparseCollectPostCopy`)

Extracted from `kissat_sparse_collect_impl` so every module stays `<= 1,500` lines and every
declaration `<= 450` lines (`O(1)` head-step proofs).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Separation Tail Boxes & `O(1)` Head-Step Micro-Kit -/

private def PostCopyTailBox (hp : BitVec 64) (hC : FullHdr) (vsC : ArrVals)
    (arH : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hC.At hp) ⋆
    ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
      (vsC.set .arena arH) ⋆ R

private def PostCopyArTailBox (hp : BitVec 64) (hC : FullHdr) (vsC : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hC.At hp) ⋆
    ArrSet hC (sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))) vsC ⋆ R

private theorem sc_sep_open_ar (H A Rest R : Mem 64 → Prop) :
    (H ⋆ ((A ⋆ emp) ⋆ Rest) ⋆ R) = (A ⋆ (H ⋆ Rest ⋆ R)) := by
  rw [sep_emp, ← sep_assoc H A Rest, sep_comm H A, sep_assoc A H Rest,
    sep_assoc A (H ⋆ Rest) R]

private theorem sc_sep_open_avr (H A V RS Rest R : Mem 64 → Prop) :
    (H ⋆ ((A ⋆ (V ⋆ (RS ⋆ emp))) ⋆ Rest) ⋆ R) = (A ⋆ V ⋆ RS ⋆ (H ⋆ Rest ⋆ R)) := by
  rw [sep_emp, ← sep_assoc H (A ⋆ (V ⋆ RS)) Rest, sep_comm H (A ⋆ (V ⋆ RS)),
    sep_assoc (A ⋆ (V ⋆ RS)) H Rest, sep_assoc (A ⋆ (V ⋆ RS)) (H ⋆ Rest) R,
    ← sep_assoc A V RS]

private theorem sc_lt29 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 29 :=
  Nat.lt_of_lt_of_eq h (by decide)
private theorem sc_lt31 {n : Nat} (h : n < 2 ^ 29) : n < 0x80000000 := Nat.lt_trans h (by decide)
private theorem sc_lt32 {n : Nat} (h : n < 2 ^ 29) : n < 2 ^ 32 := Nat.lt_trans h (by decide)
private theorem sc_lt64 {n : Nat} (h : n < 2 ^ 29) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem sc_lt2x {a b : Nat} (h : a / 2 < b) : a < 2 * b :=
  Nat.mul_comm b 2 ▸ (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp h
private theorem sc_div2_lt {a b : Nat} (h : a < 2 * b) : a / 2 < b :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.mul_comm 2 b ▸ h)
private theorem sc_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem sc_tr32_ofNat (x : BitVec 64) : x.setWidth 32 = BitVec.ofNat 32 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
private theorem sc_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem sc_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem sc_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem sc_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt])
private theorem sc_ne_ff {n : Nat} (hn : n < 2 ^ 29) : BitVec.ofNat 32 n ≠ 0xFFFFFFFF#32 :=
  fun hff => absurd (congrArg BitVec.toNat hff) (by
    rw [bv32_ofNat_toNat (sc_lt32 hn)]
    exact Nat.ne_of_lt (Nat.lt_trans hn (by decide : 2 ^ 29 < (0xFFFFFFFF#32 : BitVec 32).toNat)))
private theorem sc_lg_zero {n : Nat} (hn : n < 2 ^ 29) :
    (BitVec.ofNat 32 n &&& 0x80000000#32) = 0#32 :=
  (bv32_lt_highbit_iff _).mp (by rw [bv32_ofNat_toNat (sc_lt32 hn)]; exact sc_lt31 hn)

section Kit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem sc_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem sc_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem sc_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem sc_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩

private theorem sc_zext {a : BitVec 32} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (a.setWidth 64, ())) m) : wp Γ Q X (qZext a k) m :=
  head_wp_zext (va := a) rfl (by decide) h
private theorem sc_add64_v {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (a + b, ())) m) : wp Γ Q X (qAdd (.var a) (.var b) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl h
private theorem sc_add64_i {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (a + b, ())) m) : wp Γ Q X (qAdd (.var a) (.imm b) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl h
private theorem sc_add32_i {a b : BitVec 32} {k : Tup Val [i32] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (a + b, ())) m) : wp Γ Q X (qAdd32 (.var a) (.imm b) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl h
private theorem sc_mul4 {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (a * 4#64, ())) m) : wp Γ Q X (qMul (.var a) (.imm 4#64) k) m :=
  head_wp_mul (va := a) (vb := 4#64) rfl rfl h
private theorem sc_idx {ar off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (ar + off * 4#64, ())) m) : wp Γ Q X (qIdx (.var ar) (.var off) k) m :=
  sc_mul4 <| sc_add64_v h
private theorem sc_trunc64 {a : BitVec 64} {k : Tup Val [i32] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (a.setWidth 32, ())) m) : wp Γ Q X (qTrunc a k) m :=
  head_wp_trunc (va := a) rfl (by decide) h

private theorem sc_jnz_ult64 {a b : BitVec 64} {e1 e2 : Expr Val Cont [i64]}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (qCmp .ult (.var a) (.var b) fun p => .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
private theorem sc_jnz_ult32 {a b : BitVec 32} {e1 e2 : Expr Val Cont [i64]}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (qCmp32 .ult (.var a) (.var b) fun p => .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
private theorem sc_jnz_eq64 {a b : Arg Val i64} {va vb : BitVec 64} {e1 e2 : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (h1 : va = vb → wp Γ Q X e1 m) (h2 : va ≠ vb → wp Γ Q X e2 m) :
    wp Γ Q X (qCmp .eq a b fun p => .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun h => h1 (by simpa using h))
    (fun h => h2 (by simpa using h))
private theorem sc_jnz_ne64 {a b : Arg Val i64} {va vb : BitVec 64} {e1 e2 : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb)
    (h1 : va ≠ vb → wp Γ Q X e1 m) (h2 : va = vb → wp Γ Q X e2 m) :
    wp Γ Q X (qCmp .ne a b fun p => .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl (fun h => h1 (by simpa using h))
    (fun h => h2 (by simpa using h))
private theorem sc_jnz_and32_ne0 {a : BitVec 32} {mask : BitVec 32} {e1 e2 : Expr Val Cont [i64]}
    (h1 : (a &&& mask) ≠ 0#32 → wp Γ Q X e1 m) (h2 : (a &&& mask) = 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (qAnd32 (.var a) (.imm mask) fun p =>
      qCmp32 .ne (.var p.1) (.imm 0#32) fun q => .jnz (.var q.1) e1 e2) m :=
  head_wp_and (va := a) (vb := mask) rfl rfl <| head_wp_cmp_ne (vb := 0#32) rfl rfl <|
    head_wp_jnz rfl (fun h => h1 (by simpa using h)) (fun h => h2 (by simpa using h))

end Kit

/-! ## 1. Post-Copy QBE AST Shorthands -/

export LeanQbe.T.Examples.Kissat.Proofs.Lib.C0Ast.Tup (qTrunc8 qSext8)

@[expose] public noncomputable def postCopyRsnCheckAst
    (arPtr valsPtr rsnsPtr cv src dst first_red : Val i64)
    (hdr0 nhdr ld_8 p_v : Val i32) (at_root : Val Ty.bool) (p_46 : Val i32)
    (Js : Cont [i32]) (Js_3 : Cont []) : Expr Val Cont [i64] :=
  qZext p_v fun p_48 =>
  qCmp .ult (Arg.var p_48.fst) (Arg.var cv) fun p_49 =>
  Expr.jnz (Arg.var p_49.fst)
    (qZext ld_8 fun p_50 =>
     qAdd (Arg.var valsPtr) (Arg.var p_50.fst) fun p_51 =>
     Expr.load i8 (Arg.var p_51.fst) fun ld_9 =>
     qTrunc8 (Arg.imm 0) fun p_52 =>
     qSext8 ld_9 fun p_53 =>
     qSext8 p_52.fst fun p_54 =>
     qCmp32 .sgt (Arg.var p_53.fst) (Arg.var p_54.fst) fun p_55 =>
     Expr.jnz (Arg.var p_55.fst)
       (qZext p_v fun p_56 =>
        qIdx (Arg.var rsnsPtr) (Arg.var p_56.fst) fun p_58 =>
        Expr.load i32 (Arg.var p_58.fst) fun ld_10 =>
        qZext ld_10 fun p_59 =>
        qCmp .eq (Arg.var p_59.fst) (Arg.var src) fun p_60 =>
        Expr.jnz (Arg.var p_60.fst)
          (qZext p_v fun p_rv =>
           qIdx (Arg.var rsnsPtr) (Arg.var p_rv.fst) fun p_rp =>
           qTrunc dst fun p_61 =>
           Expr.store (Arg.var p_61.fst) (Arg.var p_rp.fst)
             (Expr.group
               (fun (_ : Tup Cont [[]]) =>
                 Blocks.cons
                   (fun (_ : Tup Val []) => Expr.jump Js (Arg.var p_46, ()))
                   Blocks.nil)
               fun Js =>
               Expr.jnz (Arg.var at_root) (Expr.jump Js.fst ())
                 (Expr.group
                   (fun (_ : Tup Cont [[]]) =>
                     Blocks.cons
                       (fun (_ : Tup Val []) =>
                         qIdx (Arg.var arPtr) (Arg.var dst) fun p_dp =>
                         qOr32 (Arg.var nhdr) (Arg.imm 2097152) fun p_62 =>
                         Expr.store (Arg.var p_62.fst) (Arg.var p_dp.fst)
                           (Expr.jump Js.fst ()))
                       Blocks.nil)
                   fun Js_4 =>
                   qCmp .ne (Arg.var first_red) (Arg.imm 4294967295) fun p_nf =>
                   Expr.jnz (Arg.var p_nf.fst) (Expr.jump Js_4.fst ())
                     (qAnd32 (Arg.var hdr0) (Arg.imm 4194304) fun p_hr2 =>
                      qCmp32 .ne (Arg.var p_hr2.fst) (Arg.imm 0) fun p_hb2 =>
                      Expr.jnz (Arg.var p_hb2.fst) (Expr.jump Js_4.fst ())
                        (Expr.jump Js.fst ())))))
          (Expr.jump Js_3 ()))
       (Expr.jump Js_3 ()))
    (Expr.jump Js_3 ())

@[expose] public noncomputable def postCopyRsnStepAst
    (arPtr valsPtr rsnsPtr cv src dst first_red : Val i64)
    (hdr0 nhdr st32 : Val i32) (at_root : Val Ty.bool)
    (Js_b Js_2 : Cont [i32]) (p_46 : Val i32) : Expr Val Cont [i64] :=
  qCmp32 .ult (Arg.var p_46) (Arg.var st32) fun p_b =>
  Expr.jnz (Arg.var p_b.fst)
    (qAdd (Arg.var dst) (Arg.imm 3) fun p_d3 =>
     qZext p_46 fun p_47 =>
     qAdd (Arg.var p_d3.fst) (Arg.var p_47.fst) fun p_i =>
     qIdx (Arg.var arPtr) (Arg.var p_i.fst) fun p_ptr =>
     Expr.load i32 (Arg.var p_ptr.fst) fun ld_8 =>
     qLshr1 ld_8 fun p_v =>
     Expr.group
       (fun (_ : Tup Cont [[]]) =>
         Blocks.cons
           (fun (_ : Tup Val []) =>
             qAdd32 (Arg.var p_46) (Arg.imm 1) fun p_n =>
             Expr.jump Js_2 (Arg.var p_n.fst, ()))
           Blocks.nil)
       fun Js_3 =>
       postCopyRsnCheckAst arPtr valsPtr rsnsPtr cv src dst first_red hdr0 nhdr
         ld_8 p_v.fst at_root p_46 Js_b Js_3.fst)
    (Expr.jump Js_b (Arg.var p_46, ()))

@[expose] public noncomputable def postCopyRsnAst
    (arPtr valsPtr rsnsPtr cv src dst first_red : Val i64)
    (hdr0 nhdr st32 : Val i32) (at_root : Val Ty.bool) (Js : Cont []) :
    Expr Val Cont [i64] :=
  qAnd32 (Arg.var hdr0) (Arg.imm 2097152) fun p_44 =>
  qCmp32 .ne (Arg.var p_44.fst) (Arg.imm 0) fun p_45 =>
  Expr.jnz (Arg.var p_45.fst)
    (Expr.group
      (fun (_ : Tup Cont [[i32]]) =>
        Blocks.cons (fun (_ : Tup Val [i32]) => Expr.jump Js ()) Blocks.nil)
      fun Js =>
      Expr.group
        (fun (Js_2 : Tup Cont [[i32]]) =>
          Blocks.cons
            (fun p_46 =>
              postCopyRsnStepAst arPtr valsPtr rsnsPtr cv src dst first_red hdr0 nhdr st32
                at_root Js.fst Js_2.fst p_46.fst)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
    (Expr.jump Js ())

@[expose] public noncomputable def postCopyPostHdrAst
    (arPtr valsPtr rsnsPtr cv src dst first_red irred redd : Val i64)
    (hdr0 nhdr st32 : Val i32) (nsrc : Val i64) (has_iar at_root new_unit : Val Ty.bool)
    (Js_loop : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool]) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          Expr.group
            (fun (_ : Tup Cont [[i64, i64, i64, Ty.bool]]) =>
              Blocks.cons
                (fun p_45 =>
                  qAdd (Arg.var dst) (Arg.imm 3) fun p_46 =>
                  qZext st32 fun p_z =>
                  qAdd (Arg.var p_46.fst) (Arg.var p_z.fst) fun p_d =>
                  Expr.jump Js_loop (Arg.var at_root, Arg.var nsrc, Arg.var p_d.fst,
                    Arg.var p_45.fst, Arg.var p_45.snd.fst, Arg.var p_45.snd.snd.fst,
                    Arg.var p_45.snd.snd.snd.fst, Arg.var new_unit, ()))
                Blocks.nil)
            fun Js =>
            qAnd32 (Arg.var hdr0) (Arg.imm 4194304) fun p_hr =>
            qCmp32 .ne (Arg.var p_hr.fst) (Arg.imm 0) fun p_hb =>
            Expr.jnz (Arg.var p_hb.fst)
              (Expr.group
                (fun (_ : Tup Cont [[i64]]) =>
                  Blocks.cons
                    (fun p_fr =>
                      qAdd (Arg.var redd) (Arg.imm 1) fun p_45 =>
                      Expr.jump Js.fst (Arg.var p_fr.fst, Arg.var irred,
                        Arg.var p_45.fst, Arg.var has_iar, ()))
                    Blocks.nil)
                fun Js =>
                qCmp .eq (Arg.var first_red) (Arg.imm 4294967295) fun p_eq =>
                Expr.jnz (Arg.var p_eq.fst)
                  (Expr.jump Js.fst (Arg.var dst, ()))
                  (Expr.jump Js.fst (Arg.var first_red, ())))
              (Expr.group
                (fun (_ : Tup Cont [[Ty.bool]]) =>
                  Blocks.cons
                    (fun p_iar =>
                      qAdd (Arg.var irred) (Arg.imm 1) fun p_45 =>
                      Expr.jump Js.fst (Arg.var first_red, Arg.var p_45.fst,
                        Arg.var redd, Arg.var p_iar.fst, ()))
                    Blocks.nil)
                fun Js =>
                qCmp .ne (Arg.var first_red) (Arg.imm 4294967295) fun p_ne =>
                Expr.jnz (Arg.var p_ne.fst)
                  (Expr.jump Js.fst (Arg.imm true, ()))
                  (Expr.jump Js.fst (Arg.var has_iar, ()))))
        Blocks.nil)
    fun Js =>
      postCopyRsnAst arPtr valsPtr rsnsPtr cv src dst first_red hdr0 nhdr st32 at_root Js.fst

@[expose] public noncomputable def postCopyAst
    (arPtr valsPtr rsnsPtr cv src dst first_red irred redd st nsrc : Val i64)
    (hdr0 : Val i32) (has_iar at_root new_unit : Val Ty.bool)
    (Js_loop : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool]) :
    Expr Val Cont [i64] :=
  qTrunc st fun p =>
  qOr32 (Arg.imm 8388608) (Arg.imm 2097152) fun p_33 =>
  qNot32 (Arg.var p_33.fst) fun p_34 =>
  qAnd32 (Arg.var hdr0) (Arg.var p_34.fst) fun p_35 =>
  qIdx (Arg.var arPtr) (Arg.var dst) fun p_37 =>
  Expr.store (Arg.var p_35.fst) (Arg.var p_37.fst)
    (qAdd (Arg.var dst) (Arg.imm 1) fun p_38 =>
     qIdx (Arg.var arPtr) (Arg.var p_38.fst) fun p_40 =>
     Expr.store (t := i32) (Arg.imm 2) (Arg.var p_40.fst)
       (qAdd (Arg.var dst) (Arg.imm 2) fun p_41 =>
        qIdx (Arg.var arPtr) (Arg.var p_41.fst) fun p_43 =>
        Expr.store (Arg.var p.fst) (Arg.var p_43.fst)
          (postCopyPostHdrAst arPtr valsPtr rsnsPtr cv src dst first_red irred redd hdr0 p_35.fst
            p.fst nsrc has_iar at_root new_unit Js_loop)))

/-! ## 2. Post-Copy Reason-Update & Exit Proofs -/

private theorem postCopy_rsn_eq_src_of_c {F_cur : List (List Nat)} {h0 hPre : FullHdr}
    {vsPre vsL vsC : ArrVals} {src dst : BitVec 64} (hb0 : DenseHdrBounds h0)
    (hdst_src : dst.toNat ≤ src.toNat) (hsrc_lt : src.toNat < h0.arena_len.toNat)
    (hRm : SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
      vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena vsPre.level vsPre.values)
    (idx : Nat) (hidx : idx < hPre.trail_end.toNat)
    (hC_eq : (vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat =
      src.toNat) :
    vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 src.toNat := by
  have hsrc29 : src.toNat < 2 ^ 29 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le hsrc_lt hb0.arena_len_le) (sc_lt29 hb0.arena_cap_lt)
  have hrm := hRm.map idx hidx; dsimp only at hrm
  let r0 := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
  change (if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then _ else _) at hrm
  by_cases hc1 : r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at hrm
    have hr0_tn : r0.toNat = src.toNat := by rw [← hC_eq, hrm]
    rcases hc1 with hff | hhi
    · rw [hff] at hr0_tn
      exact absurd hr0_tn (Nat.ne_of_gt (Nat.lt_trans hsrc29 (by decide)))
    · exact absurd ((bv32_lt_highbit_iff r0).mp (hr0_tn ▸ sc_lt31 hsrc29)) hhi
  · rw [ite_eq_right hc1] at hrm
    by_cases hlt : r0.toNat < src.toNat
    · rw [ite_eq_left hlt] at hrm
      by_cases hbin : (vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · exact absurd ((bv32_lt_highbit_iff _).mp (hC_eq ▸ sc_lt31 hsrc29)) hbin
      · rw [ite_eq_right hbin] at hrm
        exact absurd (hC_eq ▸ hrm.1) (Nat.not_lt_of_ge hdst_src)
    · rw [ite_eq_right hlt] at hrm
      exact BitVec.eq_of_toNat_eq (by rw [← hrm, hC_eq, bv32_ofNat_toNat (sc_lt32 hsrc29)])

private theorem postCopy_c_eq_src_of_rsn {F_cur : List (List Nat)} {h0 hPre : FullHdr}
    {vsPre vsL vsC : ArrVals} {src dst : BitVec 64} (hb0 : DenseHdrBounds h0)
    (hsrc_lt : src.toNat < h0.arena_len.toNat)
    (hRm : SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
      vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena vsPre.level vsPre.values)
    (idx : Nat) (hidx : idx < hPre.trail_end.toNat)
    (hEq : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 src.toNat) :
    vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 src.toNat := by
  have hsrc29 : src.toNat < 2 ^ 29 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le hsrc_lt hb0.arena_len_le) (sc_lt29 hb0.arena_cap_lt)
  have hrm := hRm.map idx hidx; dsimp only at hrm
  rw [hEq, ite_eq_right (fun hc => hc.elim (sc_ne_ff hsrc29) (fun h => h (sc_lg_zero hsrc29))),
    ite_eq_right (fun hlt => by
      rw [bv32_ofNat_toNat (sc_lt32 hsrc29)] at hlt; exact Nat.lt_irrefl _ hlt)] at hrm
  exact hrm

private theorem postCopy_no_dst_of_ne {F_cur : List (List Nat)} {h0 hPre hC : FullHdr}
    {vsPre vsL vsC : ArrVals} {start : Nat} {src dst : BitVec 64}
    (hb0 : DenseHdrBounds h0) (_hpre_al : hPre.arena_len = h0.arena_len)
    (_hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat)
    (hposL : 0 < hC.cur_level.toNat →
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena vsPre.level vsPre.values)
    (idx : Nat) (hidx : idx < hPre.trail_end.toNat)
    (hno_src : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
      BitVec.ofNat 32 src.toNat)
    (hp0 : 0 < hC.cur_level.toNat) :
    (vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠
      dst.toNat := by
  have hsrc29 : src.toNat < 2 ^ 29 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le hsrc_lt hb0.arena_len_le) (sc_lt29 hb0.arena_cap_lt)
  have hdst29 : dst.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hdst_src hsrc29
  intro heq
  have hrm := (hposL hp0).map idx hidx; dsimp only at hrm
  let r0 := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
  change (if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then _ else _) at hrm
  by_cases hc1 : r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at hrm; rw [hrm] at heq
    rcases hc1 with hff | hhi
    · dsimp only [r0] at hff; rw [hff] at heq
      exact absurd heq (Nat.ne_of_gt (Nat.lt_trans hdst29 (by decide)))
    · exact hhi ((bv32_lt_highbit_iff r0).mp (heq ▸ sc_lt31 hdst29))
  · rw [ite_eq_right hc1] at hrm
    by_cases hlt : r0.toNat < src.toNat
    · rw [ite_eq_left hlt] at hrm
      by_cases hbin : (vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · exact hbin ((bv32_lt_highbit_iff _).mp (heq ▸ sc_lt31 hdst29))
      · rw [ite_eq_right hbin] at hrm; exact Nat.lt_irrefl _ (heq ▸ hrm.1)
    · rw [ite_eq_right hlt] at hrm; rw [hrm] at heq
      have hr0_eq : r0.toNat = src.toNat :=
        Nat.le_antisymm (heq ▸ hdst_src) (Nat.le_of_not_lt hlt)
      exact hno_src (BitVec.eq_of_toNat_eq (by rw [hr0_eq, bv32_ofNat_toNat (sc_lt32 hsrc29)]))

private def PostRsnInv (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 hPre hC : FullHdr) (vsPre vsL vsC : ArrVals) (_arH : List (BitVec 32))
    (R : Mem 64 → Prop) (start : Nat) (src dst first_red st : BitVec 64) (hdr0 : BitVec 32)
    (mR : Mem 64) : Prop :=
  ∃ arR rsnsR : List (BitVec 32),
    arR.length = h0.arena_cap.toNat ∧ rsnsR.length = h0.max_vars.toNat ∧
    (∀ i < dst.toNat, arR[i]? = vsC.arena[i]?) ∧
    (∀ j, dst.toNat + 3 + st.toNat ≤ j → arR[j]? = vsC.arena[j]?) ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start (dst.toNat + 3 + st.toNat) arR ∧
    dst.toNat ∈ arenaClauseRefs arR (dst.toNat + 3 + st.toNat) ∧
    (arenaClauseRefs arR (dst.toNat + 3 + st.toNat) =
      arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arR r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arR r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arR dst.toNat = false ∧
      List.Sublist (arenaClauseLits arR dst.toNat) (arenaClauseLits vsPre.arena src.toNat) ∧
      (0 < hC.cur_level.toNat → ∀ l ∈ arenaClauseLits vsPre.arena src.toNat,
        l ∈ arenaClauseLits arR dst.toNat ∨
        (l < 2 * h0.cur_vars.toNat ∧ (vsPre.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vsPre.values[l]?.getD 0#8 = 0xFF#8))) ∧
    (arR[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32 ∧
    (arR[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) ∧
    (arR[dst.toNat + 2]?.getD 0#32).toNat = st.toNat ∧
    (0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) ∧
    (0 < hC.cur_level.toNat → ∀ v < h0.cur_vars.toNat,
      vsC.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      rsnsR[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
    (0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 dst.toNat) ∧
    (hC.cur_level = 0#64 → rsnsR = vsC.reason) ∧
    (0 < hC.cur_level.toNat →
      (first_red ≠ 0xFFFFFFFF#64 ∨ (hdr0 &&& 0x00400000#32) ≠ 0#32) →
      ∀ idx < hPre.trail_end.toNat,
        (rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = dst.toNat →
        (arR[dst.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
        ∃ j < (arR[dst.toNat + 2]?.getD 0#32).toNat,
          let lit := (arR[dst.toNat + 3 + j]?.getD 0#32).toNat
          lit / 2 = (vsPre.trail[idx]?.getD 0#32).toNat / 2 ∧
          vsC.values[lit]?.getD 0#8 = 1#8) ∧
    (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs ((vsC.set .arena arR).set .reason rsnsR) ⋆ R)
      mR

private theorem postCopy_rsn_hit_mk {F0 : CNF Nat} {start : Nat}
    (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 hPre hC : FullHdr) (vs0 vsPre vsL vsC : ArrVals) (arH : List (BitVec 32))
    (R : Mem 64 → Prop) (src dst first_red st : BitVec 64) (hdr0 lit : BitVec 32)
    (i : Nat) (hb0 : DenseHdrBounds h0) (hcapC : hC.arena_cap = h0.arena_cap)
    (hC_mv : hC.max_vars = h0.max_vars) (hcvC : hC.cur_vars = h0.cur_vars)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_al : hPre.arena_len = h0.arena_len)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat) (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrootC : hC.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC)
    (hposL : 0 < hC.cur_level.toNat →
      vsC.values = vs0.values ∧ vsPre.values = vs0.values ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena vsPre.level vsPre.values)
    (_hnew3 : 3 ≤ st.toNat) (hfit : dst.toNat + 3 + st.toNat ≤ h0.arena_cap.toNat)
    (harH_len : arH.length = hC.arena_cap.toNat)
    (hpreH : ∀ k < dst.toNat, arH[k]? = vsC.arena[k]?)
    (hbodyH : ∀ j, dst.toNat + 3 + st.toNat ≤ j → arH[j]? = vsC.arena[j]?)
    (_harH_0 : arH[dst.toNat]? = some (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)))
    (hszH : (arH[dst.toNat + 2]?.getD 0#32).toNat = st.toNat)
    (hcmpH : CompactRangeOk F_cur h0.cur_vars.toNat start (dst.toNat + 3 + st.toNat) arH)
    (hdst_inH : dst.toNat ∈ arenaClauseRefs arH (dst.toNat + 3 + st.toNat))
    (happH : arenaClauseRefs arH (dst.toNat + 3 + st.toNat) =
        arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arH dst.toNat = false ∧
      List.Sublist (arenaClauseLits arH dst.toNat) (arenaClauseLits vsPre.arena src.toNat) ∧
      (0 < hC.cur_level.toNat → ∀ l ∈ arenaClauseLits vsPre.arena src.toNat,
        l ∈ arenaClauseLits arH dst.toNat ∨
        (l < 2 * h0.cur_vars.toNat ∧ (vsPre.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vsPre.values[l]?.getD 0#8 = 0xFF#8)))
    (hflH : (arH[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32)
    (hredH : (arH[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32))
    (hi_lt : i < st.toNat) (hdi_lt : dst.toNat + 3 + i < arH.length)
    (hlit_def : lit = arH[dst.toNat + 3 + i]'hdi_lt)
    (hlit_lt2 : lit.toNat < 2 * h0.cur_vars.toNat) (hlit_v : lit.toNat < vsC.values.length)
    (hsgt_t : (0#32).slt ((vsC.values[lit.toNat]'hlit_v).signExtend 32) = true)
    (hrs_v : (lit >>> 1#32).toNat < vsC.reason.length)
    (hrs_eq : (vsC.reason[(lit >>> 1#32).toNat]'hrs_v).toNat = src.toNat) :
    0 < hC.cur_level.toNat ∧
    let rsnsR := vsC.reason.set (lit >>> 1#32).toNat (BitVec.ofNat 32 dst.toNat)
    let nhdr := hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)
    let arR := arH.set dst.toNat (nhdr ||| 0x00200000#32)
    (∀ mM, (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs
        ((vsC.set .arena arR).set .reason rsnsR) ⋆ R) mM →
      PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R start src dst first_red st hdr0 mM) ∧
    (first_red = 0xFFFFFFFF#64 → (hdr0 &&& 0x00400000#32) = 0#32 → ∀ mM,
      (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs
        ((vsC.set .arena arH).set .reason rsnsR) ⋆ R) mM →
      PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R start src dst first_red st hdr0 mM) := by
  have hsrc29 : src.toNat < 2 ^ 29 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le hsrc_lt hb0.arena_len_le) (sc_lt29 hb0.arena_cap_lt)
  have harH_l0 : arH.length = h0.arena_cap.toNat := hcapC ▸ harH_len
  have hrs_len0 : vsC.reason.length = h0.max_vars.toNat := hC_mv ▸ hlenC .reason (by decide)
  have hcl0 : hC.cur_level ≠ 0#64 := fun hcl0 => by
    have hrs_g : (vsC.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat := by
      rw [← lit_ushiftRight_one, List.getElem?_eq_getElem hrs_v, Option.getD_some]; exact hrs_eq
    exact sweep_rsn_hit_false_at_root (hrootC hcl0) hcl0 (Nat.lt_trans hsrc29 (by decide))
      (hcvC ▸ hlit_lt2) hlit_v (by simpa using hsgt_t) hrs_g
  have hp0 : 0 < hC.cur_level.toNat :=
    Nat.pos_of_ne_zero fun hz => hcl0 (BitVec.eq_of_toNat_eq hz)
  obtain ⟨hCv0, hPv0, hRm⟩ := hposL hp0
  have hval_1 : vsPre.values[lit.toNat]?.getD 0#8 = 1#8 := by
    have hd := hwPre.vals_domain lit.toNat (hpre_cv ▸ hlit_lt2)
    have hget : vsPre.values[lit.toNat]?.getD 0#8 = vsC.values[lit.toNat]'hlit_v := by
      rw [hPv0, ← hCv0, List.getElem?_eq_getElem hlit_v, Option.getD_some]
    rw [hget] at hd ⊢; exact (sc_bv8_dom_gt0 hd).mp (by simpa using hsgt_t)
  have hlv_pos : 0 < (vsPre.level[lit.toNat / 2]?.getD 0#32).toNat :=
    Classical.byContradiction fun hz0 => by
      have hz : (vsPre.level[lit.toNat / 2]?.getD 0#32).toNat = 0 :=
        Nat.eq_zero_of_not_pos hz0
      have h0ff := hwPre.vals_level0_rsn_none lit.toNat (hpre_cv ▸ hlit_lt2) hval_1 hz
      have hcff := hRm.ff_pres (lit.toNat / 2) (sc_div2_lt hlit_lt2) h0ff
      rw [← lit_ushiftRight_one, List.getElem?_eq_getElem hrs_v, Option.getD_some] at hcff
      have h1 := congrArg BitVec.toNat hcff; rw [hrs_eq] at h1
      exact Nat.ne_of_lt (Nat.lt_trans hsrc29 (by decide : 2 ^ 29 < (0xFFFFFFFF#32).toNat)) h1
  obtain ⟨idx0, hidx0_b, htl0⟩ :=
    hwPre.vals_pos_on_trail lit.toNat (hpre_cv ▸ hlit_lt2) hval_1 hlv_pos
  have hv0_eq : (vsPre.trail[idx0]?.getD 0#32).toNat / 2 = (lit >>> 1#32).toNat := by
    rw [htl0, lit_ushiftRight_one]
  have hrs_src0 : vsPre.reason[(vsPre.trail[idx0]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 src.toNat := by
    refine postCopy_rsn_eq_src_of_c hb0 hdst_src hsrc_lt hRm idx0 hidx0_b ?_
    rw [hv0_eq, List.getElem?_eq_getElem hrs_v, Option.getD_some]; exact hrs_eq
  let rsnsR := vsC.reason.set (lit >>> 1#32).toNat (BitVec.ofNat 32 dst.toNat)
  have hrsR_len : rsnsR.length = h0.max_vars.toNat := by simp [rsnsR, hrs_len0]
  have hrs_lt_fn : ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 :=
      fun idx _ hne => by
    have hne_v : (vsPre.trail[idx]?.getD 0#32).toNat / 2 ≠ (lit >>> 1#32).toNat := fun he => by
      rw [he, ← hv0_eq] at hne; exact hne hrs_src0
    dsimp only [rsnsR]; rw [List.getElem?_set_ne hne_v.symm]
  have hrs_ff_fn : ∀ v < h0.cur_vars.toNat,
      vsC.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      rsnsR[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := fun v _ hff => by
    have hne_v : v ≠ (lit >>> 1#32).toNat := fun he => by
      rw [he, List.getElem?_eq_getElem hrs_v, Option.getD_some] at hff
      have h1 := congrArg BitVec.toNat hff; rw [hrs_eq] at h1
      exact Nat.ne_of_lt (Nat.lt_trans hsrc29 (by decide : 2 ^ 29 < (0xFFFFFFFF#32).toNat)) h1
    dsimp only [rsnsR]; rw [List.getElem?_set_ne hne_v.symm]; exact hff
  have huniq : ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 src.toNat →
      idx = idx0 ∧ (vsPre.trail[idx]?.getD 0#32).toNat / 2 = (lit >>> 1#32).toNat :=
      fun idx hidx heq => by
    have h1 := coreWitnessInv_reason_unique hwPre hidx hidx0_b (sc_lt31 hsrc29) heq hrs_src0
    exact ⟨h1, h1 ▸ hv0_eq⟩
  have hrs_src_fn : ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 dst.toNat := fun idx hidx heq => by
    rw [(huniq idx hidx heq).2]
    dsimp only [rsnsR]; rw [List.getElem?_set_self hrs_v, Option.getD_some]
  have hrs_r0_f : hC.cur_level = 0#64 → rsnsR = vsC.reason := fun hz => absurd hz hcl0
  let nhdr := hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)
  let arR := arH.set dst.toNat (nhdr ||| 0x00200000#32)
  have hdst_arH : dst.toNat < arH.length :=
    harH_l0.symm ▸ Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.add_pos_left (by decide : 0 < 3) st.toNat))
      (Nat.add_assoc _ _ _ ▸ hfit)
  refine ⟨hp0, fun mM hmM => ?_, fun hfr_e hred_e mM hmM => ?_⟩
  · have harH_00 : (nhdr &&& 0x00800000#32) = 0#32 ∧ (nhdr &&& 0x00080000#32) = 0#32 := by
      have hng0 : (hdr0 &&& 0x00080000#32) = 0#32 := by
        rw [hhdr_orig]; unfold arenaClauseGarb arenaHdr at hng_src
        unfold arenaHdr; simpa [bne_iff_ne] using hng_src
      have hm1 : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00800000#32 = 0#32 := rfl
      have hm2 : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00080000#32 = 0x00080000#32 := rfl
      exact ⟨by dsimp only [nhdr]; rw [BitVec.and_assoc, hm1, BitVec.and_zero],
        by dsimp only [nhdr]; rw [BitVec.and_assoc, hm2]; exact hng0⟩
    have hsh_s : ((nhdr ||| 0x00200000#32) &&& 0x00800000#32) = 0#32 := by
      rw [BitVec.and_or_distrib_right, harH_00.1]; decide
    have hgb_s : ((nhdr ||| 0x00200000#32) &&& 0x00080000#32) = 0#32 := by
      rw [BitVec.and_or_distrib_right, harH_00.2]; decide
    obtain ⟨hcmpR, hrefsR, hclR⟩ :=
      compactRange_set_hdr_at_ref hcmpH hst_dst (harH_l0.symm ▸ hfit) hdst_inH hsh_s hgb_s
    have harR_0 : arR[dst.toNat]? = some (nhdr ||| 0x00200000#32) := by
      dsimp only [arR]; rw [List.getElem?_set_self hdst_arH]
    have harR_fl : ((nhdr ||| 0x00200000#32) &&& 0x00880000#32) = 0#32 := by
      rw [show (0x00880000#32 : BitVec 32) = 0x00800000#32 ||| 0x00080000#32 from rfl,
        BitVec.and_or_distrib_left, hsh_s, hgb_s]; decide
    have harR_rd : ((nhdr ||| 0x00200000#32) &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) := by
      have hm3 : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00400000#32 = 0x00400000#32 := rfl
      have h03 : (0x00200000#32 &&& 0x00400000#32) = 0#32 := rfl
      rw [BitVec.and_or_distrib_right, h03, BitVec.or_zero]
      dsimp only [nhdr]; rw [BitVec.and_assoc, hm3]
    have hne_d2 : dst.toNat ≠ dst.toNat + 2 :=
      Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))
    refine ⟨arR, rsnsR, by simp [arR, harH_l0], hrsR_len,
      fun k hk => by
        dsimp only [arR]; rw [List.getElem?_set_ne (Nat.ne_of_gt hk)]; exact hpreH k hk,
      fun k hk => by
        dsimp only [arR]
        rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (Nat.add_pos_left (by decide : 0 < 3) st.toNat))
          (Nat.add_assoc _ _ _ ▸ hk)))]
        exact hbodyH k hk,
      hcmpR, hrefsR ▸ hdst_inH,
      ⟨by rw [hrefsR, happH.1],
        fun r hr => ⟨(hclR r (happH.1 ▸ List.mem_append_left _ hr)).2.1.trans (happH.2.1 r hr).1,
          (hclR r (happH.1 ▸ List.mem_append_left _ hr)).2.2.trans (happH.2.1 r hr).2⟩,
        by unfold arenaClauseGarb arenaHdr; simp [harR_0, hgb_s],
        by rw [(hclR dst.toNat hdst_inH).2.2]; exact happH.2.2.2.1,
        fun _ l hl => by rw [(hclR dst.toNat hdst_inH).2.2]; exact happH.2.2.2.2 hp0 l hl⟩,
      by rw [harR_0, Option.getD_some]; exact harR_fl,
      by rw [harR_0, Option.getD_some]; exact harR_rd,
      by dsimp only [arR]; rw [List.getElem?_set_ne hne_d2]; exact hszH,
      fun _ => hrs_lt_fn, fun _ => hrs_ff_fn, fun _ => hrs_src_fn, hrs_r0_f,
      fun _ _ idx hidx heq => by
        have hdst_eq : (rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32).toNat = dst.toNat := heq
        have hidx_is : idx = idx0 := by
          by_cases hvs : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 = BitVec.ofNat 32 src.toNat
          · exact (huniq idx hidx hvs).1
          · have hne_d := postCopy_no_dst_of_ne hb0 hpre_al hst_dst hdst_src hsrc_lt
              (fun hp => (hposL hp).2.2) idx hidx hvs hp0
            exfalso; rw [hrs_lt_fn idx hidx hvs] at hdst_eq; exact hne_d hdst_eq
        subst hidx_is
        have harR_rsn : (arR[dst.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 := by
          have hm4 : (nhdr ||| 0x00200000#32) &&& 0x00200000#32 = 0x00200000#32 := by
            have hm4a : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00200000#32 = 0#32 := rfl
            rw [BitVec.and_or_distrib_right]; dsimp only [nhdr]
            rw [BitVec.and_assoc, hm4a, BitVec.and_zero, BitVec.zero_or]; rfl
          rw [harR_0, Option.getD_some, hm4]; decide
        have harR_sz : (arR[dst.toNat + 2]?.getD 0#32).toNat = st.toNat := by
          dsimp only [arR]; rw [List.getElem?_set_ne hne_d2]; exact hszH
        refine ⟨harR_rsn, i, harR_sz ▸ hi_lt, ?_⟩
        have hne_di : dst.toNat ≠ dst.toNat + 3 + i :=
          Nat.ne_of_lt (Nat.add_assoc _ _ _ ▸
            Nat.lt_add_of_pos_right (Nat.add_pos_left (by decide : 0 < 3) i))
        have harR_i : (arR[dst.toNat + 3 + i]?.getD 0#32).toNat = lit.toNat := by
          dsimp only [arR]
          rw [List.getElem?_set_ne hne_di, List.getElem?_eq_getElem hdi_lt, Option.getD_some,
            hlit_def]
        rw [harR_i, htl0]; exact ⟨rfl, by rw [hPv0, ← hCv0] at hval_1; exact hval_1⟩, hmM⟩
  · exact ⟨arH, rsnsR, harH_l0, hrsR_len, hpreH, hbodyH, hcmpH, hdst_inH, happH, hflH, hredH,
      hszH, fun _ => hrs_lt_fn, fun _ => hrs_ff_fn, fun _ => hrs_src_fn, hrs_r0_f,
      fun _ hm => hm.elim (fun h => absurd hfr_e h) (fun h => absurd hred_e h), hmM⟩

private theorem postCopy_rsn_check_wp (Γ : Env) (hp : BitVec 64) (mH : Mem 64)
    (Q : Post [i64]) (X : XPost) (h0 hPre hC : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs0 vsPre vsL vsC : ArrVals) (arH : List (BitVec 32)) (R : Mem 64 → Prop)
    (start : Nat) (src dst first_red st : BitVec 64) (hdr0 lit : BitVec 32) (i : Nat)
    (B : Cont [i32]) (Js_3 : Cont [])
    (hb0 : DenseHdrBounds h0) (hcapC : hC.arena_cap = h0.arena_cap)
    (hC_mv : hC.max_vars = h0.max_vars) (hcvC : hC.cur_vars = h0.cur_vars)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_al : hPre.arena_len = h0.arena_len)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat) (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrootC : hC.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC)
    (hposL : 0 < hC.cur_level.toNat →
      vsC.values = vs0.values ∧ vsPre.values = vs0.values ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena vsPre.level vsPre.values)
    (hnew3 : 3 ≤ st.toNat) (hfit : dst.toNat + 3 + st.toNat ≤ h0.arena_cap.toNat)
    (harH_len : arH.length = hC.arena_cap.toNat)
    (hpreH : ∀ k < dst.toNat, arH[k]? = vsC.arena[k]?)
    (hbodyH : ∀ j, dst.toNat + 3 + st.toNat ≤ j → arH[j]? = vsC.arena[j]?)
    (harH_0 : arH[dst.toNat]? = some (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)))
    (hszH : (arH[dst.toNat + 2]?.getD 0#32).toNat = st.toNat)
    (hcmpH : CompactRangeOk F_cur h0.cur_vars.toNat start (dst.toNat + 3 + st.toNat) arH)
    (hdst_inH : dst.toNat ∈ arenaClauseRefs arH (dst.toNat + 3 + st.toNat))
    (happH : arenaClauseRefs arH (dst.toNat + 3 + st.toNat) =
        arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arH dst.toNat = false ∧
      List.Sublist (arenaClauseLits arH dst.toNat) (arenaClauseLits vsPre.arena src.toNat) ∧
      (0 < hC.cur_level.toNat → ∀ l ∈ arenaClauseLits vsPre.arena src.toNat,
        l ∈ arenaClauseLits arH dst.toNat ∨
        (l < 2 * h0.cur_vars.toNat ∧ (vsPre.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vsPre.values[l]?.getD 0#8 = 0xFF#8)))
    (hflH : (arH[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32)
    (hredH : (arH[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32))
    (hi_lt : i < st.toNat) (hdi_lt : dst.toNat + 3 + i < arH.length)
    (hlit_def : lit = arH[dst.toNat + 3 + i]'hdi_lt)
    (hmH : (array (t := i32) hC.arena arH ⋆ array (t := i8) hC.values vsC.values ⋆
      array (t := i32) hC.reason vsC.reason ⋆ PostCopyTailBox hp hC vsC arH R) mH)
    (hB : ∀ mR, PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R start src dst first_red st
      hdr0 mR → B (BitVec.ofNat 32 i, ()) mR)
    (hJs3 : ∀ mJ, (mJ = mH ∧
        ∀ idx < hPre.trail_end.toNat, 0 < hC.cur_level.toNat →
          vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
            BitVec.ofNat 32 src.toNat →
          (vsPre.trail[idx]?.getD 0#32).toNat ≠ lit.toNat) → Js_3 () mJ) :
    wp Γ Q X
      (postCopyRsnCheckAst hC.arena hC.values hC.reason hC.cur_vars src dst first_red hdr0
        (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)) lit (lit >>> 1#32)
        (decide (hC.cur_level = 0#64)) (BitVec.ofNat 32 i) B Js_3) mH := by
  unfold postCopyRsnCheckAst
  have hsrc29 : src.toNat < 2 ^ 29 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le hsrc_lt hb0.arena_len_le) (sc_lt29 hb0.arena_cap_lt)
  have harH_l0 : arH.length = h0.arena_cap.toNat := hcapC ▸ harH_len
  have hrs_len0 : vsC.reason.length = h0.max_vars.toNat := hC_mv ▸ hlenC .reason (by decide)
  have hval_len0 : vsC.values.length = 2 * h0.max_vars.toNat := hC_mv ▸ hlenC .values (by decide)
  have pack_avr : ∀ (ar' rsns' : List (BitVec 32)) (m' : Mem 64),
      (array (t := i32) hC.arena ar' ⋆ array (t := i8) hC.values vsC.values ⋆
        array (t := i32) hC.reason rsns' ⋆ PostCopyTailBox hp hC vsC arH R) m' →
      (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs
        ((vsC.set .arena ar').set .reason rsns') ⋆ R) m' := by
    intro ar' rsns' m' hm'
    dsimp only [PostCopyTailBox] at hm'
    have hrest_eq : ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
          (vsC.set .arena arH) =
        ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
          ((vsC.set .arena ar').set .reason rsns') :=
      ArrSet.congr_vals fun a ha => by
        have hnin : a ∉ ([.arena, .values, .reason] : List ArrayFieldTag) := by
          simpa using (List.mem_filter.mp ha).2
        have ha1 : a ≠ .arena := fun e => by subst e; exact hnin (by decide)
        have ha2 : a ≠ .reason := fun e => by subst e; exact hnin (by decide)
        exact (ArrVals.get_set_ne vsC ha1 arH).trans
          ((ArrVals.get_set_ne _ ha2 rsns').trans (ArrVals.get_set_ne vsC ha1 ar')).symm
    rw [ArrSet.carve [.arena, .values, .reason] (by decide) (by decide) (by decide), ← hrest_eq]
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
    exact (sc_sep_open_avr (Eq (hC.At hp)) (array (t := i32) hC.arena ar')
      (array (t := i8) hC.values vsC.values) (array (t := i32) hC.reason rsns')
      (ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
        (vsC.set .arena arH)) R).symm ▸ hm'
  refine sc_zext <| sc_jnz_ult64 (fun hv_lt => ?_) fun hge =>
    head_wp_jump rfl rfl (hJs3 mH ⟨rfl, fun idx hidx _ _ heq => by
      rw [sc_z64, hcvC, lit_ushiftRight_one] at hge
      have htr := sc_div2_lt (hpre_cv ▸ hwPre.trail_lits_lt idx hidx)
      exact absurd (heq ▸ htr) (Nat.not_lt_of_ge hge)⟩)
  rw [sc_z64, hcvC] at hv_lt
  have hlit_lt2 : lit.toNat < 2 * h0.cur_vars.toNat := sc_lt2x (lit_ushiftRight_one lit ▸ hv_lt)
  have hlit_v : lit.toNat < vsC.values.length :=
    hval_len0.symm ▸ Nat.lt_of_lt_of_le hlit_lt2 (Nat.mul_le_mul_left 2 hb0.cur_vars_le)
  have hrs_v : (lit >>> 1#32).toNat < vsC.reason.length :=
    hrs_len0.symm ▸ Nat.lt_of_lt_of_le hv_lt hb0.cur_vars_le
  refine sc_zext <| sc_add64_v <|
    head_wp_load rfl (sc_addr1 (sc_z64 lit) ▸ sc_ld_l hmH fun h1 => sc_ld_l h1 fun h2 =>
      sc_arr_r (by decide) hlit_v h2) <|
    head_wp_trunc_lit (by decide) (show (0#32 : BitVec 32).setWidth 8 = 0#8 from rfl) <|
    head_wp_sext (va := vsC.values[lit.toNat]'hlit_v) rfl (by decide) <|
    head_wp_sext_lit (by decide) (show (0#8 : BitVec 8).signExtend 32 = 0#32 from rfl) <|
    head_wp_cmp_sgt (va := (vsC.values[lit.toNat]'hlit_v).signExtend 32) (vb := 0#32) rfl rfl <|
    head_wp_jnz rfl (fun hsgt_t => ?_) fun hle0 =>
      head_wp_jump rfl rfl (hJs3 mH ⟨rfl, fun idx hidx hp0 _ heq => by
        obtain ⟨hCv0, hPv0, _⟩ := hposL hp0
        have hv1 := hwPre.trail_vals_true idx hidx
        rw [hPv0, ← hCv0, heq, List.getElem?_eq_getElem hlit_v, Option.getD_some] at hv1
        have hd := hwPre.vals_domain lit.toNat (hpre_cv ▸ hlit_lt2)
        rw [hPv0, ← hCv0, List.getElem?_eq_getElem hlit_v, Option.getD_some] at hd
        exact Bool.eq_false_iff.mp hle0 (by simpa using (sc_bv8_dom_gt0 hd).mpr hv1)⟩)
  refine sc_zext <| sc_idx <|
    head_wp_load rfl (sc_addr4 (sc_z64 (lit >>> 1#32)) ▸ sc_ld_l hmH fun h1 =>
      sc_arr_r (by decide) hrs_v h1) <|
    sc_zext <| sc_jnz_eq64 (va := (vsC.reason[(lit >>> 1#32).toNat]'hrs_v).setWidth 64)
      (vb := src) rfl rfl (fun hreq => ?_) fun hne =>
      head_wp_jump rfl rfl (hJs3 mH ⟨rfl, fun idx hidx hp0 hEq heq => by
        obtain ⟨_, _, hRm⟩ := hposL hp0
        have hC_s := postCopy_c_eq_src_of_rsn hb0 hsrc_lt hRm idx hidx hEq
        rw [heq, ← lit_ushiftRight_one, List.getElem?_eq_getElem hrs_v, Option.getD_some] at hC_s
        have h1 : (vsC.reason[(lit >>> 1#32).toNat]'hrs_v).toNat = src.toNat := by
          rw [hC_s, bv32_ofNat_toNat (sc_lt32 hsrc29)]
        exact hne (BitVec.eq_of_toNat_eq (by rw [sc_z64]; exact h1))⟩)
  have hrs_eq : (vsC.reason[(lit >>> 1#32).toNat]'hrs_v).toNat = src.toNat := by
    have h1 := congrArg BitVec.toNat hreq; rwa [sc_z64] at h1
  obtain ⟨hp0, harR_mk, hnohdr_mk⟩ := postCopy_rsn_hit_mk hp F_cur h0 hPre hC vs0 vsPre
    vsL vsC arH R src dst first_red st hdr0 lit i hb0 hcapC hC_mv hcvC hwPre hpre_cv
    hpre_al hst_dst hdst_src hsrc_lt hhdr_orig hng_src hlenC hrootC hposL hnew3 hfit
    harH_len hpreH hbodyH harH_0 hszH hcmpH hdst_inH happH hflH hredH hi_lt hdi_lt
    hlit_def hlit_lt2 hlit_v hsgt_t hrs_v hrs_eq
  have hcl0 : hC.cur_level ≠ 0#64 := fun hz => by rw [hz] at hp0; exact Nat.lt_irrefl 0 hp0
  let rsnsR := vsC.reason.set (lit >>> 1#32).toNat (BitVec.ofNat 32 dst.toNat)
  have hdst_arH : dst.toNat < arH.length :=
    harH_l0.symm ▸ Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.add_pos_left (by decide : 0 < 3) st.toNat))
      (Nat.add_assoc _ _ _ ▸ hfit)
  refine sc_zext <| sc_idx <|
    head_wp_trunc_lit (by decide) (sc_tr32_ofNat dst) <|
    head_wp_store rfl (sc_addr4 (sc_z64 (lit >>> 1#32)))
      (sc_st_l hmH fun h1 => sc_st_r (t := i32) (BitVec.ofNat 32 dst.toNat) (by decide) hrs_v h1)
      fun m1 hm1 => ?_
  refine wp_join0 (PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R start src dst first_red st
      hdr0) (fun _ _ hPost => head_wp_jump rfl rfl (hB _ hPost)) fun Js_5 hJs5 => ?_
  refine head_wp_jnz (vc := decide (hC.cur_level = 0#64)) rfl
    (fun ht => absurd ht (by rw [decide_eq_false hcl0]; decide)) fun _ => ?_
  refine wp_join0
    (fun m4 => (array (t := i32) hC.arena arH ⋆ array (t := i8) hC.values vsC.values ⋆
      array (t := i32) hC.reason rsnsR ⋆ PostCopyTailBox hp hC vsC arH R) m4)
    (fun _ m4 hm4 => sc_idx <|
      head_wp_or (va := hdr0 &&& ~~~(8388608#32 ||| 2097152#32)) (vb := 2097152#32) rfl rfl <|
      head_wp_store rfl (sc_addr4 rfl)
        (sc_st_l hm4 fun h1 => sc_st_l h1 fun h2 =>
          store_array (t := i32) _ (by decide) hdst_arH h2)
        fun m5 hm5 => head_wp_jump rfl rfl (hJs5 m5 (harR_mk m5 (pack_avr _ _ m5 hm5))))
    fun _ hJs4 => ?_
  refine sc_jnz_ne64 (va := first_red) (vb := 0xFFFFFFFF#64) rfl rfl
    (fun _ => head_wp_jump rfl rfl (hJs4 m1 hm1)) fun hfr_e =>
    sc_jnz_and32_ne0 (fun _ => head_wp_jump rfl rfl (hJs4 m1 hm1)) fun hred_e =>
      head_wp_jump rfl rfl (hJs5 m1 (hnohdr_mk hfr_e hred_e m1 (pack_avr _ _ m1 hm1)))

private theorem postCopy_rsn_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr : BitVec 64)
    (mH : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre hC : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs0 vsPre vsL vsC : ArrVals) (arH : List (BitVec 32)) (R : Mem 64 → Prop)
    (start : Nat) (src dst first_red st : BitVec 64) (hdr0 : BitVec 32)
    (Js : Cont [])
    (hb0 : DenseHdrBounds h0) (hcapC : hC.arena_cap = h0.arena_cap)
    (hC_mv : hC.max_vars = h0.max_vars) (hcvC : hC.cur_vars = h0.cur_vars)
    (harC_ptr : hC.arena = arPtr) (hvalC_ptr : hC.values = valsPtr)
    (hrsnC_ptr : hC.reason = rsnsPtr)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_al : hPre.arena_len = h0.arena_len)
    (_hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hpre_rsn_mk : 0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
      (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat) (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrootC : hC.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC)
    (hposL : 0 < hC.cur_level.toNat →
      vsC.values = vs0.values ∧ vsPre.values = vs0.values ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena vsPre.level vsPre.values)
    (hnew3 : 3 ≤ st.toNat) (hst_lt_232 : st.toNat < 2 ^ 32)
    (hfit : dst.toNat + 3 + st.toNat ≤ h0.arena_cap.toNat)
    (harH_len : arH.length = hC.arena_cap.toNat)
    (hpreH : ∀ i < dst.toNat, arH[i]? = vsC.arena[i]?)
    (hbodyH : ∀ j, dst.toNat + 3 + st.toNat ≤ j → arH[j]? = vsC.arena[j]?)
    (harH_0 : arH[dst.toNat]? = some (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)))
    (hszH : (arH[dst.toNat + 2]?.getD 0#32).toNat = st.toNat)
    (hcmpH : CompactRangeOk F_cur h0.cur_vars.toNat start (dst.toNat + 3 + st.toNat) arH)
    (hdst_inH : dst.toNat ∈ arenaClauseRefs arH (dst.toNat + 3 + st.toNat))
    (happH : arenaClauseRefs arH (dst.toNat + 3 + st.toNat) =
        arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arH dst.toNat = false ∧
      List.Sublist (arenaClauseLits arH dst.toNat) (arenaClauseLits vsPre.arena src.toNat) ∧
      (0 < hC.cur_level.toNat → ∀ l ∈ arenaClauseLits vsPre.arena src.toNat,
        l ∈ arenaClauseLits arH dst.toNat ∨
        (l < 2 * h0.cur_vars.toNat ∧ (vsPre.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vsPre.values[l]?.getD 0#8 = 0xFF#8)))
    (hmH : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs (vsC.set .arena arH) ⋆ R) mH)
    (hJs_rsn : ∀ mR, PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R start src dst first_red st
      hdr0 mR → Js () mR) :
    wp Γ Q X
      (postCopyRsnAst arPtr valsPtr rsnsPtr h0.cur_vars src dst first_red hdr0
        (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)) (BitVec.ofNat 32 st.toNat)
        (decide (hC.cur_level = 0#64)) Js) mH := by
  unfold postCopyRsnAst
  have hcap29 : h0.arena_cap.toNat < 2 ^ 29 := sc_lt29 hb0.arena_cap_lt
  have hsrc29 : src.toNat < 2 ^ 29 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le hsrc_lt hb0.arena_len_le) hcap29
  let nhdr := hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)
  have hnhdr_bits : (nhdr &&& 0x00880000#32) = 0#32 ∧
      (nhdr &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) := by
    have hng0 : (hdr0 &&& 0x00080000#32) = 0#32 := by
      rw [hhdr_orig]; unfold arenaClauseGarb at hng_src; simpa [arenaHdr, bne_iff_ne] using hng_src
    have hmask1 : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00880000#32 = 0x00080000#32 := rfl
    have hmask2 : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00400000#32 = 0x00400000#32 := rfl
    exact ⟨by dsimp only [nhdr]; rw [BitVec.and_assoc, hmask1]; exact hng0,
      by dsimp only [nhdr]; rw [BitVec.and_assoc, hmask2]⟩
  have hflH : (arH[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32 := by
    rw [harH_0, Option.getD_some]; exact hnhdr_bits.1
  have hredH : (arH[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) := by
    rw [harH_0, Option.getD_some]; exact hnhdr_bits.2
  have hrs_len0 : vsC.reason.length = h0.max_vars.toNat := hC_mv ▸ hlenC .reason (by decide)
  have harH_l0 : arH.length = h0.arena_cap.toNat := hcapC ▸ harH_len
  have hmH_box : (array (t := i32) hC.arena arH ⋆ array (t := i8) hC.values vsC.values ⋆
      array (t := i32) hC.reason vsC.reason ⋆ PostCopyTailBox hp hC vsC arH R) mH := by
    have hm0 := hmH
    rw [ArrSet.carve [.arena, .values, .reason] (by decide) (by decide) (by decide)] at hm0
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp] at hm0
    dsimp only [PostCopyTailBox]
    exact sc_sep_open_avr (Eq (hC.At hp)) (array (t := i32) hC.arena arH)
      (array (t := i8) hC.values vsC.values) (array (t := i32) hC.reason vsC.reason)
      (ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
        (vsC.set .arena arH)) R ▸ hm0
  rw [← harC_ptr, ← hvalC_ptr, ← hrsnC_ptr, ← hcvC]
  refine sc_jnz_and32_ne0 (fun _ => ?_) fun hrsn_f => ?_
  · refine wp_while_break_state (fun bi : Nat => (BitVec.ofNat 32 bi, PUnit.unit))
      (fun _ mR => PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R start src dst first_red
        st hdr0 mR)
      (fun i : Nat => (BitVec.ofNat 32 i, PUnit.unit)) (fun i => st.toNat - i)
      (fun i mI => mI = mH ∧ i ≤ st.toNat ∧
        ∀ j < i, ∀ idx < hPre.trail_end.toNat, 0 < hC.cur_level.toNat →
          vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
            BitVec.ofNat 32 src.toNat →
          (vsPre.trail[idx]?.getD 0#32).toNat ≠ (arH[dst.toNat + 3 + j]?.getD 0#32).toNat)
      (fun _ _ mR hPost => head_wp_jump rfl rfl (hJs_rsn mR hPost))
      (fun B _L i mI hB hL ⟨hmI_eq, hi_le, hmiss⟩ => by
        cases hmI_eq; rw [Blocks.get_here]; unfold postCopyRsnStepAst
        have hi_mod : (BitVec.ofNat 32 i).toNat = i :=
          bv32_ofNat_toNat (Nat.lt_of_le_of_lt hi_le hst_lt_232)
        have hst_mod : (BitVec.ofNat 32 st.toNat).toNat = st.toNat := bv32_ofNat_toNat hst_lt_232
        refine sc_jnz_ult32 (fun hi_lt => ?_) fun hge => ?_
        · rw [hi_mod, hst_mod] at hi_lt
          have hdi_lt : dst.toNat + 3 + i < arH.length :=
            harH_l0.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hfit
          have hdi_tn :
              (dst + 3#64 + (BitVec.ofNat 32 i).setWidth 64).toNat = dst.toNat + 3 + i := by
            have hd3 : (dst + 3#64).toNat = dst.toNat + 3 :=
              sc_add64 (sc_lt64 (Nat.lt_of_le_of_lt
                (Nat.le_trans (Nat.le_add_right _ _) hfit) hcap29))
            rw [sc_add64 (by
              rw [hd3, sc_z64, hi_mod]; exact sc_lt64 (Nat.lt_trans (harH_l0 ▸ hdi_lt) hcap29)),
              hd3, sc_z64, hi_mod]
          let lit := arH[dst.toNat + 3 + i]'hdi_lt
          refine sc_add64_i <| sc_zext <| sc_add64_v <| sc_idx <|
            head_wp_load rfl (sc_addr4 hdi_tn ▸ sc_ld_l hmH_box fun h1 => sc_ld_l h1 fun h2 =>
              loadVal_array (t := i32) (by decide) hdi_lt h2) <|
            head_wp_lshr_imm (va := lit) rfl (by decide : (1#32 : BitVec 32).toNat % 32 = 1) ?_
          refine wp_join0 (fun mJ => mJ = mH ∧
              ∀ idx < hPre.trail_end.toNat, 0 < hC.cur_level.toNat →
                vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
                  BitVec.ofNat 32 src.toNat →
                (vsPre.trail[idx]?.getD 0#32).toNat ≠ lit.toNat) ?_ fun Js_3 hJs3 => ?_
          · rintro _ mJ ⟨rfl, hno⟩
            have hi1_bv : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
              have hi1_lt : i + 1 < 2 ^ 32 :=
                Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi_lt) hst_lt_232
              exact BitVec.eq_of_toNat_eq (by
                rw [sc_add32 (by rw [hi_mod]; exact hi1_lt), hi_mod, bv32_ofNat_toNat hi1_lt]; rfl)
            refine sc_add32_i <|
              head_wp_jump rfl (by show (BitVec.ofNat 32 i + 1#32, ()) = _; rw [hi1_bv]) <|
              hL (i + 1) mJ (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
                ⟨rfl, Nat.succ_le_of_lt hi_lt, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
            · exact hmiss j hj'
            · intro idx hidx hp0 hEq
              rw [List.getElem?_eq_getElem hdi_lt, Option.getD_some]
              exact hno idx hidx hp0 hEq
          · exact postCopy_rsn_check_wp Γ hp mH Q X h0 hPre hC F0 F_cur vs0 vsPre vsL vsC arH R
              start src dst first_red st hdr0 lit i B Js_3 hb0 hcapC hC_mv hcvC hwPre hpre_cv
              hpre_al hst_dst hdst_src hsrc_lt hhdr_orig hng_src hlenC hrootC hposL hnew3 hfit
              harH_len hpreH hbodyH harH_0 hszH hcmpH hdst_inH happH hflH hredH hi_lt hdi_lt
              rfl hmH_box (fun mR hP => hB i mR hP) hJs3
        · rw [hi_mod, hst_mod] at hge
          have hi_eq : i = st.toNat := Nat.le_antisymm hi_le hge
          subst hi_eq
          have hno_src : 0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
              vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
                BitVec.ofNat 32 src.toNat := fun hp0 idx hidx hEq => by
            have hmem0 :=
              hwPre.reason_lit_mem idx hidx (hEq ▸ sc_ne_ff hsrc29) (hEq ▸ sc_lg_zero hsrc29)
            rw [hEq, bv32_ofNat_toNat (sc_lt32 hsrc29)] at hmem0
            rcases happH.2.2.2.2 hp0 _ hmem0 with hmem | ⟨_, _, hff⟩
            · unfold arenaClauseLits arenaClauseSize at hmem; rw [hszH] at hmem
              rcases List.mem_map.mp hmem with ⟨x, hx, hxt⟩
              rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
              simp only [List.length_take, List.length_drop, harH_l0] at hj
              have hj' : j < st.toNat := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
              simp only [List.getElem_take, List.getElem_drop] at hxt
              have hj_ar : dst.toNat + 3 + j < arH.length :=
                harH_l0.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj' _) hfit
              have hg : (arH[dst.toNat + 3 + j]?.getD 0#32).toNat =
                  (arH[dst.toNat + 3 + j]'hj_ar).toNat := by
                rw [List.getElem?_eq_getElem hj_ar, Option.getD_some]
              exact absurd (hxt.symm.trans hg.symm) (hmiss j hj' idx hidx hp0 hEq)
            · have htr := hwPre.trail_vals_true idx hidx; rw [htr] at hff; cases hff
          have hvsC_rsn : (vsC.set .arena arH).set .reason vsC.reason = vsC.set .arena arH := by
            cases vsC; rfl
          exact head_wp_jump rfl rfl <| hB st.toNat mH ⟨arH, vsC.reason, harH_l0, hrs_len0,
            fun k hk => hpreH k hk, fun j hj => hbodyH j hj, hcmpH, hdst_inH, happH, hflH, hredH,
            hszH,
            fun _ _ _ _ => rfl, fun _ _ _ h => h,
            fun hp0 idx hidx hEq => absurd hEq (hno_src hp0 idx hidx), fun _ => rfl,
            fun hp0 _ idx hidx heq =>
              absurd heq (postCopy_no_dst_of_ne hb0 hpre_al hst_dst hdst_src hsrc_lt
                (fun hp => (hposL hp).2.2) idx hidx (hno_src hp0 idx hidx) hp0),
            by rw [hvsC_rsn]; exact hmH⟩)
      (fun _ L _ hL => head_wp_jump rfl rfl
        (hL 0 mH ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩))
  · have hno_src : 0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
        vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
          BitVec.ofNat 32 src.toNat := fun hp0 idx hidx hEq => by
      have hmk := hpre_rsn_mk hp0 idx hidx (hEq ▸ sc_lg_zero hsrc29) (hEq ▸ sc_ne_ff hsrc29)
        (by rw [hEq, bv32_ofNat_toNat (sc_lt32 hsrc29)]; exact Nat.le_trans hst_dst hdst_src)
      rw [hEq, bv32_ofNat_toNat (sc_lt32 hsrc29)] at hmk
      exact hmk (by simpa [arenaHdr, hhdr_orig] using hrsn_f)
    have hvsC_rsn : (vsC.set .arena arH).set .reason vsC.reason = vsC.set .arena arH := by
      cases vsC; rfl
    exact head_wp_jump rfl rfl <| hJs_rsn mH ⟨arH, vsC.reason, harH_l0, hrs_len0,
      fun i hi => hpreH i hi, fun j hj => hbodyH j hj, hcmpH, hdst_inH, happH, hflH,
      hredH, hszH, fun _ _ _ _ => rfl, fun _ _ _ h => h,
      fun hp0 idx hidx hEq => absurd hEq (hno_src hp0 idx hidx), fun _ => rfl,
      fun hp0 _ idx hidx heq =>
        absurd heq (postCopy_no_dst_of_ne hb0 hpre_al hst_dst hdst_src hsrc_lt
          (fun hp => (hposL hp).2.2) idx hidx (hno_src hp0 idx hidx) hp0),
      by rw [hvsC_rsn]; exact hmH⟩

private theorem coreWitnessInv_copy_arena {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hC : FullHdr} {vsL vsC : ArrVals} {start : Nat} {dst : BitVec 64}
    (hwL0 : CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL)
    (hna : ∀ a, a ≠ .arena → vsC a = vsL a)
    (hdmC : hC.dense_mode = 0#64)
    (hcmpC_D : CompactRangeOk F_cur hC.cur_vars.toNat start dst.toNat vsC.arena)
    (hlayC : WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk)
    (hltC : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l))
    (hkeep_dst : ∀ r ∈ arenaClauseRefs vsC.arena hC.arena_len.toNat, r < start →
      r ∈ arenaClauseRefs vsC.arena dst.toNat)
    (hrefs_C : arenaClauseRefs vsC.arena dst.toNat = arenaClauseRefs vsL.arena dst.toNat)
    (hcongr_C : ∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
      arenaClauseGarb vsC.arena r = arenaClauseGarb vsL.arena r ∧
      arenaClauseLits vsC.arena r = arenaClauseLits vsL.arena r)
    (hdst_lt : dst.toNat < 2 ^ 64) :
    CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC := by
  have hdst_tn : (BitVec.ofNat 64 dst.toNat).toNat = dst.toNat := Nat.mod_eq_of_lt hdst_lt
  have hv : vsC.values = vsL.values := hna .values (by decide)
  have hl : vsC.level = vsL.level := hna .level (by decide)
  have ht : vsC.trail = vsL.trail := hna .trail (by decide)
  have htp : vsC.trail_pos = vsL.trail_pos := hna .trail_pos (by decide)
  have hrsn : vsC.reason = vsL.reason := hna .reason (by decide)
  have hft : vsC.frame_trail = vsL.frame_trail := hna .frame_trail (by decide)
  refine
    { ext_sound := hwL0.ext_sound
      inconsistent_sound := hwL0.inconsistent_sound
      arena := by simpa [FullHdr.set_arena_len, hdst_tn] using hcmpC_D.arena
      srch_ok := by simpa [FullHdr.set_arena_len, hdst_tn] using hcmpC_D.srch_ok
      watches := by
        simpa [FullHdr.set_arena_len, hdst_tn] using
          modeWatchesInv_of_watchSliceLtOk (keep := start) (fun _ => hdmC) hltC hlayC hkeep_dst
      cur_level_le := hwL0.cur_level_le
      trail_lits_lt := by rw [ht]; exact hwL0.trail_lits_lt
      trail_vars_nodup := by rw [ht]; exact hwL0.trail_vars_nodup
      vals_domain := by rw [hv]; exact hwL0.vals_domain
      vals_neg_iff := by rw [hv]; exact hwL0.vals_neg_iff
      trail_vals_true := by rw [hv, ht]; exact hwL0.trail_vals_true
      vals_pos_on_trail := by rw [hv, hl, ht]; exact hwL0.vals_pos_on_trail
      vals_lvl_le := by rw [hv, hl]; exact hwL0.vals_lvl_le
      dec_earliest := by rw [hl, ht, hrsn]; exact hwL0.dec_earliest
      levels_inhabited := by rw [hl, ht]; exact hwL0.levels_inhabited
      vals_level0_sound := by rw [hv, hl]; exact hwL0.vals_level0_sound
      trail_pos_inv := by rw [htp, ht]; exact hwL0.trail_pos_inv
      vals_level0_rsn_none := by rw [hv, hl, hrsn]; exact hwL0.vals_level0_rsn_none
      frame_trail_lt := by rw [hft]; exact hwL0.frame_trail_lt
      frame_trail_mono := by rw [hft]; exact hwL0.frame_trail_mono
      frame_trail_before_lt := by rw [hft, hl, ht]; exact hwL0.frame_trail_before_lt
      reason_inv := fun idx hidx hne => by
        rw [ht, hrsn] at hne ⊢; rw [hv, hl]
        have hri := hwL0.reason_inv idx hidx hne
        simp only [FullHdr.set_arena_len, hdst_tn] at hri ⊢
        by_cases hbin : (vsL.reason[(vsL.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hbin] at hri ⊢; exact hri
        · rw [ite_eq_right hbin] at hri ⊢
          have hrf : (vsL.reason[(vsL.trail[idx]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32).toNat ∈ arenaClauseRefs vsL.arena dst.toNat := hri.1
          exact ⟨hrefs_C ▸ hrf, (hcongr_C _ hrf).1.trans hri.2.1,
            fun q hq => hri.2.2 q ((hcongr_C _ hrf).2 ▸ hq)⟩
      reason_lit_mem := fun idx hidx hne hlg => by
        rw [ht, hrsn] at hne hlg ⊢
        have hri := hwL0.reason_inv idx hidx hne
        simp only [FullHdr.set_arena_len, hdst_tn, ite_eq_right (not_not.mpr hlg)] at hri
        rw [(hcongr_C _ hri.1).2]; exact hwL0.reason_lit_mem idx hidx hne hlg }

public theorem postCopy_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr : BitVec 64)
    (mC : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre hL hC : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs0 vsPre vsL vsC : ArrVals) (R : Mem 64 → Prop)
    (start rwL : Nat) (src dst first_red irred redd st nsrc : BitVec 64)
    (hdr0 old_sz : BitVec 32) (has_iar new_unit : Bool)
    (Js_loop : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hb0 : DenseHdrBounds h0) (hdm0 : h0.dense_mode = 0#64)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values) (hrsnsPtr : rsnsPtr = h0.reason)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs0 a)
    (hpre_rsn_mk : 0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
      (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_fit : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hsz3 : 3 ≤ old_sz.toNat)
    (hsrc_lits : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
      arenaClauseLits vsPre.arena src.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hcmpD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htailL : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red)
    (hrootL : hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hL.trail_end.toNat) ∧
        ∃ l < 2 * hL.cur_vars.toNat, vsL.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_root : new_unit = true → hL.cur_level = 0#64)
    (hposL : 0 < hL.cur_level.toNat → new_unit = false ∧ hL.cur_level = h0.cur_level ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values)
    (hpreC : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsC.arena[i]? = vsL.arena[i]?)
    (hCL : hC = hL) (hna : ∀ a, a ≠ .arena → vsC a = vsL a)
    (harC_len : vsC.arena.length = hC.arena_cap.toNat)
    (hnew3 : 3 ≤ st.toNat) (hst_le : st.toNat ≤ old_sz.toNat)
    (hnew_lt : ∀ j < st.toNat,
      (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * hL.cur_vars.toNat)
    (hsub : List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)
      (((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l ∈ ((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat ∨
      (l < 2 * hL.cur_vars.toNat ∧ (vsL.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vsL.values[l]?.getD 0#8 = 0xFF#8))
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)))
    (hmC : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC)
    (hLoop : ∀ dst' first_red' irred' redd' (has_iar' new_unit' : Bool) m',
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' ∧ (∃ QR : Mem 64 → Prop, (Eq (hC.At hp) ⋆ QR) m') →
      Js_loop (decide (hC.cur_level = 0#64), nsrc, dst', first_red', irred', redd',
        has_iar', new_unit', ()) m') :
    wp Γ Q X
      (postCopyAst arPtr valsPtr rsnsPtr h0.cur_vars src dst first_red irred redd st nsrc
        hdr0 has_iar (decide (hC.cur_level = 0#64)) new_unit Js_loop) mC := by
  have _ := hsz3; unfold postCopyAst
  have hcap29 : h0.arena_cap.toNat < 2 ^ 29 := sc_lt29 hb0.arena_cap_lt
  have hsrc3 : src.toNat + 3 ≤ h0.arena_len.toNat := Nat.le_trans (Nat.le_add_right _ _) hsrc_fit
  have hsrc_lt : src.toNat < h0.arena_len.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hsrc3
  have hdst_al : dst.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hdst_src 3) _) hsrc_fit
  have hfit0 : dst.toNat + 3 + st.toNat ≤ h0.arena_cap.toNat :=
    Nat.le_trans (Nat.add_le_add_left hst_le _) (Nat.le_trans hdst_al hb0.arena_len_le)
  have hdst3 : dst.toNat + 3 ≤ h0.arena_cap.toNat := Nat.le_trans (Nat.le_add_right _ _) hfit0
  have hst_lt29 : st.toNat < 2 ^ 29 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hfit0) hcap29
  have hdst_lt29 : dst.toNat < 2 ^ 29 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hdst3) hcap29
  have hcapL : hL.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hrelL.cf.cfg
  have hcapC : hC.arena_cap = h0.arena_cap := hCL ▸ hcapL
  have harC_ptr : hC.arena = arPtr :=
    hCL.symm ▸ (cfgEq_fields hrelL.cf.cfg).2.1.symm.trans harPtr.symm
  have harC_0 : vsC.arena.length = h0.arena_cap.toNat := hcapC ▸ harC_len
  have hd0_lt : dst.toNat < vsC.arena.length :=
    harC_0.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hdst3
  have hd1_lt : dst.toNat + 1 < vsC.arena.length :=
    harC_0.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _) hdst3
  have hd2_lt : dst.toNat + 2 < vsC.arena.length :=
    harC_0.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hdst3
  have hd1_eq : (dst + 1).toNat = dst.toNat + 1 :=
    sc_add64 (b := 1#64) (Nat.lt_trans (Nat.add_lt_add_right hdst_lt29 1) (by decide))
  have hd2_eq : (dst + 2).toNat = dst.toNat + 2 :=
    sc_add64 (b := 2#64) (Nat.lt_trans (Nat.add_lt_add_right hdst_lt29 2) (by decide))
  let arenaRest := sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))
  have hmC_box : (array (t := i32) hC.arena vsC.arena ⋆ PostCopyArTailBox hp hC vsC R) mC := by
    rw [ArrSet.carve [.arena] (by decide) (by decide) (by decide)] at hmC
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp] at hmC
    dsimp only [PostCopyArTailBox]
    exact sc_sep_open_ar (Eq (hC.At hp)) (array (t := i32) hC.arena vsC.arena)
      (ArrSet hC arenaRest vsC) R ▸ hmC
  have pack_arC : ∀ (ar' : List (BitVec 32)) (m' : Mem 64),
      (array (t := i32) hC.arena ar' ⋆ PostCopyArTailBox hp hC vsC R) m' →
      (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs (vsC.set .arena ar') ⋆ R) m' := by
    intro ar' m' hm'
    dsimp only [PostCopyArTailBox] at hm'
    have hrest_eq : ArrSet hC arenaRest vsC = ArrSet hC arenaRest (vsC.set .arena ar') :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .arena := fun e => by have := (List.mem_filter.mp ha).2; simp [e] at this
        exact (ArrVals.get_set_ne vsC hne ar').symm
    rw [ArrSet.carve [.arena] (by decide) (by decide) (by decide), ← hrest_eq]
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
    exact (sc_sep_open_ar (Eq (hC.At hp)) (array (t := i32) hC.arena ar')
      (ArrSet hC arenaRest vsC) R).symm ▸ hm'
  rw [← harC_ptr]
  refine sc_trunc64 <| head_wp_or (va := 8388608#32) (vb := 2097152#32) rfl rfl <|
    head_wp_not_bits (va := 8388608#32 ||| 2097152#32) rfl <|
    head_wp_and (va := hdr0) (vb := ~~~(8388608#32 ||| 2097152#32)) rfl rfl <| sc_idx <|
    head_wp_store rfl (sc_addr4 rfl)
      (store_array (t := i32) _ (by decide) hd0_lt hmC_box) fun m1 hm1 =>
    sc_add64_i <| sc_idx <|
    head_wp_store rfl (sc_addr4 rfl)
      (store_array (t := i32) (2#32) (by decide)
        (by dsimp only; rw [List.length_set, hd1_eq]; exact hd1_lt) hm1)
      fun m2 hm2 =>
    sc_add64_i <| sc_idx <|
    head_wp_store rfl (sc_addr4 rfl)
      (store_array (t := i32) (st.setWidth 32) (by decide)
        (by dsimp only; rw [List.length_set, List.length_set, hd2_eq]; exact hd2_lt) hm2)
      fun m_step hm3 => ?_
  have hm_step := pack_arC _ m_step hm3
  rw [sc_tr32_ofNat st] at hm_step ⊢
  unfold postCopyPostHdrAst
  have hbC : DenseHdrBounds hC := hCL ▸ hbL
  have hlenC : ArrLensOk hC sparseCollectArrs vsC := fun a ha => by
    by_cases har : a = .arena
    · subst har; exact harC_len
    · rw [hCL, hna a har]; exact hlenL a ha
  have hvsC_v : vsC.values = vsL.values := by simpa [arrset_simp] using hna .values (by decide)
  have hrelC : SweepHdrRel h0 hC vs0 vsC :=
    { cf := hCL ▸ hrelL.cf, cl_le := hCL ▸ hrelL.cl_le,
      ft_pos := fun hp => (hna .frame_trail (by decide)).trans (hrelL.ft_pos (hCL ▸ hp)),
      ll := (hna .last_learned (by decide)).trans hrelL.ll,
      unw := fun a ha => (hna a (fun e => ha (e ▸ by decide))).trans (hrelL.unw a ha),
      te_le := hCL ▸ hrelL.te_le,
      vals_mono0 := fun h0c l hl hne => by rw [hvsC_v]; exact hrelL.vals_mono0 h0c l hl hne,
      oom_eq := hCL ▸ hrelL.oom_eq }
  have hC_mv : hC.max_vars = h0.max_vars := hCL ▸ congrArg FullHdrCfg.max_vars hrelL.cf.cfg
  have hcvC : hC.cur_vars = h0.cur_vars := hCL ▸ hrelL.cf.cur_vars
  have halL : hL.arena_len = h0.arena_len := hrelL.cf.arena_len
  have harL_0 : vsL.arena.length = h0.arena_cap.toNat := hcapL ▸ hlenL .arena (by decide)
  have hdst_le0 : dst.toNat ≤ h0.arena_len.toNat := Nat.le_trans hdst_src (Nat.le_of_lt hsrc_lt)
  have hst_le0 : start ≤ h0.arena_len.toNat := Nat.le_trans hst_dst hdst_le0
  have hst_cap : start ≤ h0.arena_cap.toNat := Nat.le_trans hst_le0 hb0.arena_len_le
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_le0 hb0.arena_len_le
  have hpre_lt : ∀ i < dst.toNat, vsC.arena[i]? = vsL.arena[i]? := fun i hi =>
    hpreC i (Or.inl (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))
  have hcmpS_C_pair := compactRange_of_prefix_agree hcmpS (harL_0.symm ▸ hst_cap)
    (harC_0.symm ▸ hst_cap) (fun i hi => hpre_lt i (Nat.lt_of_lt_of_le hi hst_dst))
  have hkeep_lt : ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < start →
      r ∈ arenaClauseRefs vsC.arena hC.arena_len.toNat := fun r hr hrlt => by
    have h1 := compactRange_refs_lt hcmpS (halL.symm ▸ hst_le0) r hr hrlt
    rw [← hcmpS_C_pair.2.1] at h1
    exact (arenaClauseRefs_mono_prefix (hCL.symm ▸ halL.symm ▸ hst_le0)
      hcmpS_C_pair.1.arena r h1).1
  have hrelL_pre : SweepHdrRel h0 hL vsPre vsL :=
    { hrelL with
      ft_pos := fun hp => (hrelL.ft_pos hp).trans (hpre_vs .frame_trail (by decide)).symm,
      ll := hrelL.ll.trans (hpre_vs .last_learned (by decide)).symm,
      unw := fun a ha => (hrelL.unw a ha).trans (hpre_vs a (fun e => ha (e ▸ by decide))).symm,
      vals_mono0 := fun h0c l hl hne => by
        have hvsP_v : vsPre.values = vs0.values := by
          simpa [arrset_simp] using hpre_vs .values (by decide)
        rw [hvsP_v] at hne ⊢; exact hrelL.vals_mono0 h0c l hl hne }
  obtain ⟨hnew_lt0, hnew_sub0, hnew_drop0, hnew_ent0, hlayC, hltC⟩ :=
    sweep_copy_new_props hrelL_pre hltL hlayL hkeep_lt hCL hna hnew_lt hsub hdrop hent hsrc_lits
  have hfit : dst.toNat + 3 + st.toNat ≤ hC.arena_cap.toNat := hcapC.symm ▸ hfit0
  have hdst_nxt_src : dst.toNat + 3 + st.toNat ≤ nsrc.toNat ∧
      dst.toNat + 3 + old_sz.toNat ≤ nsrc.toNat := by
    have hwf := hwPre.arena.refs_wf src.toNat (hpre_al ▸ hsrc_mem)
    have hnx : src.toNat + 3 + arenaClauseSize vsPre.arena src.toNat ≤ nsrc.toNat := by
      rw [hnsrc_eq, ← hpre_al]; exact hwf.2.2.1
    have hold_sz_eq : old_sz.toNat ≤ arenaClauseSize vsPre.arena src.toNat := by
      have hlen1 := congrArg List.length hsrc_lits
      unfold arenaClauseLits at hlen1
      simp only [List.length_map, List.length_take, List.length_drop, harL_0] at hlen1
      have hmin : old_sz.toNat ≤ h0.arena_cap.toNat - (src.toNat + 3) :=
        Nat.le_sub_of_add_le' (Nat.le_trans hsrc_fit hb0.arena_len_le)
      rw [Nat.min_eq_left hmin] at hlen1; exact hlen1 ▸ Nat.min_le_left _ _
    have h2 : dst.toNat + 3 + old_sz.toNat ≤ nsrc.toNat :=
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hdst_src 3) hold_sz_eq) hnx
    exact ⟨Nat.le_trans (Nat.add_le_add_left hst_le _) h2, h2⟩
  have hcmpC_D : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsC.arena :=
    (compactRange_of_prefix_agree hcmpD (harL_0.symm ▸ hdst_cap)
      (harC_0.symm ▸ hdst_cap) hpre_lt).1
  have hcongr_C : ∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
      arenaClauseGarb vsC.arena r = arenaClauseGarb vsL.arena r ∧
      arenaClauseLits vsC.arena r = arenaClauseLits vsL.arena r := fun r hr => by
    have hbd := hcmpD.arena.refs_wf r hr; have hrb := Nat.le_trans hbd.2.2.1 hbd.2.2.2.1
    have hr_lt : r < dst.toNat :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.add_pos_left (by decide : 0 < 3) _))
        (Nat.add_assoc _ _ _ ▸ hrb)
    have hr2_lt : r + 2 < dst.toNat :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r)
        (Nat.le_add_right _ _)) hrb
    exact ⟨by unfold arenaClauseGarb arenaHdr; rw [hpre_lt r hr_lt],
      arenaClauseLits_eq_of_hold (harL_0.symm ▸ Nat.le_trans hrb hdst_cap)
        (by
          unfold arenaClauseSize; rw [hpre_lt (r + 2) hr2_lt, harC_0]
          exact Nat.le_trans hrb hdst_cap)
        (by unfold arenaClauseSize; rw [hpre_lt (r + 2) hr2_lt])
        (fun j hj => hpre_lt (r + 3 + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hrb))⟩
  have hrefs_C : arenaClauseRefs vsC.arena dst.toNat = arenaClauseRefs vsL.arena dst.toNat :=
    arenaClauseRefs_congr fun r hr => by
      have hbd := hcmpD.arena.refs_wf r hr; have hrb := Nat.le_trans hbd.2.2.1 hbd.2.2.2.1
      have hr_lt : r < dst.toNat :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.add_pos_left (by decide : 0 < 3) _))
          (Nat.add_assoc _ _ _ ▸ hrb)
      have hr2_lt : r + 2 < dst.toNat :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r)
          (Nat.le_add_right _ _)) hrb
      exact arenaNextOff_congr_block (hpre_lt r hr_lt) (hpre_lt (r + 2) hr2_lt)
        (fun i _ hi2 => hpre_lt i (Nat.lt_of_lt_of_le hi2 hbd.2.2.2.1))
  have hkeep_dst : ∀ r ∈ arenaClauseRefs vsC.arena hC.arena_len.toNat, r < start →
      r ∈ arenaClauseRefs vsC.arena dst.toNat := fun r hr hrlt =>
    (arenaClauseRefs_mono_prefix hst_dst hcmpS_C_pair.1.arena r
      (compactRange_refs_lt hcmpS_C_pair.1 (hCL.symm ▸ halL.symm ▸ hst_le0) r hr hrlt)).1
  have hrootC : hC.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hC.trail_end.toNat) ∧
        ∃ l < 2 * hC.cur_vars.toNat, vsC.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) := fun hcl0 => by
    obtain ⟨hwL0, hnu0⟩ := hrootL (hCL ▸ hcl0)
    refine ⟨coreWitnessInv_copy_arena (hCL ▸ hwL0) hna (hCL ▸ hrelL.cf.dense_mode.trans hdm0)
      (hcvC ▸ hcmpC_D) hlayC hltC hkeep_dst hrefs_C hcongr_C dst.isLt, fun hnu => ?_⟩
    obtain ⟨hte, l, hl_lt, hv1, hv0⟩ := hnu0 hnu
    exact ⟨fun h0c => hCL.symm ▸ hte h0c, l, hCL.symm ▸ hl_lt, hvsC_v.symm ▸ hv1, hv0⟩
  have hposC : 0 < hC.cur_level.toNat → new_unit = false ∧ hC.cur_level = h0.cur_level ∧
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧ hC.unflushed = h0.unflushed ∧
      vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena vsPre.level vsPre.values := by
    intro hp0
    obtain ⟨hnu, hcl, hv, hl, ht, htp, hte, hu, hpv, hpl, hrm⟩ := hposL (hCL ▸ hp0)
    exact ⟨hnu, hCL ▸ hcl, (hna .values (by decide)).trans hv, (hna .level (by decide)).trans hl,
      (hna .trail (by decide)).trans ht, (hna .trail_pos (by decide)).trans htp, hCL ▸ hte,
      hCL ▸ hu, hpv, hpl, SweepReasonMapInv.congr_rsns_arena rfl (hna .reason (by decide)) hrm⟩
  have hvalC_ptr : hC.values = valsPtr :=
    (show hC.values = h0.values from congrArg FullHdrCfg.values hrelC.cf.cfg).trans hvalsPtr.symm
  have hrsnC_ptr : hC.reason = rsnsPtr :=
    (show hC.reason = h0.reason from congrArg FullHdrCfg.reason hrelC.cf.cfg).trans hrsnsPtr.symm
  have hnsz32_eq : (BitVec.ofNat 32 st.toNat).toNat = st.toNat :=
    bv32_ofNat_toNat (sc_lt32 hst_lt29)
  obtain ⟨arH, harH_len, hpreH, hbodyH, harH_0, hszH, _, hcmpH, hdst_inH, happendH, hmH⟩ :=
    sweep_write_hdr_wrap (hp := hp) hbC hcvC hcmpC_D hst_dst hcongr_C hrefs_C hnew3 harC_len
      hfit hd1_eq hd2_eq hnsz32_eq (hpre_al ▸ hsrc_mem) hng_src hhdr_orig (hpre_al ▸ hpre_nd)
      hnew_lt0 hnew_sub0 hnew_ent0 hm_step
  have happH : arenaClauseRefs arH (dst.toNat + 3 + st.toNat) =
        arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arH dst.toNat = false ∧
      List.Sublist (arenaClauseLits arH dst.toNat) (arenaClauseLits vsPre.arena src.toNat) ∧
      (0 < hC.cur_level.toNat → ∀ l ∈ arenaClauseLits vsPre.arena src.toNat,
        l ∈ arenaClauseLits arH dst.toNat ∨
        (l < 2 * h0.cur_vars.toNat ∧ (vsPre.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vsPre.values[l]?.getD 0#8 = 0xFF#8)) := by
    refine ⟨happendH.1, happendH.2.1, happendH.2.2.1, happendH.2.2.2, fun hp0 l hl => ?_⟩
    obtain ⟨_, _, hvL, hlvL, _, _, _, _, hvp, hlp, _⟩ := hposL (hCL ▸ hp0)
    rcases hnew_drop0 l hl with hkeep | h0d
    · left; unfold arenaClauseLits
      rw [show arenaClauseSize arH dst.toNat = st.toNat from hszH]
      have hdropH : (arH.drop (dst.toNat + 3)).take st.toNat =
          (vsC.arena.drop (dst.toNat + 3)).take st.toNat := by
        refine List.ext_getElem (by simp [harH_len, harC_len]) fun j hj1 _ => ?_
        have hj : j < st.toNat := by
          simp only [List.length_take, List.length_drop, harH_len] at hj1
          exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
        simp only [List.getElem_take, List.getElem_drop]
        have hj_ar : dst.toNat + 3 + j < arH.length :=
          harH_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit
        have h1 := hbodyH (dst.toNat + 3 + j) (Nat.le_add_right _ _)
        rw [List.getElem?_eq_getElem hj_ar,
          List.getElem?_eq_getElem (harC_len.symm ▸ harH_len ▸ hj_ar)] at h1
        exact Option.some.inj h1
      rwa [hdropH]
    · right; rwa [hlvL, ← hlp, hvL, ← hvp] at h0d
  refine wp_join0 (PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R start src dst first_red st
      hdr0) ?_ fun Js hJs => ?_
  · rintro _ mR ⟨arR, rsnsR, harR_l, hrsR_l, hpreR, hbodyR, hcmpR, hdst_inR, happR, hflR, hredR,
      hszR, hrs_lt, hrs_ff, hrs_src, hrs_r0, hmkR, hmR⟩
    rw [Blocks.get_here]
    let fr' := if (hdr0 &&& 0x00400000#32) ≠ 0#32 then
      (if first_red = 0xFFFFFFFF#64 then dst else first_red) else first_red
    let irred' := if (hdr0 &&& 0x00400000#32) ≠ 0#32 then irred else irred + 1
    let redd' := if (hdr0 &&& 0x00400000#32) ≠ 0#32 then redd + 1 else redd
    let has_iar' := if (hdr0 &&& 0x00400000#32) ≠ 0#32 then has_iar else
      (if first_red ≠ 0xFFFFFFFF#64 then true else has_iar)
    refine wp_join_state_pure
      (fun (_ : Unit) => (fr', irred', redd', has_iar', PUnit.unit)) (fun _ => True) ?_ ?_
    · intro _ _ _
      have hdst_tn : BitVec.ofNat 64 (dst.toNat + 3 + st.toNat) =
          dst + 3 + (BitVec.ofNat 32 st.toNat).setWidth 64 :=
        BitVec.eq_of_toNat_eq (by
          have hd3 : (dst + 3).toNat = dst.toNat + 3 :=
            sc_add64 (b := 3#64) (Nat.lt_trans (Nat.add_lt_add_right hdst_lt29 3) (by decide))
          have hfit64 := sc_lt64 (Nat.lt_of_le_of_lt hfit0 hcap29)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit64,
            sc_add64 (by rw [hd3, sc_z64, hnsz32_eq]; exact hfit64), hd3, sc_z64, hnsz32_eq])
      rw [Blocks.get_here]
      refine sc_add64_i <| sc_zext <| sc_add64_v <|
        head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [← hdst_tn]) <|
        hLoop _ _ _ _ _ _ mR
          ⟨sweep_keep_step (vsL := vsL) hwPre hpre_cv hpre_al hst_dst hdst_src hsrc3
            hsrc_mem hnsrc_eq hhas_iar hdm0 hbC hlenC hrelC hlayC hltC hwokL hst_inL hcmpD hcmpS
            htailL (hCL ▸ hfrL) hrootC (fun h => hCL ▸ hnu_root h) hposC
            (fun _ => hna .reason (by decide))
            ⟨hna .watch_vec (by decide), hna .watch_stk (by decide)⟩
            (fun hp0 => (hposL (hCL ▸ hp0)).2.2.1) hnew3 hfit0 hdst_nxt_src.1 harL_0 harC_0
            harR_l hrsR_l hpreR hpre_lt hbodyR
            (fun j hj1 _ => hpreC j (Or.inr (Nat.le_trans hdst_nxt_src.2 hj1))) hcmpR hdst_inR
            ⟨happR.1, happR.2.1, happR.2.2.1, fun hp0 => ⟨happR.2.2.2.1, happR.2.2.2.2 hp0⟩⟩
            hflR hredR hszR rfl rfl hrs_lt hrs_ff hrs_src hrs_r0 hmkR hmR,
          ArrSet hC sparseCollectArrs ((vsC.set .arena arR).set .reason rsnsR) ⋆ R,
          by rwa [sep_assoc] at hmR⟩
    · intro _ hJsk
      have hk := hJsk () trivial
      refine sc_jnz_and32_ne0 (fun hred_t => ?_) fun hred_f => ?_
      · change (hdr0 &&& 0x00400000#32) ≠ 0#32 at hred_t
        let frT := if first_red = 0xFFFFFFFF#64 then dst else first_red
        refine wp_join_state_pure (fun (_ : Unit) => (frT, PUnit.unit)) (fun _ => True)
          (fun _ _ _ => by
            rw [Blocks.get_here]
            refine sc_add64_i <| head_wp_jump rfl rfl ?_
            dsimp only [fr', irred', redd', has_iar', frT] at hk
            rw [ite_eq_left hred_t, ite_eq_left hred_t, ite_eq_left hred_t,
              ite_eq_left hred_t] at hk
            exact hk)
          fun _ hJsin => sc_jnz_eq64 (va := first_red) (vb := 0xFFFFFFFF#64) rfl rfl
            (fun hfe => head_wp_jump rfl rfl (by
              have h0 := hJsin () trivial; dsimp only [frT] at h0
              rw [ite_eq_left hfe] at h0; exact h0))
            (fun hne => head_wp_jump rfl rfl (by
              have h0 := hJsin () trivial; dsimp only [frT] at h0
              rw [ite_eq_right hne] at h0; exact h0))
      · change (hdr0 &&& 0x00400000#32) = 0#32 at hred_f
        let iarF := if first_red ≠ 0xFFFFFFFF#64 then true else has_iar
        refine wp_join_state_pure (fun (_ : Unit) => (iarF, PUnit.unit)) (fun _ => True)
          (fun _ _ _ => by
            rw [Blocks.get_here]
            refine sc_add64_i <| head_wp_jump rfl rfl ?_
            dsimp only [fr', irred', redd', has_iar', iarF] at hk
            rw [ite_eq_right (not_not.mpr hred_f), ite_eq_right (not_not.mpr hred_f),
              ite_eq_right (not_not.mpr hred_f), ite_eq_right (not_not.mpr hred_f)] at hk
            exact hk)
          fun _ hJsin => sc_jnz_ne64 (va := first_red) (vb := 0xFFFFFFFF#64) rfl rfl
            (fun hne => head_wp_jump rfl rfl (by
              have h0 := hJsin () trivial; dsimp only [iarF] at h0
              rw [ite_eq_left hne] at h0; exact h0))
            (fun hfe => head_wp_jump rfl rfl (by
              have h0 := hJsin () trivial; dsimp only [iarF] at h0
              rw [ite_eq_right (not_not.mpr hfe)] at h0; exact h0))
  · exact postCopy_rsn_wp Γ hp hC.arena valsPtr rsnsPtr m_step Q X h0 hPre hC F0 F_cur vs0 vsPre
      vsL vsC arH R start src dst first_red st hdr0 Js hb0 hcapC hC_mv hcvC rfl hvalC_ptr
      hrsnC_ptr hwPre hpre_cv hpre_al hpre_nd hpre_rsn_mk hst_dst hdst_src hsrc_lt hhdr_orig
      hng_src hlenC (fun hc0 => (hrootC hc0).1)
      (fun hp0 => let p := hposC hp0; ⟨p.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2⟩)
      hnew3 (sc_lt32 hst_lt29) hfit0 harH_len hpreH
      (fun j hj => hbodyH j (Nat.le_trans (Nat.le_add_right _ _) hj)) harH_0 hszH hcmpH hdst_inH
      happH hmH hJs

end LeanQbe.T.Examples.Kissat.Proofs.Collect
