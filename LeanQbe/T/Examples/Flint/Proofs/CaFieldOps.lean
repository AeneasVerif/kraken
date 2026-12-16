/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldEval
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Soundness Proofs for Calcium Field Ops (`Flint/Proofs/CaFieldOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/CaField.lean` (`flintCaField_fns` Fns 18–20):
* `ca_collect_exts_desc` (transitive radical closure + deduplication + descending sort)
* `ca_ctx_field_mpoly_from_exts` (find or create `CA_FIELD_MPOLY` field)
* `ca_field_build_ideal_vieta` (closed-form monic triangular Vieta lex GB builder).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_ret_store_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off v : BitVec 64} {rv : Arg Val i64}
    (h : storeOk m i64 (p + off)) (hk : Q (rv.val, ()) (storeMem m i64 (p + off) v)) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm off)) fun p1 =>
      .store (t := i64) (Arg.var v) (Arg.var p1.1) (.ret (rv, ()))) m := by
  fsteps_straight; exact ⟨h, by fsteps_straight; exact hk⟩

private theorem cfo_bv64_add1 {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem cfo_bv64_sub1 {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]; rfl

private theorem cfo_bv64_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem cfo_list_lt_of_some {α : Type _} {l : List α} {i : Nat} {v : α}
    (h : l[i]? = some v) : i < l.length :=
  Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at h; cases h

private theorem cfo_sub1_lt_of_le {a b : Nat} (ha : 0 < a) (h : a ≤ b) : a - 1 < b :=
  Nat.lt_of_lt_of_le (Nat.sub_lt ha Nat.zero_lt_one) h

private theorem cfo_lt_of_le_sub1 {a b : Nat} (hb : 0 < b) (h : a ≤ b - 1) : a < b :=
  Nat.lt_of_le_of_lt h (Nat.sub_lt hb Nat.zero_lt_one)

private theorem cfo_mul8_lt64 {n : Nat} (h : n < 2 ^ 24) : 8 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)

private theorem cfo_mul8_align {n : Nat} : (8 * n + 7) / 8 * 8 = 8 * n := by
  rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_comm]

private theorem cfo_mul96_split {c n : Nat} (h : n < c) :
    96 * (c - n) = 96 + 96 * (c - (n + 1)) := by
  have hsub : c - n = 1 + (c - (n + 1)) := by
    rw [← Nat.sub_sub, Nat.add_comm]; exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt h)).symm
  rw [hsub, Nat.mul_add, Nat.mul_one]

private theorem cfo_mul96_le64 {c n : Nat} (h : c < 2 ^ 24) :
    96 * (c - n) ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.mul_le_mul_left 96 (Nat.sub_le c n))
    (Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)))

private theorem cfo_sub_sub_add {a b c : Nat} (h : c ≤ a - b) (hba : b ≤ a) : b + c ≤ a := by
  have h1 := Nat.add_le_add_left h b; rwa [Nat.add_sub_of_le hba] at h1

private theorem cfo_add_lt_of_le_sub {a b c d : Nat} (h1 : a ≤ b) (h2 : b < c) (h3 : c < d) :
    a + 1 < d := Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 1) (Nat.lt_of_le_of_lt h2 h3)

public section

/-! ## Shared `array64` Load / Store & `CaExtEntry` Helpers -/

theorem array64_load_idxC : ∀ (ws : List (BitVec 64)) (p : BitVec 64)
    (F : Mem 64 → Prop) (m : Mem 64), (array64 p ws ⋆ F) m →
    ∀ (i : Nat) (hi : i < ws.length),
      loadVal m i64 (p + BitVec.ofNat 64 i * 8#64) = some (ws[i]'hi)
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: ws, p, F, m, hm, 0, _ => by
    dsimp only [array64, array] at hm
    simpa using loadVal_cell64 (fperm% hm : (cell64 p w ⋆ _) m)
  | w :: ws, p, F, m, hm, i + 1, hi => by
    dsimp only [array64, array] at hm
    have hrec := array64_load_idxC ws (p + 8#64) (cell64 p w ⋆ F) m
      (fperm% hm) i (Nat.lt_of_succ_lt_succ hi)
    have haddr : p + 8#64 + BitVec.ofNat 64 i * 8#64 = p + BitVec.ofNat 64 (i + 1) * 8#64 := by
      rw [BitVec.add_assoc, BitVec.mul_comm (BitVec.ofNat 64 i),
          BitVec.mul_comm (BitVec.ofNat 64 (i + 1)),
          bv64_mul_nat_ofNat, bv64_mul_nat_ofNat, ← BitVec.ofNat_add]
      congr 2; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    simpa [haddr] using hrec

theorem array64_store_idxC : ∀ (ws : List (BitVec 64)) (p : BitVec 64)
    (F : Mem 64 → Prop) (m : Mem 64), (array64 p ws ⋆ F) m →
    ∀ (i : Nat) (_hi : i < ws.length) (v : BitVec 64),
      storeOk m i64 (p + BitVec.ofNat 64 i * 8#64) ∧
      (array64 p (ws.set i v) ⋆ F)
        (storeMem m i64 (p + BitVec.ofNat 64 i * 8#64) v)
  | [], _, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | w :: ws, p, F, m, hm, 0, _, v => by
    dsimp only [array64, array, List.set] at hm ⊢
    obtain ⟨hok, hm'⟩ := store_cell64 v (fperm% hm : (cell64 p w ⋆ _) m)
    have h0 : p + BitVec.ofNat 64 0 * 8#64 = p := by
      rw [show BitVec.ofNat 64 0 * 8#64 = 0#64 from rfl, BitVec.add_zero]
    rw [h0]
    exact ⟨hok, fperm% hm'⟩
  | w :: ws, p, F, m, hm, i + 1, hi, v => by
    dsimp only [array64, array, List.set] at hm ⊢
    obtain ⟨hok, hm'⟩ := array64_store_idxC ws (p + 8#64) (cell64 p w ⋆ F) m
      (fperm% hm) i (Nat.lt_of_succ_lt_succ hi) v
    have haddr : p + 8#64 + BitVec.ofNat 64 i * 8#64 = p + BitVec.ofNat 64 (i + 1) * 8#64 := by
      rw [BitVec.add_assoc, BitVec.mul_comm (BitVec.ofNat 64 i),
          BitVec.mul_comm (BitVec.ofNat 64 (i + 1)),
          bv64_mul_nat_ofNat, bv64_mul_nat_ofNat, ← BitVec.ofNat_add]
      congr 2; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [haddr] at hok hm'
    exact ⟨hok, fperm% hm'⟩

private theorem getD_eq_getElem {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0#64 = xs[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private theorem caExtFullAt_load_kind_arg {st : PoolState} {p : BitVec 64} {e : CaExtEntry}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (CaExtFullAt st p e ⋆ F) m) :
    loadVal m i64 p = some (caExtTag e.kind) ∧
    loadVal m i64 (p + 16#64) = some (match e.argIdx with
      | some i => BitVec.ofNat 64 i | none => 0xFFFFFFFFFFFFFFFF#64) := by
  obtain ⟨m1, m2, rfl, hd, ⟨h, aux, h1⟩, _⟩ := sep_iff.mp hm
  have hsub : memSub m1 (m1.union m2) := memSub_union_left hd
  have hld0 : loadVal m1 i64 p = some (caExtTag e.kind) :=
    loadVal_cell64 (fperm% h1)
  have hld16 : loadVal m1 i64 (p + 16#64) = some (match e.argIdx with
      | some i => BitVec.ofNat 64 i | none => 0xFFFFFFFFFFFFFFFF#64) := by
    cases harg : e.argIdx with
    | none => rw [harg] at h1; exact loadVal_cell64 (fperm% h1)
    | some idx => rw [harg] at h1; exact loadVal_cell64 (fperm% h1)
  exact ⟨loadVal_of_memSub hsub hld0, loadVal_of_memSub hsub hld16⟩

private theorem caCtxFullAt_load_ext_kind_arg {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < cs.exts.length)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * i)) = some (caExtTag (cs.exts[i]'hi).kind) ∧
    loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * i) + 16#64) =
      some (match (cs.exts[i]'hi).argIdx with
        | some a => BitVec.ofNat 64 a | none => 0xFFFFFFFFFFFFFFFF#64) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, hsp, _, _⟩ := caExtArrayAt_split_idx hi
    (fperm% hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  exact caExtFullAt_load_kind_arg hsp

private theorem caCtxFullAt_load_arg_fieldIdx {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {aidx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (ha : aidx < cs.args.length)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ fi : BitVec 64,
      loadVal m i64 (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) = some fi ∧
      ((∀ tag, cs.args[aidx]'ha ≠ .special tag) → fi =
        BitVec.ofNat 64 (caElemFieldIdx (cs.args[aidx]'ha))) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  have hRd := caArgArrayAt_getElem_reads ha
    (fperm% hu : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) m)
  cases hx : cs.args[aidx]'ha with
  | rat q => rw [hx] at hRd; exact ⟨0#64, hRd.1, fun _ => rfl⟩
  | nf fi p => rw [hx] at hRd; exact ⟨BitVec.ofNat 64 fi, hRd.1, fun _ => rfl⟩
  | mpolyQ fi nx dx => rw [hx] at hRd; exact ⟨BitVec.ofNat 64 fi, hRd.1, fun _ => rfl⟩
  | special tag =>
    rw [hx] at hRd; obtain ⟨⟨fIdx, hld⟩, _, _⟩ := hRd
    exact ⟨fIdx, hld, fun h => absurd rfl (h tag)⟩

private theorem caCtxFullAt_load_field_len_ops {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfi : cs.fields[fi]? = some f)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 8#64) =
      some (BitVec.ofNat 64 f.extIdxs.length) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  have hlt : fi < cs.fields.length := cfo_list_lt_of_some hfi
  have hfeq : cs.fields[fi]'hlt = f :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hfi)
  obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hlt
    (fperm% hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hfeq] at hsp
  exact caFieldFullAt_load_len (m := m) (fperm% hsp)

private theorem caCtxFullAt_load_field_extIdx_ops {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfi : cs.fields[fi]? = some f)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ extPtr : BitVec 64,
      loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) = some extPtr ∧
      f.extIdxs.length ≤ 2 ^ 61 ∧
      ∀ (k : Nat) (hk : k < f.extIdxs.length),
        loadVal m i64 (extPtr + BitVec.ofNat 64 k * 8#64) =
          some (BitVec.ofNat 64 (f.extIdxs[k]'hk)) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  have hlt : fi < cs.fields.length := cfo_list_lt_of_some hfi
  have hfeq : cs.fields[fi]'hlt = f :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hfi)
  obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hlt
    (fperm% hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hfeq] at hsp
  exact caFieldFullAt_load_extIdx (m := m) (fperm% hsp)

/-! ## 18. `ca_collect_exts_desc_wp` (Fn 18) -/

/-- Phase 3 of `ca_collect_exts_desc`: descending insertion sort on `out_idxs[0..n)`. -/
private theorem ca_collect_exts_sort_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {L : CaCtxLayout} {ctx outPtr outLenPtr inPtr nv : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {inXs outBuf : List (BitVec 64)} {wOld : BitVec 64} {maxLen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : outBuf.length = maxLen) (hnLe : nv.toNat ≤ maxLen) (_hMaxLt : maxLen < 2 ^ 64)
    (hBnd : ∀ k, k < nv.toNat → (outBuf.getD k 0#64).toNat < cs.exts.length)
    (hCov : ∀ w ∈ inXs, ∃ k, k < nv.toNat ∧ outBuf[k]? = some w)
    (hNodup : ∀ a b, a < b → b < nv.toNat → outBuf.getD a 0#64 ≠ outBuf.getD b 0#64)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ array64 outPtr outBuf ⋆ cell64 outLenPtr wOld ⋆
           array64 inPtr inXs ⋆ R) m)
    (hPost : ∀ (outXs' : List (BitVec 64)) (m' : Mem 64),
      outXs'.length = maxLen →
      (∀ k, k < nv.toNat → (outXs'.getD k 0#64).toNat < cs.exts.length) →
      (∀ w ∈ inXs, ∃ k, k < nv.toNat ∧ outXs'[k]? = some w) →
      (∀ i j, i < j → j < nv.toNat →
        (outXs'.getD j 0#64).toNat < (outXs'.getD i 0#64).toNat) →
      (CaCtxFullAt L ctx st ar cs ⋆ array64 outPtr outXs' ⋆
       cell64 outLenPtr nv ⋆ array64 inPtr inXs ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons
          (fun p =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
              (Arg.var p.fst, Arg.var nv, ())⟩ fun p1 =>
            Expr.jnz (Arg.var p1.fst)
              (Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 8, ())⟩ fun p2 =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var outPtr, Arg.var p2.fst, ())⟩ fun p3 =>
               Expr.load i64 (Arg.var p3.fst) fun key =>
               Expr.group (sig := [[i64]])
                 (fun Js2 => Blocks.cons
                   (fun pj =>
                     Expr.group (sig := [[]])
                       (fun _ => Blocks.cons
                         (fun _ =>
                           Expr.let_ ⟨OpCode.mul i64, (Arg.var pj.fst, Arg.imm 8, ())⟩ fun o3 =>
                           Expr.let_
                             ⟨OpCode.add i64, (Arg.var outPtr, Arg.var o3.fst, ())⟩ fun a3 =>
                           Expr.store (t := i64) (Arg.var key) (Arg.var a3.fst)
                             (Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun ip1 =>
                              Expr.jump Js.fst (Arg.var ip1.fst, ())))
                         Blocks.nil)
                       (fun Js3 =>
                         Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
                           (Arg.var pj.fst, Arg.imm 0, ())⟩ fun gt0 =>
                         Expr.jnz (Arg.var gt0.fst)
                           (Expr.let_ ⟨OpCode.sub i64, (Arg.var pj.fst, Arg.imm 1, ())⟩ fun jm1 =>
                            Expr.let_ ⟨OpCode.mul i64, (Arg.var jm1.fst, Arg.imm 8, ())⟩ fun o1 =>
                            Expr.let_
                              ⟨OpCode.add i64, (Arg.var outPtr, Arg.var o1.fst, ())⟩ fun a1 =>
                            Expr.load i64 (Arg.var a1.fst) fun prev =>
                            Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                              (Arg.var prev, Arg.var key, ())⟩ fun lt =>
                            Expr.jnz (Arg.var lt.fst)
                              (Expr.let_ ⟨OpCode.mul i64, (Arg.var pj.fst, Arg.imm 8, ())⟩ fun o2 =>
                               Expr.let_
                                 ⟨OpCode.add i64, (Arg.var outPtr, Arg.var o2.fst, ())⟩ fun a2 =>
                               Expr.let_
                                 ⟨OpCode.sub i64, (Arg.var pj.fst, Arg.imm 1, ())⟩ fun jm2 =>
                               Expr.let_
                                 ⟨OpCode.mul i64, (Arg.var jm2.fst, Arg.imm 8, ())⟩ fun o3 =>
                               Expr.let_
                                 ⟨OpCode.add i64, (Arg.var outPtr, Arg.var o3.fst, ())⟩ fun a3 =>
                               Expr.load i64 (Arg.var a3.fst) fun prev2 =>
                               Expr.store (t := i64) (Arg.var prev2) (Arg.var a2.fst)
                                 (Expr.let_
                                   ⟨OpCode.sub i64, (Arg.var pj.fst, Arg.imm 1, ())⟩ fun jn =>
                                  Expr.jump Js2.fst (Arg.var jn.fst, ())))
                              (Expr.jump Js3.fst ()))
                           (Expr.jump Js3.fst ())))
                   Blocks.nil)
                 (fun Js2 => Expr.jump Js2.fst (Arg.var p.fst, ())))
              (Expr.store (t := i64) (Arg.var nv) (Arg.var outLenPtr)
                (Expr.ret (Arg.imm (t := i64) 1, ()))))
          Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm (t := i64) 1, ()))) m := by
  fwhile_vars (μ := fun iv => nv.toNat - iv.toNat)
    (inv := fun iv ml => ∃ xs : List (BitVec 64),
      xs.length = maxLen ∧
      (nv.toNat = 0 ∨ iv.toNat ≤ nv.toNat) ∧
      (∀ k, k < nv.toNat → (xs.getD k 0#64).toNat < cs.exts.length) ∧
      (∀ w ∈ inXs, ∃ k, k < nv.toNat ∧ xs[k]? = some w) ∧
      (∀ a b, a < b → b < nv.toNat → xs.getD a 0#64 ≠ xs.getD b 0#64) ∧
      (∀ a b, a < b → b < min iv.toNat nv.toNat →
        (xs.getD b 0#64).toNat < (xs.getD a 0#64).toNat) ∧
      (CaCtxFullAt L ctx st ar cs ⋆ array64 outPtr xs ⋆ cell64 outLenPtr wOld ⋆
       array64 inPtr inXs ⋆ R) ml)
  · rintro ⟨xs, hxsLen, hivLe, hBndL, hCovL, hNodupL, hSortL, hml⟩
    fsteps_straight; fbranch hivLt hivGe
    · -- iv < nv: insert key = xs[iv] into sorted prefix xs[0..iv)
      have hBackOuter := hBack
      have hnvLeXs : nv.toNat ≤ xs.length := hxsLen.symm ▸ hnLe
      have hivLtMax : iv.toNat < xs.length := Nat.lt_of_lt_of_le hivLt hnvLeXs
      have hldKey : loadVal ml i64 (outPtr + iv * 8#64) = some (xs[iv.toNat]'hivLtMax) := by
        simpa [bv64_ofNat_toNat_eq] using
          array64_load_idxC xs outPtr _ ml (fperm% hml) iv.toNat hivLtMax
      let key : BitVec 64 := xs[iv.toNat]'hivLtMax
      have hKeyLt : key.toNat < cs.exts.length := by
        have h := hBndL iv.toNat hivLt
        rw [getD_eq_getElem hivLtMax] at h; exact h
      fsteps_straight; refine wp_ld hldKey ?_; fsteps_straight
      -- Inner loop: shift elements < key right
      fwhile_vars (μ := fun jv => jv.toNat)
        (inv := fun jv mj => ∃ ys : List (BitVec 64),
          ys.length = maxLen ∧ jv.toNat ≤ iv.toNat ∧
          (∀ k, k < jv.toNat → ys.getD k 0#64 = xs.getD k 0#64) ∧
          (∀ k, jv.toNat < k → k ≤ iv.toNat → ys.getD k 0#64 = xs.getD (k - 1) 0#64) ∧
          (∀ k, iv.toNat < k → k < nv.toNat → ys.getD k 0#64 = xs.getD k 0#64) ∧
          (∀ k, jv.toNat < k → k ≤ iv.toNat → (ys.getD k 0#64).toNat < key.toNat) ∧
          (CaCtxFullAt L ctx st ar cs ⋆ array64 outPtr ys ⋆ cell64 outLenPtr wOld ⋆
           array64 inPtr inXs ⋆ R) mj)
      · rintro ⟨ys, hysLen, hjvLe, hPre, hShift, hPostEq, hLtKey, hmj⟩
        have hnvLeYs : nv.toNat ≤ ys.length := hysLen.symm ▸ hnLe
        have hjLtNv : jv.toNat < nv.toNat := Nat.lt_of_le_of_lt hjvLe hivLt
        -- Join block for `out[j] = key; i = i + 1; jump outer`
        refine wp_join_group
          (fun _ mj' => mj = mj' ∧
            (jv.toNat = 0 ∨ key.toNat ≤ (ys.getD (jv.toNat - 1) 0#64).toNat))
          (fun _ _ mj' hPair => by
              rcases hPair with ⟨hmjEq, hjStop⟩; subst hmjEq
              have hjLtLen : jv.toNat < ys.length := Nat.lt_of_lt_of_le hjLtNv hnvLeYs
              obtain ⟨hok, hmj'⟩ := array64_store_idxC ys outPtr _ mj (fperm% hmj)
                jv.toNat hjLtLen key
              rw [bv64_ofNat_toNat_eq] at hok hmj'
              fsteps_straight; refine wp_st hok ?_; fsteps_straight
              let zs := ys.set jv.toNat key
              have hzsLen : zs.length = maxLen := by simp [zs, hysLen]
              have hnvLeZs : nv.toNat ≤ zs.length := hzsLen.symm ▸ hnLe
              have hzsGet : ∀ k, k < nv.toNat →
                  zs.getD k 0#64 =
                    if k < jv.toNat then xs.getD k 0#64
                    else if k = jv.toNat then key
                    else if k ≤ iv.toNat then xs.getD (k - 1) 0#64
                    else xs.getD k 0#64 := fun k hk => by
                have hkZs : k < zs.length := Nat.lt_of_lt_of_le hk hnvLeZs
                have hkYs : k < ys.length := Nat.lt_of_lt_of_le hk hnvLeYs
                rw [getD_eq_getElem hkZs]
                by_cases h1 : k < jv.toNat
                · simp only [h1, ↓reduceIte]; dsimp only [zs]
                  rw [List.getElem_set_ne (Nat.ne_of_gt h1)]
                  exact (getD_eq_getElem hkYs).symm.trans (hPre k h1)
                · by_cases h2 : k = jv.toNat
                  · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]; dsimp only [zs]
                    rw [List.getElem_set_self]
                  · have hjk : jv.toNat < k :=
                      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
                    by_cases h3 : k ≤ iv.toNat
                    · simp only [h1, h2, h3, ↓reduceIte]; dsimp only [zs]
                      rw [List.getElem_set_ne (Nat.ne_of_lt hjk)]
                      exact (getD_eq_getElem hkYs).symm.trans (hShift k hjk h3)
                    · simp only [h1, h2, h3, ↓reduceIte]; dsimp only [zs]
                      rw [List.getElem_set_ne (Nat.ne_of_lt hjk)]
                      exact (getD_eq_getElem hkYs).symm.trans (hPostEq k (Nat.lt_of_not_ge h3) hk)
              have hiv1 : (iv + 1#64).toNat = iv.toNat + 1 :=
                cfo_bv64_add1 (Nat.lt_of_le_of_lt hivLt nv.isLt)
              refine hBackOuter (iv + 1#64) _
                (hiv1 ▸ Nat.sub_lt_sub_left hivLt (Nat.lt_succ_self _))
                ⟨zs, hzsLen, Or.inr (hiv1 ▸ hivLt), ?_, ?_, ?_, ?_, fperm% hmj'⟩
              · intro k hk; rw [hzsGet k hk]
                split; · exact hBndL k hk
                split; · exact hKeyLt
                split; · exact hBndL (k - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk)
                exact hBndL k hk
              · intro w hw
                obtain ⟨k, hk, hxk⟩ := hCovL w hw
                have hxw : xs.getD k 0#64 = w := by simp [List.getD, hxk]
                by_cases h1 : k < jv.toNat
                · refine ⟨k, hk, ?_⟩
                  have hkZ := Nat.lt_of_lt_of_le hk hnvLeZs
                  rw [List.getElem?_eq_getElem hkZ, ← getD_eq_getElem hkZ, hzsGet k hk]
                  simp only [h1, ↓reduceIte, hxw]
                · by_cases h2 : k < iv.toNat
                  · have hk1Nv : k + 1 < nv.toNat := Nat.lt_of_le_of_lt h2 hivLt
                    have hk1Z := Nat.lt_of_lt_of_le hk1Nv hnvLeZs
                    have hjk1 : jv.toNat < k + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt h1)
                    refine ⟨k + 1, hk1Nv, ?_⟩
                    rw [List.getElem?_eq_getElem hk1Z, ← getD_eq_getElem hk1Z, hzsGet (k + 1) hk1Nv]
                    simp only [Nat.not_lt.mpr (Nat.le_of_lt hjk1), Nat.ne_of_gt hjk1,
                      show k + 1 ≤ iv.toNat from h2, ↓reduceIte, Nat.add_sub_cancel, hxw]
                  · by_cases h3 : k = iv.toNat
                    · have hjZ := Nat.lt_of_lt_of_le hjLtNv hnvLeZs
                      refine ⟨jv.toNat, hjLtNv, ?_⟩
                      rw [List.getElem?_eq_getElem hjZ, ← getD_eq_getElem hjZ,
                        hzsGet jv.toNat hjLtNv]
                      simp only [Nat.lt_irrefl, ↓reduceIte]
                      have hkw : key = w := by rw [← hxw, h3, getD_eq_getElem hivLtMax]
                      rw [hkw]
                    · have hkZ := Nat.lt_of_lt_of_le hk hnvLeZs
                      have hik : iv.toNat < k :=
                        Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (Ne.symm h3)
                      have hjk : jv.toNat < k := Nat.lt_of_le_of_lt hjvLe hik
                      refine ⟨k, hk, ?_⟩
                      rw [List.getElem?_eq_getElem hkZ, ← getD_eq_getElem hkZ, hzsGet k hk]
                      simp only [Nat.not_lt.mpr (Nat.le_of_lt hjk), Nat.ne_of_gt hjk,
                        Nat.not_le.mpr hik, ↓reduceIte, hxw]
              · intro a b hab hb
                rw [hzsGet a (Nat.lt_trans hab hb), hzsGet b hb]
                have hkeyEq : key = xs.getD iv.toNat 0#64 := (getD_eq_getElem hivLtMax).symm
                by_cases ha1 : a < jv.toNat
                · simp only [ha1, ↓reduceIte]
                  by_cases hb1 : b < jv.toNat
                  · simp only [hb1, ↓reduceIte]; exact hNodupL a b hab hb
                  · by_cases hb2 : b = jv.toNat
                    · simp only [hb2, Nat.lt_irrefl, ↓reduceIte, hkeyEq]
                      exact hNodupL a iv.toNat (Nat.lt_of_lt_of_le ha1 hjvLe) hivLt
                    · have hjb : jv.toNat < b :=
                        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hb1) (Ne.symm hb2)
                      by_cases hb3 : b ≤ iv.toNat
                      · simp only [hb1, hb2, hb3, ↓reduceIte]
                        exact hNodupL a (b - 1)
                          (Nat.lt_of_lt_of_le ha1 (Nat.le_sub_one_of_lt hjb))
                          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb)
                      · simp only [hb1, hb2, hb3, ↓reduceIte]; exact hNodupL a b hab hb
                · by_cases ha2 : a = jv.toNat
                  · simp only [ha2, Nat.lt_irrefl, ↓reduceIte, hkeyEq]
                    have hjb : jv.toNat < b := ha2 ▸ hab
                    have hb1 : ¬ b < jv.toNat := Nat.not_lt.mpr (Nat.le_of_lt hjb)
                    have hb2 : b ≠ jv.toNat := Nat.ne_of_gt hjb
                    by_cases hb3 : b ≤ iv.toNat
                    · simp only [hb1, hb2, hb3, ↓reduceIte]
                      exact (hNodupL (b - 1) iv.toNat
                        (cfo_sub1_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hjb) hb3) hivLt).symm
                    · simp only [hb1, hb2, hb3, ↓reduceIte]
                      exact hNodupL iv.toNat b (Nat.lt_of_not_ge hb3) hb
                  · have hja : jv.toNat < a :=
                      Nat.lt_of_le_of_ne (Nat.le_of_not_lt ha1) (Ne.symm ha2)
                    have haPos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) hja
                    have hjb : jv.toNat < b := Nat.lt_trans hja hab
                    have hb1 : ¬ b < jv.toNat := Nat.not_lt.mpr (Nat.le_of_lt hjb)
                    have hb2 : b ≠ jv.toNat := Nat.ne_of_gt hjb
                    by_cases ha3 : a ≤ iv.toNat
                    · simp only [ha1, ha2, ha3, ↓reduceIte]
                      by_cases hb3 : b ≤ iv.toNat
                      · simp only [hb1, hb2, hb3, ↓reduceIte]
                        exact hNodupL (a - 1) (b - 1) (Nat.sub_lt_sub_right haPos hab)
                          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb)
                      · simp only [hb1, hb2, hb3, ↓reduceIte]
                        exact hNodupL (a - 1) b (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hab) hb
                    · simp only [ha1, ha2, ha3, ↓reduceIte]
                      have hb3 : ¬ b ≤ iv.toNat :=
                        Nat.not_le.mpr (Nat.lt_trans (Nat.lt_of_not_ge ha3) hab)
                      simp only [hb1, hb2, hb3, ↓reduceIte]
                      exact hNodupL a b hab hb
              · intro a b hab hb
                rw [hiv1] at hb
                have hb' : b ≤ iv.toNat := Nat.le_of_lt_succ (Nat.lt_min.mp hb).1
                have hbNv : b < nv.toNat := (Nat.lt_min.mp hb).2
                have hSortIv : ∀ x y, x < y → y < iv.toNat →
                    (xs.getD y 0#64).toNat < (xs.getD x 0#64).toNat := fun x y hxy hy =>
                  hSortL x y hxy (Nat.lt_min.mpr ⟨hy, Nat.lt_trans hy hivLt⟩)
                have hKeyNe : ∀ x, x < iv.toNat → xs.getD x 0#64 ≠ key := fun x hx => by
                  have h := hNodupL x iv.toNat hx hivLt
                  rw [getD_eq_getElem hivLtMax] at h; exact h
                rw [hzsGet a (Nat.lt_trans hab hbNv), hzsGet b hbNv]
                by_cases ha1 : a < jv.toNat
                · simp only [ha1, ↓reduceIte]
                  by_cases hb1 : b < jv.toNat
                  · simp only [hb1, ↓reduceIte]
                    exact hSortIv a b hab (Nat.lt_of_lt_of_le hb1 hjvLe)
                  · by_cases hb2 : b = jv.toNat
                    · simp only [hb2, Nat.lt_irrefl, ↓reduceIte]
                      rcases hjStop with hj0 | hle
                      · exact absurd (hj0 ▸ ha1) (Nat.not_lt_zero _)
                      · have hjPos : 0 < jv.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) ha1
                        have hjm1LtJ : jv.toNat - 1 < jv.toNat := Nat.sub_lt hjPos Nat.zero_lt_one
                        have hjm1 : ys.getD (jv.toNat - 1) 0#64 = xs.getD (jv.toNat - 1) 0#64 :=
                          hPre (jv.toNat - 1) hjm1LtJ
                        rw [hjm1] at hle
                        have hne : key.toNat ≠ (xs.getD (jv.toNat - 1) 0#64).toNat := fun h =>
                          hKeyNe (jv.toNat - 1) (Nat.lt_of_lt_of_le hjm1LtJ hjvLe)
                            (BitVec.eq_of_toNat_eq h.symm)
                        have hltKeyPrev : key.toNat < (xs.getD (jv.toNat - 1) 0#64).toNat :=
                          Nat.lt_of_le_of_ne hle hne
                        by_cases haEq : a = jv.toNat - 1
                        · subst haEq; exact hltKeyPrev
                        · have hlt2 := hSortIv a (jv.toNat - 1)
                            (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt ha1) haEq)
                            (Nat.lt_of_lt_of_le hjm1LtJ hjvLe)
                          exact Nat.lt_trans hltKeyPrev hlt2
                    · have hjb : jv.toNat < b :=
                        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hb1) (Ne.symm hb2)
                      simp only [hb1, hb2, hb', ↓reduceIte]
                      exact hSortIv a (b - 1)
                        (Nat.lt_of_lt_of_le ha1 (Nat.le_sub_one_of_lt hjb))
                        (cfo_sub1_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hjb) hb')
                · by_cases ha2 : a = jv.toNat
                  · simp only [ha2, Nat.lt_irrefl, ↓reduceIte]
                    have hjb : jv.toNat < b := ha2 ▸ hab
                    have hb1 : ¬ b < jv.toNat := Nat.not_lt.mpr (Nat.le_of_lt hjb)
                    have hb2 : b ≠ jv.toNat := Nat.ne_of_gt hjb
                    simp only [hb1, hb2, hb', ↓reduceIte]
                    have h := hLtKey b hjb hb'
                    rw [hShift b hjb hb'] at h; exact h
                  · have hja : jv.toNat < a :=
                      Nat.lt_of_le_of_ne (Nat.le_of_not_lt ha1) (Ne.symm ha2)
                    have hjb : jv.toNat < b := Nat.lt_trans hja hab
                    have ha3 : a ≤ iv.toNat := Nat.le_trans (Nat.le_of_lt hab) hb'
                    have hb1 : ¬ b < jv.toNat := Nat.not_lt.mpr (Nat.le_of_lt hjb)
                    have hb2 : b ≠ jv.toNat := Nat.ne_of_gt hjb
                    simp only [ha1, ha2, ha3, hb1, hb2, hb', ↓reduceIte]
                    exact hSortIv (a - 1) (b - 1)
                      (Nat.sub_lt_sub_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hja) hab)
                      (cfo_sub1_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hjb) hb'))
          (fun JDone hDone => ?_)
        fsteps_straight; fbranch hgt0 hle0
        · have hjPos : 0 < jv.toNat := hgt0
          have hjm1Nat : (jv - 1#64).toNat = jv.toNat - 1 := cfo_bv64_sub1 hjPos
          have hjLtLen : jv.toNat < ys.length := Nat.lt_of_lt_of_le hjLtNv hnvLeYs
          have hjm1Lt : jv.toNat - 1 < ys.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjLtLen
          have hldPrev : loadVal mj i64 (outPtr + (jv - 1#64) * 8#64) =
              some (ys[jv.toNat - 1]'hjm1Lt) := by
            have h := array64_load_idxC ys outPtr _ mj (fperm% hmj)
              (jv.toNat - 1) hjm1Lt
            have hbv : BitVec.ofNat 64 (jv.toNat - 1) = jv - 1#64 := by
              rw [← hjm1Nat, bv64_ofNat_toNat_eq]
            rw [← hbv]; exact h
          fsteps_straight; refine wp_ld hldPrev ?_; fsteps_straight; fbranch hjLt hjGe
          · obtain ⟨hok, hmj'⟩ := array64_store_idxC ys outPtr _ mj (fperm% hmj)
              jv.toNat hjLtLen (ys[jv.toNat - 1]'hjm1Lt)
            rw [bv64_ofNat_toNat_eq] at hok hmj'
            fsteps_straight; refine wp_ld hldPrev ?_; fsteps_straight
            refine wp_st hok ?_; fsteps_straight
            have hjm1LtJ : jv.toNat - 1 < jv.toNat := Nat.sub_lt hjPos Nat.zero_lt_one
            refine hBack (jv - 1#64) _ (hjm1Nat ▸ hjm1LtJ)
              ⟨ys.set jv.toNat (ys[jv.toNat - 1]'hjm1Lt), by simp [hysLen],
               hjm1Nat ▸ Nat.le_trans (Nat.sub_le _ _) hjvLe, ?_, ?_, ?_, ?_, fperm% hmj'⟩
            · intro k hk
              rw [hjm1Nat] at hk
              have hkj : k < jv.toNat := Nat.lt_trans hk hjm1LtJ
              have hkYs : k < ys.length := Nat.lt_trans hkj hjLtLen
              rw [getD_eq_getElem (by rw [List.length_set]; exact hkYs),
                List.getElem_set_ne (Nat.ne_of_gt hkj)]
              exact (getD_eq_getElem hkYs).symm.trans (hPre k hkj)
            · intro k hk1 hk2
              rw [hjm1Nat] at hk1
              have hkYs : k < ys.length := Nat.lt_of_le_of_lt hk2 (Nat.lt_of_lt_of_le hivLt hnvLeYs)
              rw [getD_eq_getElem (by rw [List.length_set]; exact hkYs)]
              by_cases hkj : k = jv.toNat
              · subst hkj; rw [List.getElem_set_self]
                exact (getD_eq_getElem hjm1Lt).symm.trans (hPre (jv.toNat - 1) hjm1LtJ)
              · have hjk : jv.toNat < k := by
                  have hle : jv.toNat - 1 + 1 ≤ k := hk1
                  rw [Nat.sub_add_cancel hjPos] at hle
                  exact Nat.lt_of_le_of_ne hle (Ne.symm hkj)
                rw [List.getElem_set_ne (Nat.ne_of_lt hjk)]
                exact (getD_eq_getElem hkYs).symm.trans (hShift k hjk hk2)
            · intro k hk1 hk2
              have hkYs : k < ys.length := Nat.lt_of_lt_of_le hk2 hnvLeYs
              have hjk : jv.toNat < k := Nat.lt_of_le_of_lt hjvLe hk1
              rw [getD_eq_getElem (by rw [List.length_set]; exact hkYs),
                List.getElem_set_ne (Nat.ne_of_lt hjk)]
              exact (getD_eq_getElem hkYs).symm.trans (hPostEq k hk1 hk2)
            · intro k hk1 hk2
              rw [hjm1Nat] at hk1
              have hkYs : k < ys.length := Nat.lt_of_le_of_lt hk2 (Nat.lt_of_lt_of_le hivLt hnvLeYs)
              rw [getD_eq_getElem (by rw [List.length_set]; exact hkYs)]
              by_cases hkj : k = jv.toNat
              · subst hkj; rw [List.getElem_set_self]; exact hjLt
              · have hjk : jv.toNat < k := by
                  have hle : jv.toNat - 1 + 1 ≤ k := hk1
                  rw [Nat.sub_add_cancel hjPos] at hle
                  exact Nat.lt_of_le_of_ne hle (Ne.symm hkj)
                rw [List.getElem_set_ne (Nat.ne_of_lt hjk)]
                have h := hLtKey k hjk hk2
                rw [getD_eq_getElem hkYs] at h; exact h
          · fsteps_straight
            exact hDone () mj ⟨rfl, Or.inr (by rw [getD_eq_getElem hjm1Lt]; exact hjGe)⟩
        · have hj0 : jv.toNat = 0 := Nat.le_zero.mp hle0
          fsteps_straight; exact hDone () mj ⟨rfl, Or.inl hj0⟩
      · -- Inner loop entry (jv = iv)
        fsteps_straight; exact hJ iv ml ⟨xs, hxsLen, Nat.le_refl _, fun _ _ => rfl,
          fun _ h1 h2 => absurd h2 (Nat.not_le.mpr h1), fun _ _ _ => rfl,
          fun _ h1 h2 => absurd h2 (Nat.not_le.mpr h1), hml⟩
    · -- iv >= nv: sorting complete! *out_len = n; return 1
      obtain ⟨hok, hm'⟩ := store_cell64 nv (fperm% hml : (cell64 outLenPtr wOld ⋆ _) ml)
      fsteps_straight; refine wp_st hok ?_; fsteps_straight
      refine hPost xs _ hxsLen hBndL hCovL ?_ (fperm% hm')
      intro a b hab hb
      have hmin : min iv.toNat nv.toNat = nv.toNat := Nat.min_eq_right hivGe
      exact hSortL a b hab (by rw [hmin]; exact hb)
  · -- Outer loop entry (iv = 1)
    fsteps_straight; exact hJ 1#64 m ⟨outBuf, hLen, by
      by_cases h0 : nv.toNat = 0
      · exact Or.inl h0
      · exact Or.inr (Nat.pos_of_ne_zero h0),
      hBnd, hCov, hNodup, fun a b hab hb => by
        have hlt1 : b < 1 := (Nat.lt_min.mp hb).1
        exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) hab)
          (Nat.not_lt.mpr (Nat.le_of_lt_succ hlt1)), hm⟩

private theorem cfo_set_append_props {xs : List (BitVec 64)} {n lim : Nat} {v : BitVec 64}
    (hnLt : n < xs.length) (hvLt : v.toNat < lim)
    (hBnd : ∀ k, k < n → (xs.getD k 0#64).toNat < lim)
    (hNodup : ∀ a b, a < b → b < n → xs.getD a 0#64 ≠ xs.getD b 0#64)
    (hNotIn : ∀ k, k < n → xs.getD k 0#64 ≠ v) :
    (∀ k, k < n + 1 → ((xs.set n v).getD k 0#64).toNat < lim) ∧
    (∀ a b, a < b → b < n + 1 → (xs.set n v).getD a 0#64 ≠ (xs.set n v).getD b 0#64) := by
  refine ⟨fun k hk => ?_, fun a b hab hb => ?_⟩
  · have hkLen : k < xs.length := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hk) hnLt
    rw [getD_eq_getElem (by rw [List.length_set]; exact hkLen)]
    by_cases hkn : k = n
    · subst hkn; rw [List.getElem_set_self]; exact hvLt
    · have hkN : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
      rw [List.getElem_set_ne (Ne.symm hkn)]
      have hb := hBnd k hkN; rwa [getD_eq_getElem hkLen] at hb
  · have hbLen : b < xs.length := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hb) hnLt
    have haLen : a < xs.length := Nat.lt_trans hab hbLen
    rw [getD_eq_getElem (by rw [List.length_set]; exact haLen),
      getD_eq_getElem (by rw [List.length_set]; exact hbLen)]
    by_cases hbn : b = n
    · subst hbn
      rw [List.getElem_set_ne (Nat.ne_of_gt hab), List.getElem_set_self]
      have hne := hNotIn a hab; rwa [getD_eq_getElem haLen] at hne
    · have hbN : b < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hb) hbn
      rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_trans hab hbN)),
        List.getElem_set_ne (Nat.ne_of_gt hbN)]
      have hnd := hNodup a b hab hbN
      rwa [getD_eq_getElem haLen, getD_eq_getElem hbLen] at hnd

theorem ca_collect_exts_desc_wp (Γ : Env) :
    ∀ xs m Q X, caCollectExtsDescFullSpec xs m Q X →
      Func.wp Γ ca_collect_exts_desc.body xs m Q X := by
  rintro ⟨ctx, outPtr, outLenPtr, inPtr, inLen, maxLen, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, inXs, outBuf, wOld, R, _hst, _har, hInLen, hOutLen, hInBnd, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hMaxLt : maxLen.toNat < 2 ^ 64 := maxLen.isLt
  have hInLt : inLen.toNat < 2 ^ 64 := inLen.isLt
  dsimp only [Func.wp, ca_collect_exts_desc, ca_collect_exts_desc_body]
  -- Phase 1: deduplicated copy of inXs[0..inLen) into outBuf[0..n)
  fwhile_vars (μ := fun _ i => inLen.toNat - i.toNat)
    (inv := fun nv iv ml => ∃ xs : List (BitVec 64),
      xs.length = maxLen.toNat ∧ nv.toNat ≤ maxLen.toNat ∧ iv.toNat ≤ inLen.toNat ∧
      (∀ k, k < nv.toNat → (xs.getD k 0#64).toNat < cs.exts.length) ∧
      (∀ t, t < iv.toNat → (ht2 : t < inXs.length) →
        ∃ k, k < nv.toNat ∧ xs[k]? = some (inXs[t]'ht2)) ∧
      (∀ a b, a < b → b < nv.toNat → xs.getD a 0#64 ≠ xs.getD b 0#64) ∧
      (CaCtxFullAt L ctx st ar cs ⋆ array64 outPtr xs ⋆ cell64 outLenPtr wOld ⋆
       array64 inPtr inXs ⋆ R) ml)
  · rintro ⟨xs, hxsLen, hnLe, hiLe, hBnd1, hCov1, hNodup1, hml⟩
    fsteps_straight; fbranch hilt hige
    · -- i < inLen
      have hiLtIn : iv.toNat < inXs.length := hInLen.symm ▸ hilt
      have hldE : loadVal ml i64 (inPtr + iv * 8#64) = some (inXs[iv.toNat]'hiLtIn) := by
        simpa [bv64_ofNat_toNat_eq] using
          array64_load_idxC inXs inPtr _ ml (fperm% hml) iv.toNat hiLtIn
      let eidx := inXs[iv.toNat]'hiLtIn
      have heidxBnd : eidx.toNat < cs.exts.length := hInBnd eidx (List.getElem_mem hiLtIn)
      have hi1 : (iv + 1#64).toNat = iv.toNat + 1 :=
        cfo_bv64_add1 (Nat.lt_of_le_of_lt hilt hInLt)
      have hBack1 := hBack
      fsteps_straight; refine wp_ld hldE ?_; fsteps_straight
      -- Join block after inner dedup loop (takes dup, j)
      refine wp_join_group
        (fun p mj => ml = mj ∧
          (p.fst ≠ 0#64 → ∃ k, k < nv.toNat ∧ xs[k]? = some eidx) ∧
          (p.fst = 0#64 → ∀ k, k < nv.toNat → xs.getD k 0#64 ≠ eidx))
        (fun _ pv mj hPair => by
          rcases hPair with ⟨hmjEq, hDupT, hDupF⟩; subst hmjEq
          fsteps_straight; refine wp_join_group
            (fun pn mN => ∃ xs' : List (BitVec 64),
              xs'.length = maxLen.toNat ∧ pn.fst.toNat ≤ maxLen.toNat ∧
              (∀ k, k < pn.fst.toNat → (xs'.getD k 0#64).toNat < cs.exts.length) ∧
              (∀ t, t < iv.toNat + 1 → (ht2 : t < inXs.length) →
                ∃ k, k < pn.fst.toNat ∧ xs'[k]? = some (inXs[t]'ht2)) ∧
              (∀ a b, a < b → b < pn.fst.toNat → xs'.getD a 0#64 ≠ xs'.getD b 0#64) ∧
              (CaCtxFullAt L ctx st ar cs ⋆ array64 outPtr xs' ⋆ cell64 outLenPtr wOld ⋆
               array64 inPtr inXs ⋆ R) mN)
            (fun _ pn mN ⟨xs', h1, h2, h3, h4, h5, hmN⟩ => by
              fsteps_straight
              exact hBack1 pn.fst (iv + 1#64) mN
                (hi1 ▸ Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
                ⟨xs', h1, h2, hi1 ▸ hilt, h3, fun t ht ht2 => h4 t (hi1 ▸ ht) ht2, h5, hmN⟩)
            (fun JNext hNext => ?_)
          fsteps_straight; fbranch hDupZ hDupNz
          · -- dup == 0
            have hNotIn := hDupF hDupZ
            fbranch hnGe hnLt
            · fsteps_straight; exact (hQ 0#64 xs 0 ml (Or.inl rfl) hxsLen).2 rfl hml
            · have hnLtLen : nv.toNat < xs.length := hxsLen.symm ▸ hnLt
              obtain ⟨hok, hml'⟩ := array64_store_idxC xs outPtr _ ml (fperm% hml)
                nv.toNat hnLtLen eidx
              rw [bv64_ofNat_toNat_eq] at hok hml'
              have hn1 : (nv + 1#64).toNat = nv.toNat + 1 :=
                cfo_bv64_add1 (Nat.lt_of_le_of_lt hnLt hMaxLt)
              obtain ⟨hBnd', hNodup'⟩ :=
                cfo_set_append_props hnLtLen heidxBnd hBnd1 hNodup1 hNotIn
              fsteps_straight; refine wp_st hok ?_; fsteps_straight
              refine hNext (nv + 1#64, ()) _ ⟨xs.set nv.toNat eidx, by simp [hxsLen],
                hn1 ▸ hnLt, fun k hk => hBnd' k (hn1 ▸ hk), ?_,
                fun a b hab hb => hNodup' a b hab (hn1 ▸ hb), fperm% hml'⟩
              intro t ht ht2; dsimp only; rw [hn1]
              by_cases hti : t = iv.toNat
              · subst hti; refine ⟨nv.toNat, Nat.lt_succ_self _, ?_⟩
                rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hnLtLen),
                  List.getElem_set_self]
              · obtain ⟨k, hk, hxk⟩ := hCov1 t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht) hti) ht2
                have hkLen : k < xs.length := Nat.lt_trans hk hnLtLen
                refine ⟨k, Nat.lt_succ_of_lt hk, ?_⟩
                rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hkLen),
                  List.getElem_set_ne (Nat.ne_of_gt hk)]
                rw [List.getElem?_eq_getElem hkLen] at hxk; exact hxk
          · -- dup != 0
            obtain ⟨ke, hke, hxke⟩ := hDupT hDupNz
            fsteps_straight
            refine hNext (nv, ()) ml ⟨xs, hxsLen, hnLe, hBnd1, fun t ht ht2 => ?_, hNodup1, hml⟩
            by_cases hti : t = iv.toNat
            · subst hti; exact ⟨ke, hke, hxke⟩
            · exact hCov1 t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht) hti) ht2)
        (fun JDedup hDedup => ?_)
      -- Inner dedup loop: while (j < n)
      fwhile_vars (μ := fun j => nv.toNat - j.toNat)
        (inv := fun j mj => ml = mj ∧ j.toNat ≤ nv.toNat ∧
          ∀ k, k < j.toNat → xs.getD k 0#64 ≠ eidx)
      · rintro ⟨rfl, hjLe, hPrevNe⟩
        fsteps_straight; fbranch hjLt hjGe
        · have hjLtLen : j.toNat < xs.length := hxsLen.symm ▸ Nat.lt_of_lt_of_le hjLt hnLe
          have hldJ : loadVal ml i64 (outPtr + j * 8#64) = some (xs[j.toNat]'hjLtLen) := by
            simpa [bv64_ofNat_toNat_eq] using
              array64_load_idxC xs outPtr _ ml (fperm% hml) j.toNat hjLtLen
          fsteps_straight; refine wp_ld hldJ ?_; fsteps_straight; fbranch hEq hNe
          · fsteps_straight
            exact hDedup (1#64, j, ()) ml ⟨rfl, fun _ => ⟨j.toNat, hjLt, by
                rw [List.getElem?_eq_getElem hjLtLen, hEq]⟩,
                fun h => by dsimp only at h; exact absurd h (by decide)⟩
          · have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
              cfo_bv64_add1 (Nat.lt_of_le_of_lt hjLt nv.isLt)
            fsteps_straight
            refine hBack (j + 1#64) ml (hj1 ▸ Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
              ⟨rfl, hj1 ▸ hjLt, fun k hk => ?_⟩
            rw [hj1] at hk
            by_cases hkj : k = j.toNat
            · subst hkj; rw [getD_eq_getElem hjLtLen]; exact hNe
            · exact hPrevNe k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
        · fsteps_straight; exact hDedup (0#64, j, ()) ml ⟨rfl, fun h => absurd rfl h,
            fun _ k hk => hPrevNe k (Nat.lt_of_lt_of_le hk hjGe)⟩
      · fsteps_straight
        exact hJ 0#64 ml ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · -- Phase 1 complete! Now Phase 2: transitive closure over CA_EXT_SQRT arguments
      have hCovAll : ∀ w ∈ inXs, ∃ k, k < nv.toNat ∧ xs[k]? = some w := by
        intro w hw
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw
        exact hCov1 t (Nat.lt_of_lt_of_le (hInLen ▸ ht) hige) ht
      fwhile_vars (μ := fun _ cur => maxLen.toNat - cur.toNat)
        (inv := fun nv2 cur m2 => ∃ ys : List (BitVec 64),
          ys.length = maxLen.toNat ∧ nv2.toNat ≤ maxLen.toNat ∧ cur.toNat ≤ nv2.toNat ∧
          (∀ k, k < nv2.toNat → (ys.getD k 0#64).toNat < cs.exts.length) ∧
          (∀ w ∈ inXs, ∃ k, k < nv2.toNat ∧ ys[k]? = some w) ∧
          (∀ a b, a < b → b < nv2.toNat → ys.getD a 0#64 ≠ ys.getD b 0#64) ∧
          (CaCtxFullAt L ctx st ar cs ⋆ array64 outPtr ys ⋆ cell64 outLenPtr wOld ⋆
           array64 inPtr inXs ⋆ R) m2)
      · rintro ⟨ys, hysLen, hn2Le, hcurLe, hBnd2, hCov2, hNodup2, hm2⟩
        fsteps_straight; fbranch hcurLt hcurGe
        · -- cur < nv2
          have hBack2 := hBack
          have hcurLtMax : cur.toNat < maxLen.toNat := Nat.lt_of_lt_of_le hcurLt hn2Le
          have hcurLtLen : cur.toNat < ys.length := hysLen.symm ▸ hcurLtMax
          have hldCur : loadVal m2 i64 (outPtr + cur * 8#64) = some (ys[cur.toNat]'hcurLtLen) := by
            simpa [bv64_ofNat_toNat_eq] using
              array64_load_idxC ys outPtr _ m2 (fperm% hm2) cur.toNat hcurLtLen
          let eCur := ys[cur.toNat]'hcurLtLen
          have heCurLt : eCur.toNat < cs.exts.length := by
            have h := hBnd2 cur.toNat hcurLt
            rw [getD_eq_getElem hcurLtLen] at h; exact h
          have hldExts := caCtxFullAt_load_exts (m := m2) (fperm% hm2)
          obtain ⟨hldKind, hldArgIdx⟩ := caCtxFullAt_load_ext_kind_arg heCurLt
            (fperm% hm2 : (CaCtxFullAt L ctx st ar cs ⋆ _) m2)
          have hExtAddr : L.extsPtr + eCur * 224#64 = L.extsPtr +
            BitVec.ofNat 64 (224 * eCur.toNat) := by
            rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, bv64_ofNat_toNat_eq, BitVec.mul_comm]
          have hcur1 : (cur + 1#64).toNat = cur.toNat + 1 :=
            cfo_bv64_add1 (Nat.lt_of_le_of_lt hcurLtMax hMaxLt)
          fsteps_straight; refine wp_ld hldExts ?_; fsteps_straight
          refine wp_ld (v := eCur) hldCur ?_; fsteps_straight
          -- Join after `if (e->kind == CA_EXT_SQRT && e->arg_idx != CA_NO_ARG)`
          refine wp_join_group
            (fun pn mN => ∃ ys' : List (BitVec 64),
              ys'.length = maxLen.toNat ∧ pn.fst.toNat ≤ maxLen.toNat ∧
              nv2.toNat ≤ pn.fst.toNat ∧
              (∀ k, k < pn.fst.toNat → (ys'.getD k 0#64).toNat < cs.exts.length) ∧
              (∀ w ∈ inXs, ∃ k, k < pn.fst.toNat ∧ ys'[k]? = some w) ∧
              (∀ a b, a < b → b < pn.fst.toNat → ys'.getD a 0#64 ≠ ys'.getD b 0#64) ∧
              (CaCtxFullAt L ctx st ar cs ⋆ array64 outPtr ys' ⋆ cell64 outLenPtr wOld ⋆
               array64 inPtr inXs ⋆ R) mN)
            (fun _ pn mN ⟨ys', h1, h2, h3, h4, h5, h6, hmN⟩ => by
              fsteps_straight
              exact hBack2 pn.fst (cur + 1#64) mN
                (hcur1 ▸ Nat.sub_lt_sub_left hcurLtMax (Nat.lt_succ_self _))
                ⟨ys', h1, h2, hcur1 ▸ Nat.le_trans hcurLt h3, h4, h5, h6, hmN⟩)
            (fun JCur hCur => ?_)
          -- Direct short-circuit `if (e->kind == 5 && e->arg_idx != 0xFFFFFFFFFFFFFFFF)`
          fsteps_straight; refine wp_ld (by simpa [hExtAddr] using hldKind) ?_; fsteps_straight
          fbranch hIsSqrt hNotSqrt
          · have hKindSqrt : ∃ arg, (cs.exts[eCur.toNat]'heCurLt).kind = .sqrtOf arg := by
              cases hk : (cs.exts[eCur.toNat]'heCurLt).kind <;>
                simp [hk, caExtTag] at hIsSqrt
              exact ⟨_, rfl⟩
            obtain ⟨arg, hKindS⟩ := hKindSqrt
            have hWfAt := (hctxWf.2.2.2.2.2.1 eCur.toNat heCurLt).2.2
            rw [hKindS] at hWfAt
            obtain ⟨aidx, argElem, hArgS, haEq, hArgWf, _, hArgDen, hDepLt⟩ := hWfAt
            have haLt : aidx < cs.args.length := cfo_list_lt_of_some haEq
            have hAIdxLt24 : aidx < 2 ^ 24 :=
              Nat.lt_trans (Nat.lt_of_lt_of_le haLt hctxWf.2.2.2.1) hctxWf.1.2.2.2.2.2.2.2
            have hArgNe : BitVec.ofNat 64 aidx ≠ 0xFFFFFFFFFFFFFFFF#64 := by
              intro h; have h1 := congrArg BitVec.toNat h
              rw [cfo_bv64_ofNat_lt (Nat.lt_trans hAIdxLt24 (by decide))] at h1
              exact Nat.ne_of_lt (Nat.lt_trans hAIdxLt24 (by decide)) h1
            rw [hArgS] at hldArgIdx
            fsteps_straight; refine wp_ld (by simpa [hExtAddr] using hldArgIdx) ?_; fsteps_straight
            fbranch _hArgNe hArgBad
            · have hNotSp : ∀ tag, argElem ≠ .special tag := fun tag h => by
                rw [h] at hArgDen; simp [caDen] at hArgDen
              have hArgAt : cs.args[aidx]'haLt = argElem :=
                Option.some.inj ((List.getElem?_eq_getElem haLt).symm.trans haEq)
              obtain ⟨fiBV, hldArgFi, hfiEq⟩ := caCtxFullAt_load_arg_fieldIdx haLt
                (fperm% hm2 : (CaCtxFullAt L ctx st ar cs ⋆ _) m2)
              have hfiVal : fiBV = BitVec.ofNat 64 (caElemFieldIdx argElem) := by
                rw [hArgAt] at hfiEq; exact hfiEq hNotSp
              have hAfEx : ∃ af : CaFieldEntry, cs.fields[caElemFieldIdx argElem]? = some af := by
                cases argElem with
                | rat _ => exact ⟨.qq, hctxWf.2.2.2.2.1⟩
                | nf fi _ => obtain ⟨_, ⟨e0, m0, hfi⟩, _⟩ := hArgWf; exact ⟨.nf e0 m0, hfi⟩
                | mpolyQ fi _ _ =>
                  obtain ⟨es, id, iv, sc, vp, hfi, _⟩ := hArgWf
                  exact ⟨.mpoly es id iv sc vp, hfi⟩
                | special tag => exact absurd rfl (hNotSp tag)
              obtain ⟨af, haf⟩ := hAfEx
              have hafBnd : ∀ d ∈ af.extIdxs, d < cs.exts.length := fun d hd =>
                Nat.lt_trans (hDepLt af haf d hd) heCurLt
              have hldArgs := caCtxFullAt_load_args (m := m2) (fperm% hm2)
              have hldFields := caCtxFullAt_load_fields (m := m2) (fperm% hm2)
              obtain ⟨afExtPtr, hldAfExtPtr, hafLenLe, hldAfExtIdx⟩ :=
                caCtxFullAt_load_field_extIdx_ops (m := m2) haf (fperm% hm2)
              have hAfAddr : L.fieldsPtr + BitVec.ofNat 64 (caElemFieldIdx argElem) * 96#64 =
                  L.fieldsPtr + BitVec.ofNat 64 (96 * caElemFieldIdx argElem) := by
                rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.mul_comm]
              have hArgAddr : L.argsPtr + BitVec.ofNat 64 aidx * 144#64 =
                  L.argsPtr + BitVec.ofNat 64 (144 * aidx) := by
                rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.mul_comm]
              have hafLenLt64 : af.extIdxs.length < 2 ^ 64 :=
                Nat.lt_of_le_of_lt hafLenLe (by decide)
              have hafLenNat : (BitVec.ofNat 64 af.extIdxs.length).toNat = af.extIdxs.length :=
                cfo_bv64_ofNat_lt hafLenLt64
              fsteps_straight; refine wp_ld hldArgs ?_; fsteps_straight
              refine wp_ld (by simpa [hExtAddr] using hldArgIdx) ?_; fsteps_straight
              refine wp_ld hldFields ?_; fsteps_straight
              refine wp_ld (v := BitVec.ofNat 64 (caElemFieldIdx argElem))
                (by rw [← hfiVal]; simpa [hArgAddr] using hldArgFi) ?_; fsteps_straight
              fwhile_vars (μ := fun _ kv => af.extIdxs.length - kv.toNat)
                (inv := fun nvk kv mK => ∃ zs : List (BitVec 64),
                  zs.length = maxLen.toNat ∧ nvk.toNat ≤ maxLen.toNat ∧
                  nv2.toNat ≤ nvk.toNat ∧ kv.toNat ≤ af.extIdxs.length ∧
                  (∀ i, i < nvk.toNat → (zs.getD i 0#64).toNat < cs.exts.length) ∧
                  (∀ w ∈ inXs, ∃ i, i < nvk.toNat ∧ zs[i]? = some w) ∧
                  (∀ a b, a < b → b < nvk.toNat → zs.getD a 0#64 ≠ zs.getD b 0#64) ∧
                  (CaCtxFullAt L ctx st ar cs ⋆ array64 outPtr zs ⋆ cell64 outLenPtr wOld ⋆
                   array64 inPtr inXs ⋆ R) mK)
              · rintro ⟨zs, hzsLen, hnkLe, hnv2Le, hkvLe, hBndK, hCovK, hNodupK, hmk⟩
                have hldAfLenK :=
                  caCtxFullAt_load_field_len_ops (m := mK) haf (fperm% hmk)
                fsteps_straight; refine wp_ld (by simpa [hAfAddr] using hldAfLenK) ?_
                fsteps_straight; fbranch hkvLt hkvGe
                · rw [hafLenNat] at hkvLt
                  have hBackK := hBack
                  obtain ⟨afExtPtrK, hldAfExtPtrK, _, hldAfExtIdxK⟩ :=
                    caCtxFullAt_load_field_extIdx_ops (m := mK) haf (fperm% hmk)
                  have hldDep : loadVal mK i64 (afExtPtrK + kv * 8#64) =
                      some (BitVec.ofNat 64 (af.extIdxs[kv.toNat]'hkvLt)) := by
                    simpa [bv64_ofNat_toNat_eq] using hldAfExtIdxK kv.toNat hkvLt
                  let dep : BitVec 64 := BitVec.ofNat 64 (af.extIdxs[kv.toNat]'hkvLt)
                  have hdepLt : dep.toNat < cs.exts.length := by
                    have hdLt := hafBnd _ (List.getElem_mem hkvLt)
                    have hExtCapLt : cs.exts.length < 2 ^ 64 :=
                      Nat.lt_trans (Nat.lt_of_le_of_lt hctxWf.2.1 hctxWf.1.2.2.2.2.1) (by decide)
                    rw [cfo_bv64_ofNat_lt (Nat.lt_trans hdLt hExtCapLt)]; exact hdLt
                  have hkv1 : (kv + 1#64).toNat = kv.toNat + 1 :=
                    cfo_bv64_add1 (Nat.lt_of_le_of_lt hkvLt hafLenLt64)
                  fsteps_straight; refine wp_ld (by simpa [hAfAddr] using hldAfExtPtrK) ?_
                  fsteps_straight; refine wp_ld hldDep ?_; fsteps_straight; refine wp_join_group
                    (fun p mj => mK = mj ∧
                      (p.fst = 0#64 → ∀ i, i < nvk.toNat → zs.getD i 0#64 ≠ dep))
                    (fun _ pv mj hPair => by
                      rcases hPair with ⟨hmjEq, hDupF⟩; subst hmjEq
                      fsteps_straight; refine wp_join_group
                        (fun pn mN => ∃ zs' : List (BitVec 64),
                          zs'.length = maxLen.toNat ∧ pn.fst.toNat ≤ maxLen.toNat ∧
                          nv2.toNat ≤ pn.fst.toNat ∧
                          (∀ i, i < pn.fst.toNat → (zs'.getD i 0#64).toNat < cs.exts.length) ∧
                          (∀ w ∈ inXs, ∃ i, i < pn.fst.toNat ∧ zs'[i]? = some w) ∧
                          (∀ a b, a < b → b < pn.fst.toNat → zs'.getD a 0#64 ≠ zs'.getD b 0#64) ∧
                          (CaCtxFullAt L ctx st ar cs ⋆ array64 outPtr zs' ⋆ cell64 outLenPtr wOld ⋆
                           array64 inPtr inXs ⋆ R) mN)
                        (fun _ pn mN ⟨zs', h1, h2, h3, h4, h5, h6, hmN⟩ => by
                          fsteps_straight
                          exact hBackK pn.fst (kv + 1#64) mN
                            (hkv1 ▸ Nat.sub_lt_sub_left hkvLt (Nat.lt_succ_self _))
                            ⟨zs', h1, h2, h3, hkv1 ▸ hkvLt, h4, h5, h6, hmN⟩)
                        (fun JNextK hNextK => ?_)
                      fsteps_straight; fbranch hDupZ hDupNz
                      · have hNotIn := hDupF hDupZ
                        fbranch hnGe hnLt
                        · fsteps_straight; exact (hQ 0#64 zs 0 mK (Or.inl rfl) hzsLen).2 rfl hmk
                        · have hnLtLen : nvk.toNat < zs.length := hzsLen.symm ▸ hnLt
                          obtain ⟨hok, hmk'⟩ := array64_store_idxC zs outPtr _ mK
                            (fperm% hmk) nvk.toNat hnLtLen dep
                          rw [bv64_ofNat_toNat_eq] at hok hmk'
                          have hnk1 : (nvk + 1#64).toNat = nvk.toNat + 1 :=
                            cfo_bv64_add1 (Nat.lt_of_le_of_lt hnLt hMaxLt)
                          obtain ⟨hBnd', hNodup'⟩ :=
                            cfo_set_append_props hnLtLen hdepLt hBndK hNodupK hNotIn
                          fsteps_straight; refine wp_st hok ?_; fsteps_straight
                          refine hNextK (nvk + 1#64, ()) _ ⟨zs.set nvk.toNat dep,
                            by simp [hzsLen], hnk1 ▸ hnLt,
                            hnk1 ▸ Nat.le_trans hnv2Le (Nat.le_succ _),
                            fun i hi => hBnd' i (hnk1 ▸ hi), ?_,
                            fun a b hab hb => hNodup' a b hab (hnk1 ▸ hb), fperm% hmk'⟩
                          intro w hw; dsimp only; rw [hnk1]
                          obtain ⟨i, hi, hzi⟩ := hCovK w hw
                          have hiLen : i < zs.length := Nat.lt_trans hi hnLtLen
                          refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
                          rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hiLen),
                            List.getElem_set_ne (Nat.ne_of_gt hi)]
                          rw [List.getElem?_eq_getElem hiLen] at hzi; exact hzi
                      · fsteps_straight; exact hNextK (nvk, ()) mK
                          ⟨zs, hzsLen, hnkLe, hnv2Le, hBndK, hCovK, hNodupK, hmk⟩)
                    (fun JDedupK hDedupK => ?_)
                  fwhile_vars (μ := fun j => nvk.toNat - j.toNat)
                    (inv := fun j mj => mK = mj ∧ j.toNat ≤ nvk.toNat ∧
                      ∀ i, i < j.toNat → zs.getD i 0#64 ≠ dep)
                  · rintro ⟨rfl, hjLe, hPrevNe⟩
                    fsteps_straight; fbranch hjLt hjGe
                    · have hjLtLen : j.toNat < zs.length :=
                        hzsLen.symm ▸ Nat.lt_of_lt_of_le hjLt hnkLe
                      have hldJ : loadVal mK i64 (outPtr + j * 8#64) = some (zs[j.toNat]'hjLtLen) :=
                        by
                        simpa [bv64_ofNat_toNat_eq] using
                          array64_load_idxC zs outPtr _ mK (fperm% hmk) j.toNat hjLtLen
                      fsteps_straight; refine wp_ld hldJ ?_; fsteps_straight; fbranch hEq hNe
                      · fsteps_straight; exact hDedupK (1#64, j, ()) mK
                          ⟨rfl, fun h => by dsimp only at h; exact absurd h (by decide)⟩
                      · have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
                          cfo_bv64_add1 (Nat.lt_of_le_of_lt hjLt nvk.isLt)
                        fsteps_straight
                        refine hBack (j + 1#64) mK
                          (hj1 ▸ Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
                          ⟨rfl, hj1 ▸ hjLt, fun i hi => ?_⟩
                        rw [hj1] at hi
                        by_cases hij : i = j.toNat
                        · subst hij; rw [getD_eq_getElem hjLtLen]; exact hNe
                        · exact hPrevNe i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hij)
                    · fsteps_straight
                      exact hDedupK (0#64, j, ()) mK
                        ⟨rfl, fun _ i hi => hPrevNe i (Nat.lt_of_lt_of_le hi hjGe)⟩
                  · fsteps_straight
                    exact hJ 0#64 mK ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
                · fsteps_straight
                  exact hCur (nvk, ()) mK ⟨zs, hzsLen, hnkLe, hnv2Le, hBndK, hCovK, hNodupK, hmk⟩
              · fsteps_straight
                exact hJ nv2 0#64 m2 ⟨ys, hysLen, hn2Le, Nat.le_refl _, Nat.zero_le _,
                  hBnd2, hCov2, hNodup2, hm2⟩
            · exact absurd hArgBad hArgNe
          · fsteps_straight
            exact hCur (nv2, ()) m2 ⟨ys, hysLen, hn2Le, Nat.le_refl _, hBnd2, hCov2, hNodup2, hm2⟩
        · -- Phase 2 complete! Run Phase 3 (insertion sort)
          exact ca_collect_exts_sort_wp hysLen hn2Le hMaxLt hBnd2 hCov2 hNodup2 hm2
            (fun outXs' m' h1 h2 h3 h4 hm' =>
              (hQ 1#64 outXs' nv2.toNat m' (Or.inr rfl) h1).1 rfl hn2Le h2 h3 h4
                (by simpa [bv64_ofNat_toNat_eq] using hm'))
      · fsteps_straight
        exact hJ nv 0#64 ml ⟨xs, hxsLen, hnLe, Nat.zero_le _, hBnd1, hCovAll, hNodup1, hml⟩
  · -- Phase 1 loop entry (n = 0, i = 0)
    fsteps_straight; exact hJ 0#64 0#64 m ⟨outBuf, hOutLen, Nat.zero_le _, Nat.zero_le _,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), hm⟩

#assert_std3 ca_collect_exts_desc_wp

/-! ## Shared Field-Slot & `CaCtxCoreAt` Helpers (Fns 19–20) -/

theorem caCtxState_append_field {L : CaCtxLayout} {cs : CaCtxState} {f : CaFieldEntry}
    (hwf : cs.Wf L) (hCap : cs.fields.length < L.fieldCap) (hfWf : f.Wf cs.exts)
    (hfNeQq : f ≠ .qq) :
    let cs' : CaCtxState := { cs with fields := cs.fields ++ [f] }
    cs'.Wf L ∧ cs.Extends cs' ∧ (cs.CanonQuad → cs'.CanonQuad) ∧
    (cs.LogNonzero → cs'.LogNonzero) := by
  intro cs'
  have hExt : cs.Extends cs' := by
    refine ⟨Nat.le_refl _, by simp [cs'], Nat.le_refl _, fun i hi =>
      ⟨cs.exts[i]'hi, cs.exts[i]'hi, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi,
       rfl, rfl, rfl, fun _ _ _ h => h⟩,
      fun i hi => by
        dsimp only [cs']
        rw [List.getElem?_append_left hi],
      fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  have hWf' : cs'.Wf L := by
    refine ⟨hwf.1, hwf.2.1,
      by simp only [cs', List.length_append, List.length_singleton]; exact hCap,
      hwf.2.2.2.1,
      by dsimp only [cs']; rw [List.getElem?_append_left (by
        have h0 := hwf.2.2.2.2.1
        cases h : cs.fields with | nil => simp [h] at h0 | cons _ _ => simp)]; exact hwf.2.2.2.2.1,
      fun i hi => ?_,
      fun f0 hf0 => by
        dsimp only [cs'] at hf0
        rcases List.mem_append.mp hf0 with h1 | h2
        · exact hwf.2.2.2.2.2.2.1 f0 h1
        · rw [List.mem_singleton.mp h2]; exact hfWf,
      fun a ha => caElemWf_mono_ctx hExt (hwf.2.2.2.2.2.2.2.1 a ha),
      fun i hi => by
        dsimp only [cs'] at hi
        by_cases hlt : i < cs.fields.length
        · rw [List.getElem?_append_left hlt] at hi
          exact hwf.2.2.2.2.2.2.2.2 i hi
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
          have heq : i - cs.fields.length = 0 := by
            cases h : i - cs.fields.length with
            | zero => rfl
            | succ k => simp [h] at hi
          rw [heq] at hi; simp at hi
          exact absurd hi hfNeQq⟩
    have hOld := hwf.2.2.2.2.2.1 i hi
    refine ⟨hOld.1, hOld.2.1, ?_⟩
    have h3 := hOld.2.2
    cases hk : (cs.exts[i]'hi).kind with
    | qqbar _ _ | constPi | constLog2 | atanOf _ | atanhOf _ => rw [hk] at h3; exact h3
    | expOf arg | logOf arg | sqrtOf arg =>
      rw [hk] at h3
      obtain ⟨aidx, argElem, h1, h2, h3a, h4, h5, h6⟩ := h3
      have hfiLt : caElemFieldIdx argElem < cs.fields.length := (caElemWf_field_lt hwf h3a).1
      refine ⟨aidx, argElem, h1, h2, caElemWf_mono_ctx hExt h3a,
        by rw [caFieldScale_mono_ctx hExt hfiLt]; exact h4,
        caDen_mono_ctx hwf hExt h5, fun f0 hf0 => ?_⟩
      dsimp only [cs'] at hf0
      rw [List.getElem?_append_left hfiLt] at hf0
      exact h6 f0 hf0
  exact ⟨hWf', hExt, id, id⟩

theorem caCtxFullAt_split_field_slot {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hCap : cs.fields.length < L.fieldCap) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    (CaCtxCoreAt L ctxPtr st ar cs 1 0 ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆ R) m := by
  obtain ⟨hwf, hu⟩ := caCtxFullAt_unpack hm
  have hTail : 96 * (L.fieldCap - cs.fields.length) =
      96 + 96 * (L.fieldCap - (cs.fields.length + 1)) := cfo_mul96_split hCap
  have hBnd : 96 + 96 * (L.fieldCap - (cs.fields.length + 1)) ≤ 2 ^ 64 :=
    hTail ▸ cfo_mul96_le64 hwf.1.2.2.2.2.2.2.1
  have hAddr : L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length) + BitVec.ofNat 64 96 =
      L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  have hSp := sep_mono
    (P := region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)))
    (P' := region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆
      region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + 1)))
        (96 * (L.fieldCap - (cs.fields.length + 1))))
    (fun _ h => by
      rw [hTail] at h
      have hs := (region_split (a := L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
        (n1 := 96) (n2 := 96 * (L.fieldCap - (cs.fields.length + 1))) hBnd) ▸ h
      rw [hAddr] at hs; exact hs)
    (fperm% hu : (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆ _) m)
  have hCore := caCtxCoreAt_pack (L := L) (ctxPtr := ctxPtr) (st := st) (ar := ar) (cs := cs)
    (fSkip := 1) (aSkip := 0) hwf hCap hwf.2.2.2.1
    (by simpa [Nat.add_zero] using (fperm% hSp :
      (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
       cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
       cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
       cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
       cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
       cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
       cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
       cell64 (ctxPtr + 72#64) L.argsPtr ⋆
       cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
       cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
       cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
       cell64 (ctxPtr + 112#64) cs.trigForm ⋆
       CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       CaExtArrayAt st L.extsPtr cs.exts ⋆
       region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
         (224 * (L.extCap - cs.exts.length)) ⋆
       CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
       region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + 1)))
         (96 * (L.fieldCap - (cs.fields.length + 1))) ⋆
       CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
       region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
         (144 * (L.argCap - cs.args.length)) ⋆
       (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆ R)) m))
  fperm hCore

theorem caCtxCoreAt_10_cancel_field {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs 1 0 ⋆
           region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆ R) m) :
    (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m := by
  obtain ⟨hwf, hCap, _, hu⟩ := caCtxCoreAt_unpack (fperm% hm :
    (CaCtxCoreAt L ctxPtr st ar cs 1 0 ⋆ _) m)
  have hTail : 96 + 96 * (L.fieldCap - (cs.fields.length + 1)) =
      96 * (L.fieldCap - cs.fields.length) := (cfo_mul96_split hCap).symm
  have hBnd : 96 + 96 * (L.fieldCap - (cs.fields.length + 1)) ≤ 2 ^ 64 :=
    hTail.symm ▸ cfo_mul96_le64 hwf.1.2.2.2.2.2.2.1
  have hAddr : L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length) + BitVec.ofNat 64 96 =
      L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  have hMrg := sep_mono
    (P := region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆
      region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + 1)))
        (96 * (L.fieldCap - (cs.fields.length + 1))))
    (P' := region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)))
    (fun _ h => by
      rw [← hAddr] at h
      have hm0 := region_merge (a := L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
        (n1 := 96) (n2 := 96 * (L.fieldCap - (cs.fields.length + 1))) hBnd h
      rw [hTail] at hm0; exact hm0)
    (fperm% hu : ((region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆
      region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + 1)))
        (96 * (L.fieldCap - (cs.fields.length + 1)))) ⋆ _) m)
  exact caCtxFullAt_pack hwf (by simpa [Nat.add_zero] using (fperm% hMrg :
    (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
     cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
     cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
     cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
     cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
     cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
     cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
     cell64 (ctxPtr + 72#64) L.argsPtr ⋆
     cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
     cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
     cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
     cell64 (ctxPtr + 112#64) cs.trigForm ⋆
     CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
     CaExtArrayAt st L.extsPtr cs.exts ⋆
     region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
       (224 * (L.extCap - cs.exts.length)) ⋆
     CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
       (96 * (L.fieldCap - cs.fields.length)) ⋆
     CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
     region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
       (144 * (L.argCap - cs.args.length)) ⋆ R) m))

theorem caCtxCoreAt_10_commit_field {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfWf : f.Wf cs.exts) (hfNeQq : f ≠ .qq)
    (hm : (CaCtxCoreAt L ctxPtr st ar cs 1 0 ⋆
           CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) f ⋆ R) m) :
    storeOk m i64 (ctxPtr + 56#64) ∧
    (CaCtxFullAt L ctxPtr st ar { cs with fields := cs.fields ++ [f] } ⋆ R)
      (storeMem m i64 (ctxPtr + 56#64) (BitVec.ofNat 64 (cs.fields.length + 1))) := by
  obtain ⟨hwf, hCap, _, hu⟩ := caCtxCoreAt_unpack (fperm% hm :
    (CaCtxCoreAt L ctxPtr st ar cs 1 0 ⋆ _) m)
  obtain ⟨hok, hm1⟩ := store_cell64 (BitVec.ofNat 64 (cs.fields.length + 1))
    (fperm% hu : (cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆ _) m)
  have hApp := sep_mono
    (P := CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
      CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) f)
    (P' := CaFieldArrayAt st L.fieldsPtr (cs.fields ++ [f]))
    (fun m0 h => by
      have h0 : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
          CaFieldArrayAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) [f]) m0 := by
        dsimp only [CaFieldArrayAt]; fperm h
      exact (caFieldArrayAt_append (xs := cs.fields) (ys := [f])).mpr h0)
    (fperm% hm1 :
      ((CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) f) ⋆ _)
        (storeMem m i64 (ctxPtr + 56#64) (BitVec.ofNat 64 (cs.fields.length + 1))))
  have ⟨hwf', _, _, _⟩ := caCtxState_append_field hwf hCap hfWf hfNeQq
  refine ⟨hok, caCtxFullAt_pack (cs := { cs with fields := cs.fields ++ [f] }) hwf' ?_⟩
  have hLenApp : (cs.fields ++ [f]).length = cs.fields.length + 1 := by simp
  dsimp only; rw [hLenApp]
  exact (by simpa [Nat.add_zero] using (fperm% hApp :
    (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
     cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
     cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
     cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
     cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
     cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 (cs.fields.length + 1)) ⋆
     cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
     cell64 (ctxPtr + 72#64) L.argsPtr ⋆
     cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
     cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
     cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
     cell64 (ctxPtr + 112#64) cs.trigForm ⋆
     CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
     CaExtArrayAt st L.extsPtr cs.exts ⋆
     region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
       (224 * (L.extCap - cs.exts.length)) ⋆
     CaFieldArrayAt st L.fieldsPtr (cs.fields ++ [f]) ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + 1)))
       (96 * (L.fieldCap - (cs.fields.length + 1))) ⋆
     CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
     region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
       (144 * (L.argCap - cs.args.length)) ⋆ R)
    (storeMem m i64 (ctxPtr + 56#64) (BitVec.ofNat 64 (cs.fields.length + 1)))))

private def caFieldIsVietaTag : CaFieldEntry → BitVec 64
  | .mpoly _ _ true _ _ => 1#64
  | _ => 0#64

private theorem caFieldFullAt_load_isVieta {st : PoolState} {p : BitVec 64} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaFieldFullAt st p f ⋆ R) m) :
    loadVal m i64 (p + 80#64) = some (caFieldIsVietaTag f) := by
  cases f with
  | qq =>
    dsimp only [CaFieldFullAt, caFieldIsVietaTag] at hm ⊢
    exact loadVal_cell64 (fperm% hm)
  | nf e nm =>
    dsimp only [caFieldIsVietaTag]
    obtain ⟨m1, m2, rfl, hd, ⟨extP, h1⟩, _⟩ := sep_iff.mp hm
    exact loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (fperm% h1))
  | mpoly es id iv s vp =>
    obtain ⟨m1, m2, rfl, hd, ⟨extP, idP, hs, ic, _, _, _, h1⟩, _⟩ := sep_iff.mp hm
    cases iv with
    | true =>
      dsimp only [caFieldIsVietaTag] at h1 ⊢
      exact loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (fperm% h1))
    | false =>
      dsimp only [caFieldIsVietaTag] at h1 ⊢
      exact loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (fperm% h1))

private theorem caCtxFullAt_load_field_isVieta {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i : Nat} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hf : cs.fields[i]? = some f) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * i) + 80#64) = some (caFieldIsVietaTag f) :=
      by
  have hi : i < cs.fields.length := cfo_list_lt_of_some hf
  have hEq : cs.fields[i]'hi = f := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hf)
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨F, hSp, _, _⟩ := caFieldArrayAt_split_idx hi (fperm% hu :
    (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hEq] at hSp
  exact caFieldFullAt_load_isVieta (fperm% hSp :
    (CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * i)) f ⋆ _) m)

private theorem caField_init_mpoly_empty {st : PoolState} {p permPtr : BitVec 64}
    {es : List Nat} {m : Mem 64}
    (hm : (cell64 p 2#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 es.length) ⋆
           cell64 (p + 16#64) permPtr ⋆ cell64 (p + 24#64) 0#64 ⋆
           cell64 (p + 32#64) 3#64 ⋆ cell64 (p + 40#64) 0#64 ⋆ cell64 (p + 48#64) 0#64 ⋆
           cell64 (p + 56#64) 0#64 ⋆ cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
           cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 3#64 ⋆
           array64 permPtr (es.map (BitVec.ofNat 64))) m) :
    CaFieldFullAt st p (.mpoly es [] false 1 []) m := by
  refine ⟨permPtr, 0#64, 3#64, 0, Nat.le_refl _, by decide, BigInt.Denotes.one st, ?_⟩
  have hQSlot : (FmpqPolyEmptySlot (p + 24#64) ⋆
      (cell64 p 2#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 es.length) ⋆
       cell64 (p + 16#64) permPtr ⋆ array64 permPtr (es.map (BitVec.ofNat 64)) ⋆
       cell64 (p + 56#64) 0#64 ⋆ cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
       cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 3#64)) m := by
    have hsp : ((cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 24#64 + 8#64) 3#64 ⋆
        cell64 (p + 24#64 + 16#64) 0#64 ⋆ cell64 (p + 24#64 + 24#64) 0#64) ⋆ _) m := fperm!% hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨0#64, 3#64, h1⟩, fperm% h2⟩
  unfold FmpzMpolyArrayAt
  simp only [List.length_nil, Nat.sub_self, Nat.mul_zero, Bool.false_eq_true, ↓reduceIte,
    region_zero]
  fperm hQSlot

/-! ## 19. `ca_ctx_field_mpoly_from_exts_wp` (Fn 19) -/

private theorem list_nodup_of_strict_desc : ∀ (xs : List Nat),
    (∀ (a b : Nat) (hab : a < b) (hb : b < xs.length),
      xs[b]'hb < xs[a]'(Nat.lt_trans hab hb)) → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, hDesc => by
    refine List.nodup_cons.mpr ⟨?_, list_nodup_of_strict_desc rest (fun a b hab hb => ?_)⟩
    · intro hmem
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hmem
      have hlt := hDesc 0 (k + 1) (Nat.zero_lt_succ k) (Nat.succ_lt_succ hk)
      rw [List.getElem_cons_zero, List.getElem_cons_succ, hEq] at hlt
      exact Nat.lt_irrefl _ hlt
    · have hlt := hDesc (a + 1) (b + 1) (Nat.succ_lt_succ hab) (Nat.succ_lt_succ hb)
      simpa using hlt

private theorem store_cell64_cont {p w v : BitVec 64} {R : Mem 64 → Prop} {P : Prop} {m : Mem 64}
    (hm : (cell64 p w ⋆ R) m)
    (hk : ∀ m1, m1 = storeMem m i64 p v → (cell64 p v ⋆ R) m1 → P) :
    storeOk m i64 p ∧ P := by
  obtain ⟨hok, hm1⟩ := store_cell64 v hm
  exact ⟨hok, hk _ rfl hm1⟩

private theorem region96_init_mpoly_cells {p permPtr slen : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (region p 96 ⋆ R) m) :
    let m1 := storeMem m i64 p 2#64
    let m2 := storeMem m1 i64 (p + 8#64) slen
    let m3 := storeMem m2 i64 (p + 16#64) permPtr
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    let m5 := storeMem m4 i64 (p + 32#64) 3#64
    let m6 := storeMem m5 i64 (p + 40#64) 0#64
    let m7 := storeMem m6 i64 (p + 48#64) 0#64
    let m8 := storeMem m7 i64 (p + 56#64) 0#64
    let m9 := storeMem m8 i64 (p + 64#64) 0#64
    let m10 := storeMem m9 i64 (p + 72#64) 0#64
    let m11 := storeMem m10 i64 (p + 80#64) 0#64
    let m12 := storeMem m11 i64 (p + 88#64) 3#64
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
    storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64) ∧
    (cell64 p 2#64 ⋆ cell64 (p + 8#64) slen ⋆ cell64 (p + 16#64) permPtr ⋆
     cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) 3#64 ⋆ cell64 (p + 40#64) 0#64 ⋆
     cell64 (p + 48#64) 0#64 ⋆ cell64 (p + 56#64) 0#64 ⋆ cell64 (p + 64#64) 0#64 ⋆
     cell64 (p + 72#64) 0#64 ⋆ cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 3#64 ⋆ R) m12 := by
  obtain ⟨mR, mF, rfl, hd, hReg, hF⟩ := sep_iff.mp hm
  obtain ⟨ws, hlen, harr⟩ := region_to_array64C 12 p (by decide) hReg
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ |
    ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [array64, array] at harr
  have h0 : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
      cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
      cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11 ⋆ R)
      (mR.union mF) := by
    have ha := sep_iff.mpr ⟨mR, mF, rfl, hd, harr, hF⟩; fperm! ha
  dsimp only
  refine store_cell64_cont (v := 2#64) (fperm% h0) (fun m1 hm1 h1 => by
    rw [← hm1]; refine store_cell64_cont (v := slen) (fperm% h1) (fun m2 hm2 h2 => by
    rw [← hm2]; refine store_cell64_cont (v := permPtr) (fperm% h2) (fun m3 hm3 h3 => by
    rw [← hm3]; refine store_cell64_cont (v := 0#64) (fperm% h3) (fun m4 hm4 h4 => by
    rw [← hm4]; refine store_cell64_cont (v := 3#64) (fperm% h4) (fun m5 hm5 h5 => by
    rw [← hm5]; refine store_cell64_cont (v := 0#64) (fperm% h5) (fun m6 hm6 h6 => by
    rw [← hm6]; refine store_cell64_cont (v := 0#64) (fperm% h6) (fun m7 hm7 h7 => by
    rw [← hm7]; refine store_cell64_cont (v := 0#64) (fperm% h7) (fun m8 hm8 h8 => by
    rw [← hm8]; refine store_cell64_cont (v := 0#64) (fperm% h8) (fun m9 hm9 h9 => by
    rw [← hm9]; refine store_cell64_cont (v := 0#64) (fperm% h9) (fun m10 hm10 h10 => by
    rw [← hm10]; refine store_cell64_cont (v := 0#64) (fperm% h10)
                   (fun m11 hm11 h11 => by
    rw [← hm11]; refine store_cell64_cont (v := 3#64) (fperm% h11)
                   (fun m12 hm12 h12 => by
    rw [← hm12]; fperm h12))))))))))))

private theorem inRange_or_join_ops {a : BitVec 64} {n1 n2 : Nat} (h : n1 + n2 < 2 ^ 64)
    (x : BitVec 64) :
    (inRange a n1 x ∨ inRange (a + BitVec.ofNat 64 n1) n2 x) ↔ inRange a (n1 + n2) x := by
  simp only [inRange]
  have hsub : x - (a + BitVec.ofNat 64 n1) = (x - a) - BitVec.ofNat 64 n1 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [hsub]
  have hn1 : (BitVec.ofNat 64 n1).toNat = n1 :=
    cfo_bv64_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
  by_cases hlt : (x - a).toNat < n1
  · exact ⟨fun _ => Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), fun _ => Or.inl hlt⟩
  · have hle : n1 ≤ (x - a).toNat := Nat.le_of_not_lt hlt
    have hsubNat : ((x - a) - BitVec.ofNat 64 n1).toNat = (x - a).toNat - n1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hn1.symm ▸ hle)), hn1]
    rw [hsubNat]; constructor
    · rintro (h1 | h2)
      · exact absurd h1 hlt
      · have h3 := Nat.add_lt_add_left h2 n1; rwa [Nat.add_sub_of_le hle] at h3
    · intro h1
      exact Or.inr (Nat.lt_of_add_lt_add_left (by rw [Nat.add_sub_of_le hle]; exact h1))

private theorem ca_mpoly_from_exts_cancel_conserves {L : CaCtxLayout}
    {ctx sorted slenSlot permIdxs : BitVec 64} {st st' : PoolState} {ar ar' : ArenaState}
    {cs : CaCtxState} {slen : Nat} {dF' : BitVec 64 → Prop}
    {outXs' ps : List (BitVec 64)} {R1 R2 : Mem 64 → Prop} {ml m5 : Mem 64}
    (har : ar.Wf) (har' : ar'.Wf)
    (hExt : (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)).Extends ar')
    (hCapAll : 8 * cs.exts.length + 8 + 8 * slen ≤ ar.cap - ar.top)
    (hSPtr : sorted = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hSlPtr : slenSlot = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * cs.exts.length))
    (hPPtr : permIdxs = ar.bufPtr + BitVec.ofNat 64 (ar.top + (8 * cs.exts.length + 8)))
    (hOutLen : outXs'.length = cs.exts.length) (hpsLen : ps.length = slen)
    (hConsB : (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)).Conserves ar'
      (fun k => inRange (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 k ∨
        inRange permIdxs (8 * slen) k) dF')
    (hml : (CaCtxCoreAt L ctx st (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)) cs 1 0 ⋆
            region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆
            array64 permIdxs ps ⋆ R1) ml)
    (hm5 : (CaCtxCoreAt L ctx st' ar' cs 1 0 ⋆
            WithDom (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96) dF' ⋆
            array64 sorted outXs' ⋆ cell64 slenSlot (BitVec.ofNat 64 slen) ⋆
            MemDom ar.retired ⋆ R2) m5) :
    let arFin := ((ar'.retire (inRange sorted (8 * cs.exts.length))).retire
      (inRange slenSlot 8)).retire ar.retired
    arFin.Wf ∧ ar.Extends arFin ∧ ar.Conserves arFin (fun _ => False) (fun _ => False) ∧
    (CaCtxFullAt L ctx st' arFin cs ⋆ R2) m5 := by
  intro arFin
  have hCap64 : ar.cap < 2 ^ 64 := Nat.lt_trans har.2.1 (by decide)
  have hBnd8Lt : 8 * cs.exts.length + 8 + 8 * slen < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hCapAll (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hCap64)
  have hBnd8 : 8 * cs.exts.length + 8 + 8 * slen ≤ 2 ^ 64 := Nat.le_of_lt hBnd8Lt
  have hBndExt : 8 * cs.exts.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hBnd8)
  have hBndSlen : 8 * slen ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) hBnd8
  have hm5r : (CaCtxCoreAt L ctx st' ar' cs 1 0 ⋆
      region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆
      (array64 sorted outXs' ⋆ cell64 slenSlot (BitVec.ofNat 64 slen) ⋆
       MemDom ar.retired ⋆ R2)) m5 := by
    have h0 :=
      sep_mono
        (P := WithDom (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96) dF')
      (P' := region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96)
      (fun _ h => h.1) (fperm% hm5 :
        (WithDom (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96) dF' ⋆ _) m5)
    fperm h0
  have hDF'Eq : ∀ k, dF' k ↔
      inRange (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 k := by
    obtain ⟨ma, _, _, _, ⟨hRegA, hDomA⟩, _⟩ := sep_iff.mp
      (fperm% hm5 :
        (WithDom (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96) dF' ⋆ _) m5)
    rw [region_eq_memDom (by decide)] at hRegA
    intro k; rw [← hDomA k, hRegA k]
  have hDisjRet : ∀ k, ¬ (inRange (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 k ∧
      ar'.retired k) := by
    obtain ⟨_, hSpAr5, _⟩ := caCtxCoreAt_split_arena
      (fperm% hm5r : (CaCtxCoreAt L ctx st' ar' cs 1 0 ⋆ _) m5)
    unfold FlintArenaAt at hSpAr5
    obtain ⟨mA, mB, _, hd, hA, hB⟩ := sep_iff.mp
      (fperm% hSpAr5 :
        (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆
         (MemDom ar'.retired ⋆ _)) m5)
    obtain ⟨mB1, mB2, rfl, _, hRet, _⟩ := sep_iff.mp hB
    rw [region_eq_memDom (by decide)] at hA
    intro k ⟨hF, hR⟩
    have hm1 : k ∈ mA := (hA k).mpr hF
    have hm2 : k ∈ mB1 := (hRet k).mpr hR
    exact (eq_empty_iff_forall_not_mem.mp hd k)
      (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨hm1, Or.inl hm2⟩)
  have hDisjPerm : ∀ k, ¬ (inRange (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 k ∧
      inRange permIdxs (8 * slen) k) := by
    obtain ⟨mA, mB, _, hd, hA, hB⟩ := sep_iff.mp
      (fperm% hml :
        (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆
         (array64 permIdxs ps ⋆ _)) ml)
    obtain ⟨mB1, mB2, rfl, _, hArrP, _⟩ := sep_iff.mp hB
    have hRegP : region permIdxs (8 * slen) mB1 := by
      rw [← hpsLen]; exact array64_to_region (hpsLen.symm ▸ hBndSlen) hArrP
    rw [region_eq_memDom (by decide)] at hA
    rw [region_eq_memDom hBndSlen] at hRegP
    intro k ⟨hF, hP⟩
    have hm1 : k ∈ mA := (hA k).mpr hF
    have hm2 : k ∈ mB1 := (hRegP k).mpr hP
    exact (eq_empty_iff_forall_not_mem.mp hd k)
      (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨hm1, Or.inl hm2⟩)
  have hDisjDel : ∀ k, ¬ (inRange (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 k ∧
      (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)).Delta ar' k) := by
    obtain ⟨_, hSpArL, _⟩ := caCtxCoreAt_split_arena
      (fperm% hml :
        (CaCtxCoreAt L ctx st
          (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)) cs 1 0 ⋆ _) ml)
    unfold FlintArenaAt at hSpArL
    dsimp only [ArenaState.clearRetired, ArenaState.bump] at hSpArL
    obtain ⟨mA, mB, _, hd, hA, hB⟩ := sep_iff.mp
      (fperm% hSpArL :
        (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆
         (region (ar.bufPtr + BitVec.ofNat 64 (ar.top + (8 * cs.exts.length + 8 + 8 * slen)))
           (ar.cap - (ar.top + (8 * cs.exts.length + 8 + 8 * slen))) ⋆ _)) ml)
    obtain ⟨mB1, mB2, rfl, _, hTail, _⟩ := sep_iff.mp hB
    obtain ⟨_, hc1, ht1, _⟩ := hExt
    dsimp only [ArenaState.clearRetired, ArenaState.bump] at hc1 ht1
    rw [region_eq_memDom (by decide)] at hA
    rw [region_eq_memDom (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hCap64))] at hTail
    intro k ⟨hF, hD⟩
    have hInTail : inRange
      (ar.bufPtr + BitVec.ofNat 64 (ar.top + (8 * cs.exts.length + 8 + 8 * slen)))
        (ar.cap - (ar.top + (8 * cs.exts.length + 8 + 8 * slen))) k := by
      unfold ArenaState.Delta at hD
      unfold inRange at hD ⊢
      dsimp only [ArenaState.clearRetired, ArenaState.bump] at hD
      exact Nat.lt_of_lt_of_le hD (Nat.sub_le_sub_right (hc1 ▸ har'.1) _)
    have hm1 : k ∈ mA := (hA k).mpr hF
    have hm2 : k ∈ mB1 := (hTail k).mpr hInTail
    exact (eq_empty_iff_forall_not_mem.mp hd k)
      (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨hm1, Or.inl hm2⟩)
  have hm5Full := caCtxCoreAt_10_cancel_field hm5r
  fsep_apply [cell64_to_region (a := slenSlot)] at hm5Full
  have h1 := sep_mono (P' := region sorted (8 * cs.exts.length))
    (fun _ h => by rw [← hOutLen]; exact array64_to_region (hOutLen.symm ▸ hBndExt) h)
    (fperm% hm5Full : (array64 sorted outXs' ⋆ _) m5)
  have hRegS : (region sorted (8 * cs.exts.length) ⋆ region slenSlot 8 ⋆
      (CaCtxFullAt L ctx st' ar' cs ⋆ MemDom ar.retired ⋆ R2)) m5 := fperm% h1
  obtain ⟨FA5, hSp5, hRe5⟩ := caCtxFullAt_split_arena
    (fperm% hRegS : (CaCtxFullAt L ctx st' ar' cs ⋆ _) m5)
  have hAbs1 := arena_absorb_region hBndExt
    (fperm% hSp5 :
      (FlintArenaAt L.arenaPtr ar' ⋆ region sorted (8 * cs.exts.length) ⋆ _) m5)
  have hAbs2 := arena_absorb_region (by decide)
    (fperm% hAbs1 : (FlintArenaAt L.arenaPtr _ ⋆ region slenSlot 8 ⋆ _) m5)
  have hAbs3 : (FlintArenaAt L.arenaPtr
      (((ar'.retire (inRange sorted (8 * cs.exts.length))).retire
        (inRange slenSlot 8)).retire ar.retired) ⋆ FA5 ⋆ R2) m5 := by
    unfold FlintArenaAt ArenaState.retire at hAbs2 ⊢
    have hmD := memDom_merge (fperm% hAbs2 : (MemDom _ ⋆ MemDom ar.retired ⋆ _) m5)
    fperm hmD
  obtain ⟨hb1, hc1, ht1, _⟩ := hExt
  dsimp only [ArenaState.clearRetired, ArenaState.bump] at hb1 hc1 ht1
  refine ⟨har',
    ⟨hb1, hc1, Nat.le_trans (Nat.le_add_right _ _) ht1, fun x hx => Or.inr hx⟩,
    ?_, hRe5 _ R2 m5 hAbs3⟩
  intro k
  have hc := hConsB k
  rw [hDF'Eq k] at hc
  dsimp only [ArenaState.clearRetired, ArenaState.bump] at hc
  have hArRet : ar'.retired k ↔
      (inRange permIdxs (8 * slen) k ∨
       (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)).Delta ar' k) := by
    constructor
    · intro hr
      rcases (hc.mp (Or.inr hr)) with (hF | hP) | hFalse | hD
      · exact absurd ⟨hF, hr⟩ (hDisjRet k)
      · exact Or.inl hP
      · exact False.elim hFalse
      · exact Or.inr hD
    · rintro (hP | hD)
      · rcases (hc.mpr (Or.inl (Or.inr hP))) with hF | hr
        · exact absurd ⟨hF, hP⟩ (hDisjPerm k)
        · exact hr
      · rcases (hc.mpr (Or.inr (Or.inr hD))) with hF | hr
        · exact absurd ⟨hF, hD⟩ (hDisjDel k)
        · exact hr
  have hJoin : (inRange sorted (8 * cs.exts.length) k ∨ inRange slenSlot 8 k ∨
      inRange permIdxs (8 * slen) k ∨
      (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)).Delta ar' k) ↔
      ar.Delta arFin k := by
    have hsub : 8 * cs.exts.length + 8 + 8 * slen +
        (ar'.top - (ar.top + (8 * cs.exts.length + 8 + 8 * slen))) = arFin.top - ar.top := by
      dsimp only [arFin, ArenaState.retire]
      apply Nat.add_left_cancel (n := ar.top)
      rw [← Nat.add_assoc, Nat.add_sub_of_le ht1,
        Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) ht1)]
    have h1 := inRange_or_join_ops (a := ar.bufPtr + BitVec.ofNat 64 ar.top)
      (n1 := 8 * cs.exts.length) (n2 := 8)
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBnd8Lt) k
    have h2 := inRange_or_join_ops (a := ar.bufPtr + BitVec.ofNat 64 ar.top)
      (n1 := 8 * cs.exts.length + 8) (n2 := 8 * slen) hBnd8Lt k
    have h3Lt : 8 * cs.exts.length + 8 + 8 * slen +
        (ar'.top - (ar.top + (8 * cs.exts.length + 8 + 8 * slen))) < 2 ^ 64 := by
      rw [hsub]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (hc1 ▸ har'.1) hCap64)
    have h3 := inRange_or_join_ops (a := ar.bufPtr + BitVec.ofNat 64 ar.top)
      (n1 := 8 * cs.exts.length + 8 + 8 * slen)
      (n2 := ar'.top - (ar.top + (8 * cs.exts.length + 8 + 8 * slen))) h3Lt k
    have ha1 : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (8 * cs.exts.length) =
      slenSlot := by
      rw [hSlPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have ha2 : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (8 * cs.exts.length + 8) =
      permIdxs := by
      rw [hPPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have ha3 : ar.bufPtr + BitVec.ofNat 64 ar.top +
      BitVec.ofNat 64 (8 * cs.exts.length + 8 + 8 * slen) =
        ar.bufPtr + BitVec.ofNat 64 (ar.top + (8 * cs.exts.length + 8 + 8 * slen)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha1] at h1; rw [ha2] at h2; rw [ha3, hsub] at h3
    rw [hSPtr]; dsimp only [ArenaState.Delta, ArenaState.clearRetired, ArenaState.bump]
    constructor
    · rintro (hS | hSl | hP | hD)
      · exact h3.mp (Or.inl (h2.mp (Or.inl (h1.mp (Or.inl hS)))))
      · exact h3.mp (Or.inl (h2.mp (Or.inl (h1.mp (Or.inr hSl)))))
      · exact h3.mp (Or.inl (h2.mp (Or.inr hP)))
      · exact h3.mp (Or.inr hD)
    · intro hAll
      rcases h3.mpr hAll with h12 | hD
      · rcases h2.mpr h12 with h10 | hP
        · rcases h1.mpr h10 with hS | hSl
          · exact Or.inl hS
          · exact Or.inr (Or.inl hSl)
        · exact Or.inr (Or.inr (Or.inl hP))
      · exact Or.inr (Or.inr (Or.inr hD))
  dsimp only [arFin, ArenaState.retire]; simp only [false_or]; rw [hArRet]
  constructor
  · rintro (((hPD | hS) | hSl) | hR)
    · rcases hPD with hP | hD
      · exact Or.inr (hJoin.mp (Or.inr (Or.inr (Or.inl hP))))
      · exact Or.inr (hJoin.mp (Or.inr (Or.inr (Or.inr hD))))
    · exact Or.inr (hJoin.mp (Or.inl hS))
    · exact Or.inr (hJoin.mp (Or.inr (Or.inl hSl)))
    · exact Or.inl hR
  · rintro (hR | hDel)
    · exact Or.inr hR
    · rcases hJoin.mpr hDel with hS | hSl | hP | hD
      · exact Or.inl (Or.inl (Or.inr hS))
      · exact Or.inl (Or.inr hSl)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hP)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hD)))

private theorem ca_mpoly_from_exts_enter_setup {L : CaCtxLayout}
  {ctx fidxOut wOld extsPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {inXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hctxWf : cs.Wf L) (hInBnd : ∀ w ∈ inXs, w.toNat < cs.exts.length)
    (hLenPos : 0 < inXs.length)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R) m) :
    0 < cs.exts.length ∧ cs.exts.length < 2 ^ 24 ∧ 8 * cs.exts.length < 2 ^ 64 ∧
    ((if (BitVec.ofNat 64 cs.exts.length * (8 : BitVec 64)).toNat = 0 then 8
      else (BitVec.ofNat 64 cs.exts.length * (8 : BitVec 64)).toNat) + 7) / 8 * 8 =
      8 * cs.exts.length ∧
    ∃ FA : Mem 64 → Prop,
      loadVal m i64 ctx = some L.polyPtr ∧
      loadVal m i64 (L.polyPtr + 8#64) = some L.arenaPtr ∧
      loadVal m i64 (ctx + 32#64) = some (BitVec.ofNat 64 cs.exts.length) ∧
      loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) ∧
      (∀ ar' R' m', (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ R') m' →
        (CaCtxFullAt L ctx st ar' cs ⋆ R') m') ∧
      (FlintArenaAt L.arenaPtr ar.clearRetired ⋆ MemDom ar.retired ⋆
        (FA ⋆ cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R)) m := by
  have hMaxPos : 0 < cs.exts.length := by
    obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil inXs (List.ne_nil_of_length_pos hLenPos)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hInBnd w0 hw0)
  have hMaxLt24 : cs.exts.length < 2 ^ 24 :=
    Nat.lt_of_le_of_lt hctxWf.2.1 hctxWf.1.2.2.2.2.1
  have hMaxBytesLt : 8 * cs.exts.length < 2 ^ 64 := cfo_mul8_lt64 hMaxLt24
  have hMaxBV : BitVec.ofNat 64 cs.exts.length * (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * cs.exts.length) := by
    rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hAl1 : ((if (BitVec.ofNat 64 cs.exts.length * (8 : BitVec 64)).toNat = 0 then 8
      else (BitVec.ofNat 64 cs.exts.length * (8 : BitVec 64)).toNat) + 7) / 8 * 8 =
      8 * cs.exts.length := by
    rw [hMaxBV, cfo_bv64_ofNat_lt hMaxBytesLt]
    have hnz : 8 * cs.exts.length ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hMaxPos)
    simp only [hnz, ↓reduceIte]; exact cfo_mul8_align
  have hldPoly := caCtxFullAt_load_poly (m := m) (fperm% hm)
  have hldArena := caCtxFullAt_load_arena (m := m) (fperm% hm)
  have hldExtLen := caCtxFullAt_load_extLen (m := m) (fperm% hm)
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  have hldTop : loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at hSpA; exact loadVal_cell64 (fperm% hSpA)
  have h1 := arena_enter_frame (fperm% hSpA : (FlintArenaAt L.arenaPtr ar ⋆ _) m)
  exact ⟨hMaxPos, hMaxLt24, hMaxBytesLt, hAl1, FA, hldPoly, hldArena, hldExtLen, hldTop, hReA,
    fperm% h1⟩

private theorem ca_mpoly_from_exts_rel0 {L : CaCtxLayout} {ctx sorted slenSlot : BitVec 64}
    {st' : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {ws : List (BitVec 64)} {wSl : BitVec 64} {R' : Mem 64 → Prop} {ml : Mem 64}
    (har : ar.Wf) (hMaxLt24 : cs.exts.length < 2 ^ 24)
    (hCap12 : 8 * cs.exts.length + 8 ≤ ar.cap - ar.top)
    (hSPtr : sorted = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hSlPtr : slenSlot = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * cs.exts.length))
    (hwsLen : ws.length = cs.exts.length)
    (hml : (CaCtxFullAt L ctx st' (ar.clearRetired.bump (8 * cs.exts.length + 8)) cs ⋆
      array64 sorted ws ⋆ cell64 slenSlot wSl ⋆ MemDom ar.retired ⋆ R') ml) :
    storeOk ml i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st' ar cs ⋆ R')
      (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hMaxBytesLe : 8 * cs.exts.length ≤ 2 ^ 64 := Nat.le_of_lt (cfo_mul8_lt64 hMaxLt24)
  fsep_apply [cell64_to_region (a := slenSlot)] at hml
  have h1 := sep_mono (P' := region sorted (8 * cs.exts.length))
    (fun _ h => by rw [← hwsLen]; exact array64_to_region (hwsLen.symm ▸ hMaxBytesLe) h)
    (fperm% hml : (array64 sorted ws ⋆ _) ml)
  have hSlOff : slenSlot = sorted + BitVec.ofNat 64 (8 * cs.exts.length) := by
    rw [hSlPtr, hSPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsp : ((region sorted (8 * cs.exts.length) ⋆
      region (sorted + BitVec.ofNat 64 (8 * cs.exts.length)) 8) ⋆
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump (8 * cs.exts.length + 8)) cs ⋆
       MemDom ar.retired ⋆ R')) ml := by rw [← hSlOff]; fperm h1
  have hSumLe : 8 * cs.exts.length + 8 ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_trans
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hMaxLt24 (by decide)) 8) (by decide))
  have h3 := sep_mono (P := region sorted (8 * cs.exts.length) ⋆
      region (sorted + BitVec.ofNat 64 (8 * cs.exts.length)) 8)
    (P' := region sorted (8 * cs.exts.length + 8)) (fun _ h => region_merge hSumLe h) hsp
  obtain ⟨FA0, hSp0, hRe0⟩ := caCtxFullAt_split_arena
    (fperm% h3 :
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump (8 * cs.exts.length + 8)) cs ⋆ _) ml)
  obtain ⟨hok, hmRes⟩ := arena_release_region (m := ml) har hCap12
    (by rw [Nat.add_mod, Nat.mul_mod_right])
    (by rw [← hSPtr]; fperm hSp0)
  exact ⟨hok, hRe0 ar R' _ (fperm% hmRes)⟩

private theorem ca_mpoly_from_exts_match_cov {L : CaCtxLayout} {cs : CaCtxState}
    {inXs outXs' : List (BitVec 64)} {es : List Nat} {id : List FmpzMpoly}
    {sc : Int} {vp : FmpzPoly} {idx slen : Nat}
    (hctxWf : cs.Wf L) (hilt : idx < cs.fields.length)
    (hfi : cs.fields[idx]'hilt = .mpoly es id false sc vp)
    (hEsLen : es.length = slen) (hOutLen : outXs'.length = cs.exts.length)
    (hSlenLe : slen ≤ cs.exts.length)
    (hCov : ∀ w ∈ inXs, ∃ k < slen, outXs'[k]? = some w)
    (hAllEq : ∀ k (hk : k < slen),
      BitVec.ofNat 64 (es[k]'(hEsLen.symm ▸ hk)) =
        outXs'[k]'(hOutLen.symm ▸ Nat.lt_of_lt_of_le hk hSlenLe)) :
    sc = 1 ∧ ∀ w ∈ inXs, w.toNat ∈ es := by
  have hfw := hctxWf.2.2.2.2.2.2.1 _ (List.getElem_mem hilt)
  rw [hfi] at hfw
  refine ⟨hfw.2.2.2.2.1 rfl, fun w hw => ?_⟩
  obtain ⟨k, hk, hwk⟩ := hCov w hw
  have hkOut : k < outXs'.length := hOutLen.symm ▸ Nat.lt_of_lt_of_le hk hSlenLe
  have hkEs : k < es.length := hEsLen.symm ▸ hk
  have heqK := hAllEq k hk
  rw [List.getElem?_eq_getElem hkOut] at hwk
  rw [Option.some.inj hwk] at heqK
  have heLt : es[k]'hkEs < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_trans (hfw.2.1 (es[k]'hkEs) (List.getElem_mem hkEs))
      (Nat.lt_of_le_of_lt hctxWf.2.1 hctxWf.1.2.2.2.2.1)) (by decide)
  have hTo : w.toNat = es[k]'hkEs := by
    have := congrArg BitVec.toNat heqK.symm
    rwa [cfo_bv64_ofNat_lt heLt] at this
  rw [hTo]; exact List.getElem_mem hkEs

private theorem ca_mpoly_from_exts_es_props {cs : CaCtxState} {outXs' ps : List (BitVec 64)}
    {slen : Nat} (hOutLen : outXs'.length = cs.exts.length) (hSlenLe : slen ≤ cs.exts.length)
    (hpsLen : ps.length = slen)
    (hPrevP : ∀ (k : Nat) (hk : k < slen),
      ps[k]'(hpsLen.symm ▸ hk) = outXs'[k]'(hOutLen.symm ▸ Nat.lt_of_lt_of_le hk hSlenLe))
    (hBnd : ∀ k < slen, (outXs'.getD k 0#64).toNat < cs.exts.length)
    (hDesc : ∀ a b, a < b → b < slen → (outXs'.getD b 0#64).toNat < (outXs'.getD a 0#64).toNat) :
    let es : List Nat := (outXs'.take slen).map BitVec.toNat
    es.length = slen ∧ ps = es.map (BitVec.ofNat 64) ∧
    (∀ e ∈ es, e < cs.exts.length) ∧ es.Nodup := by
  dsimp only
  have hEsLen : ((outXs'.take slen).map BitVec.toNat).length = slen := by
    simp [hOutLen, Nat.min_eq_left hSlenLe]
  refine ⟨hEsLen, ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [hpsLen, hOutLen, Nat.min_eq_left hSlenLe])
    intro k hk1 hk2
    have hkS : k < slen := hpsLen ▸ hk1
    have hp := hPrevP k hkS
    simp [List.getElem_map, List.getElem_take, hp]
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hkS : k < slen := by rw [← hEsLen]; exact hk
    have hb := hBnd k hkS
    rw [getD_eq_getElem (hOutLen.symm ▸ Nat.lt_of_lt_of_le hkS hSlenLe)] at hb
    simpa [List.getElem_map, List.getElem_take] using hb
  · exact list_nodup_of_strict_desc _ (fun a b hab hb => by
      have hbS : b < slen := by rw [← hEsLen]; exact hb
      have hd := hDesc a b hab hbS
      have hbOut : b < outXs'.length := hOutLen.symm ▸ Nat.lt_of_lt_of_le hbS hSlenLe
      rw [getD_eq_getElem (Nat.lt_trans hab hbOut), getD_eq_getElem hbOut] at hd
      simpa [List.getElem_map, List.getElem_take] using hd)

private theorem ca_mpoly_from_exts_pack_withDom
    {fp permIdxs : BitVec 64} {st : PoolState} {es : List Nat} {ps : List (BitVec 64)}
    {slen : Nat} {F : Mem 64 → Prop} {mF0 : Mem 64}
    (hEsLen : es.length = slen) (hPsEq : ps = es.map (BitVec.ofNat 64))
    (hSlenLt : 8 * slen < 2 ^ 64)
    (hmF0 : (cell64 fp 2#64 ⋆ cell64 (fp + 8#64) (BitVec.ofNat 64 slen) ⋆
      cell64 (fp + 16#64) permIdxs ⋆ cell64 (fp + 24#64) 0#64 ⋆ cell64 (fp + 32#64) 3#64 ⋆
      cell64 (fp + 40#64) 0#64 ⋆ cell64 (fp + 48#64) 0#64 ⋆ cell64 (fp + 56#64) 0#64 ⋆
      cell64 (fp + 64#64) 0#64 ⋆ cell64 (fp + 72#64) 0#64 ⋆ cell64 (fp + 80#64) 0#64 ⋆
      cell64 (fp + 88#64) 3#64 ⋆ array64 permIdxs ps ⋆ F) mF0) :
    (WithDom (CaFieldFullAt st fp (.mpoly es [] false 1 []))
      (fun k => inRange fp 96 k ∨ inRange permIdxs (8 * slen) k) ⋆ F) mF0 := by
  have hsp : ((cell64 fp 2#64 ⋆ cell64 (fp + 8#64) (BitVec.ofNat 64 es.length) ⋆
      cell64 (fp + 16#64) permIdxs ⋆ cell64 (fp + 24#64) 0#64 ⋆ cell64 (fp + 32#64) 3#64 ⋆
      cell64 (fp + 40#64) 0#64 ⋆ cell64 (fp + 48#64) 0#64 ⋆ cell64 (fp + 56#64) 0#64 ⋆
      cell64 (fp + 64#64) 0#64 ⋆ cell64 (fp + 72#64) 0#64 ⋆ cell64 (fp + 80#64) 0#64 ⋆
      cell64 (fp + 88#64) 3#64 ⋆ array64 permIdxs (es.map (BitVec.ofNat 64))) ⋆ F) mF0 := by
    rw [hEsLen, ← hPsEq]; fperm hmF0
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hsp
  have hDomA : MemDom (fun k => inRange fp 96 k ∨ inRange permIdxs (8 * slen) k) ma := by
    obtain ⟨mA1, mA2, rfl, hdA, hCells, hArrP⟩ := sep_iff.mp
      (fperm% ha : ((cell64 fp 2#64 ⋆ cell64 (fp + 8#64) (BitVec.ofNat 64 es.length) ⋆
        cell64 (fp + 16#64) permIdxs ⋆ cell64 (fp + 24#64) 0#64 ⋆ cell64 (fp + 32#64) 3#64 ⋆
        cell64 (fp + 40#64) 0#64 ⋆ cell64 (fp + 48#64) 0#64 ⋆ cell64 (fp + 56#64) 0#64 ⋆
        cell64 (fp + 64#64) 0#64 ⋆ cell64 (fp + 72#64) 0#64 ⋆ cell64 (fp + 80#64) 0#64 ⋆
        cell64 (fp + 88#64) 3#64) ⋆ array64 permIdxs (es.map (BitVec.ofNat 64))) ma)
    have hRegF : region fp 96 mA1 := array64_to_region (by simp)
      (by dsimp only [array64, array]; fperm! hCells :
        array64 fp [2#64, BitVec.ofNat 64 es.length, permIdxs, 0#64, 3#64, 0#64,
          0#64, 0#64, 0#64, 0#64, 0#64, 3#64] mA1)
    have hRegP : region permIdxs (8 * slen) mA2 := by
      have hL : (es.map (BitVec.ofNat 64)).length = slen := by simp [hEsLen]
      rw [← hL]; exact array64_to_region (hL.symm ▸ Nat.le_of_lt hSlenLt) hArrP
    have h96 : (region fp 96 ⋆ region permIdxs (8 * slen)) (mA1.union mA2) :=
      sep_iff.mpr ⟨mA1, mA2, rfl, hdA, hRegF, hRegP⟩
    rw [region_eq_memDom (by decide), region_eq_memDom (Nat.le_of_lt hSlenLt)] at h96
    have hMrg := memDom_merge
      (fperm% h96 :
        (MemDom (inRange fp 96) ⋆ MemDom (inRange permIdxs (8 * slen)) ⋆ emp) (mA1.union mA2))
    fperm hMrg
  exact sep_iff.mpr ⟨ma, mb, rfl, hd, ⟨caField_init_mpoly_empty ha, hDomA⟩, hb⟩

private theorem ca_mpoly_from_exts_commit_retire {L : CaCtxLayout}
    {ctx sorted slenSlot fidxOut wOld extsPtr : BitVec 64}
    {st st' : PoolState} {ar ar' : ArenaState} {cs : CaCtxState}
    {es : List Nat} {ideal : List FmpzMpoly} {dF' : BitVec 64 → Prop}
    {inXs outXs' : List (BitVec 64)} {slen : Nat} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hctxWf : cs.Wf L) (hHasRoom : cs.fields.length < L.fieldCap)
    (hMaxBytesLt : 8 * cs.exts.length < 2 ^ 64)
    (hOutLen : outXs'.length = cs.exts.length) (hSlenLe : slen ≤ cs.exts.length)
    (hEsDef : es = (outXs'.take slen).map BitVec.toNat)
    (hCov : ∀ w ∈ inXs, ∃ k < slen, outXs'[k]? = some w)
    (hPolyB : CaPolyStep st st' (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)) ar')
    (hfWf : (CaFieldEntry.mpoly es ideal false 1 []).Wf cs.exts)
    (hm5 : (CaCtxCoreAt L ctx st' ar' cs 1 0 ⋆
      WithDom (CaFieldFullAt st' (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
        (.mpoly es ideal false 1 [])) dF' ⋆
      (array64 sorted outXs' ⋆ cell64 slenSlot (BitVec.ofNat 64 slen) ⋆
       MemDom ar.retired ⋆ cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R)) m5) :
    let cs' : CaCtxState := { cs with fields := cs.fields ++ [.mpoly es ideal false 1 []] }
    ∃ (arFin : ArenaState),
      storeOk m5 i64 (ctx + 56#64) ∧
      storeOk
        (storeMem m5 i64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length + 1#64)) i64 fidxOut ∧
      CaStep st st' ar arFin cs cs' ∧
      (∀ w ∈ inXs, w.toNat ∈ es) ∧
      (CaCtxFullAt L ctx st' arFin cs' ⋆
        cell64 fidxOut (BitVec.ofNat 64 cs.fields.length) ⋆ array64 extsPtr inXs ⋆ R)
        (storeMem (storeMem m5 i64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length + 1#64))
          i64 fidxOut (BitVec.ofNat 64 cs.fields.length)) := by
  dsimp only
  have hFl1 : BitVec.ofNat 64 cs.fields.length + 1#64 =
      BitVec.ofNat 64 (cs.fields.length + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]
  have hm5f := withDom_elim (fperm% hm5 : (WithDom (CaFieldFullAt st'
    (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) (.mpoly es ideal false 1 []))
    dF' ⋆ _) m5)
  obtain ⟨hokFL, hm6⟩ := caCtxCoreAt_10_commit_field hfWf (fun h => by cases h) (fperm% hm5f)
  obtain ⟨hokFO, hm7⟩ := store_cell64 (BitVec.ofNat 64 cs.fields.length)
    (fperm% hm6 : (cell64 fidxOut wOld ⋆ _)
      (storeMem m5 i64 (ctx + 56#64) (BitVec.ofNat 64 (cs.fields.length + 1))))
  let m7 := storeMem (storeMem m5 i64 (ctx + 56#64) (BitVec.ofNat 64 (cs.fields.length + 1)))
    i64 fidxOut (BitVec.ofNat 64 cs.fields.length)
  have hm7' : (cell64 fidxOut (BitVec.ofNat 64 cs.fields.length) ⋆
      (CaCtxFullAt L ctx st' ar' { cs with fields := cs.fields ++ [.mpoly es ideal false 1 []] } ⋆
       (array64 sorted outXs' ⋆ (cell64 slenSlot (BitVec.ofNat 64 slen) ⋆
        (MemDom ar.retired ⋆ (array64 extsPtr inXs ⋆ R)))))) m7 := hm7
  fsep_apply [cell64_to_region (a := slenSlot)] at hm7'
  have h2 := sep_mono (P' := region sorted (8 * cs.exts.length))
    (fun _ h => by
      rw [← hOutLen]; exact array64_to_region (hOutLen.symm ▸ Nat.le_of_lt hMaxBytesLt) h)
    (fperm% hm7' : (array64 sorted outXs' ⋆ _) m7)
  obtain ⟨FA7, hSp7, hRe7⟩ := caCtxFullAt_split_arena
    (fperm% h2 :
      (CaCtxFullAt L ctx st' ar' { cs with fields := cs.fields ++ [.mpoly es ideal false 1 []] } ⋆
        _) m7)
  have hAbs1 := arena_absorb_region (Nat.le_of_lt hMaxBytesLt)
    (fperm% hSp7 :
      (FlintArenaAt L.arenaPtr ar' ⋆ region sorted (8 * cs.exts.length) ⋆ _) m7)
  have hAbs2 := arena_absorb_region (by decide)
    (fperm% hAbs1 : (FlintArenaAt L.arenaPtr _ ⋆ region slenSlot 8 ⋆ _) m7)
  let arFin := ((ar'.retire (inRange sorted (8 * cs.exts.length))).retire
    (inRange slenSlot 8)).retire ar.retired
  have hAbs3 : (FlintArenaAt L.arenaPtr arFin ⋆ FA7 ⋆
      (cell64 fidxOut (BitVec.ofNat 64 cs.fields.length) ⋆ array64 extsPtr inXs ⋆ R)) m7 := by
    dsimp only [arFin]; unfold FlintArenaAt ArenaState.retire at hAbs2 ⊢
    have hmD := memDom_merge (fperm% hAbs2 : (MemDom _ ⋆ MemDom ar.retired ⋆ _) m7)
    fperm hmD
  have hArFinExt : ar.Extends arFin := by
    obtain ⟨hb1, hc1, ht1, _⟩ := hPolyB.2.2.2
    dsimp only [ArenaState.clearRetired, ArenaState.bump] at hb1 hc1 ht1
    exact ⟨hb1, hc1, Nat.le_trans (Nat.le_add_right _ _) ht1, fun _ hx => Or.inr hx⟩
  have ⟨_, hCsExt, hCQ, hLN⟩ := caCtxState_append_field hctxWf hHasRoom hfWf (fun h => by cases h)
  have hmFin := hRe7 arFin (cell64 fidxOut (BitVec.ofNat 64 cs.fields.length) ⋆
    array64 extsPtr inXs ⋆ R) m7 hAbs3
  have hCovEs : ∀ w ∈ inXs, w.toNat ∈ es := fun w hw => by
    obtain ⟨k, hk, hwk⟩ := hCov w hw
    have hkOut : k < outXs'.length := hOutLen.symm ▸ Nat.lt_of_lt_of_le hk hSlenLe
    rw [List.getElem?_eq_getElem hkOut] at hwk
    have hwEq := Option.some.inj hwk
    have hkTake : k < (outXs'.take slen).length := by
      rw [List.length_take, hOutLen, Nat.min_eq_left hSlenLe]; exact hk
    have hmem : outXs'[k]'hkOut ∈ outXs'.take slen := by
      rw [← List.getElem_take (xs := outXs') (j := slen) (i := k) (h := hkTake)]
      exact List.getElem_mem _
    rw [hEsDef]; exact List.mem_map.mpr ⟨outXs'[k]'hkOut, hmem, congrArg BitVec.toNat hwEq⟩
  refine ⟨arFin, hokFL, by rw [hFl1]; exact hokFO,
    ⟨hPolyB.1, hPolyB.2.1, hPolyB.2.2.1, hArFinExt, hCsExt, hCQ, hLN⟩, hCovEs,
    by rw [hFl1]; dsimp only [m7] at hmFin; fperm hmFin⟩

private theorem ca_mpoly_from_exts_init_bufs {L : CaCtxLayout} {ctx sorted slenSlot : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {FA F : Mem 64 → Prop} {m2 : Mem 64}
    (hMaxBytesLt : 8 * cs.exts.length < 2 ^ 64)
    (hReA : ∀ ar' R' m', (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ R') m' →
      (CaCtxFullAt L ctx st ar' cs ⋆ R') m')
    (hm2 : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump (8 * cs.exts.length + 8)) ⋆
      region slenSlot 8 ⋆ region sorted (8 * cs.exts.length) ⋆ MemDom ar.retired ⋆ FA ⋆ F) m2) :
    ∃ (ws0 : List (BitVec 64)) (wSl0 : BitVec 64), ws0.length = cs.exts.length ∧
      (CaCtxFullAt L ctx st (ar.clearRetired.bump (8 * cs.exts.length + 8)) cs ⋆
        array64 sorted ws0 ⋆ cell64 slenSlot wSl0 ⋆ MemDom ar.retired ⋆ F) m2 := by
  obtain ⟨mS, mR2, hEq2, hd2, hRegS, hR2⟩ := sep_iff.mp
    (fperm% hm2 : (region sorted (8 * cs.exts.length) ⋆ _) m2)
  obtain ⟨ws0, hws0Len, hArrS⟩ := region_to_array64C cs.exts.length sorted
    (Nat.le_of_lt hMaxBytesLt) hRegS
  have hm2a := sep_iff.mpr ⟨mS, mR2, hEq2, hd2, hArrS, hR2⟩
  obtain ⟨mSl, mR3, hEq3, hd3, hRegSl, hR3⟩ := sep_iff.mp
    (fperm% hm2a : (region slenSlot 8 ⋆ _) m2)
  obtain ⟨wSl0, hCellSl⟩ := region8_to_cell64 hRegSl
  have hm2b := sep_iff.mpr ⟨mSl, mR3, hEq3, hd3, hCellSl, hR3⟩
  have hm2C := hReA (ar.clearRetired.bump (8 * cs.exts.length + 8))
    (array64 sorted ws0 ⋆ cell64 slenSlot wSl0 ⋆ MemDom ar.retired ⋆ F) m2 (fperm% hm2b)
  exact ⟨ws0, wSl0, hws0Len, fperm% hm2C⟩

private theorem ca_mpoly_from_exts_init_perm {L : CaCtxLayout} {ctx permIdxs : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {slen : Nat} {FAP F : Mem 64 → Prop}
    {m4 : Mem 64} (hSlenBytesLt : 8 * slen < 2 ^ 64)
    (hReAP : ∀ ar' R' m', (FlintArenaAt L.arenaPtr ar' ⋆ FAP ⋆ R') m' →
      (CaCtxFullAt L ctx st ar' cs ⋆ R') m')
    (hm4 : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)) ⋆
      region permIdxs (8 * slen) ⋆ FAP ⋆ F) m4) :
    ∃ ps0 : List (BitVec 64), ps0.length = slen ∧
      (CaCtxFullAt L ctx st (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)) cs ⋆
        array64 permIdxs ps0 ⋆ F) m4 := by
  obtain ⟨mP, mR4, hEq4, hd4, hRegP, hR4⟩ := sep_iff.mp
    (fperm% hm4 : (region permIdxs (8 * slen) ⋆ _) m4)
  obtain ⟨ps0, hps0Len, hArrP0⟩ := region_to_array64C slen permIdxs
    (Nat.le_of_lt hSlenBytesLt) hRegP
  have hm4a := sep_iff.mpr ⟨mP, mR4, hEq4, hd4, hArrP0, hR4⟩
  have hm4C := hReAP (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen))
    (array64 permIdxs ps0 ⋆ F) m4 (fperm% hm4a)
  exact ⟨ps0, hps0Len, fperm% hm4C⟩

private theorem ca_mpoly_from_exts_alP {slen : Nat} (hSlenPos : 0 < slen)
    (hSlenBytesLt : 8 * slen < 2 ^ 64) :
    ((if (BitVec.ofNat 64 slen * (8 : BitVec 64)).toNat = 0 then 8
      else (BitVec.ofNat 64 slen * (8 : BitVec 64)).toNat) + 7) / 8 * 8 = 8 * slen := by
  have hSlenBV : BitVec.ofNat 64 slen * (8 : BitVec 64) = BitVec.ofNat 64 (8 * slen) := by
    rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  rw [hSlenBV, cfo_bv64_ofNat_lt hSlenBytesLt]
  have hnz : 8 * slen ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hSlenPos)
  simp only [hnz, ↓reduceIte]; exact cfo_mul8_align

private theorem ca_mpoly_from_exts_fail_ret_region {L : CaCtxLayout} {ctx ptr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {k : Nat} {FA F : Mem 64 → Prop}
    {m2 : Mem 64} (har : ar.Wf) (hk : k ≤ ar.cap - ar.top) (hk8 : k % 8 = 0)
    (hPtr : ptr = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hReA : ∀ ar' R' m', (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ R') m' →
      (CaCtxFullAt L ctx st ar' cs ⋆ R') m')
    (hm2 : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump k) ⋆ region ptr k ⋆
      MemDom ar.retired ⋆ FA ⋆ F) m2) :
    storeOk m2 i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st ar cs ⋆ F)
      (storeMem m2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨hok, hm3⟩ := arena_release_region (m := m2) har hk hk8
    (by rw [← hPtr]; fperm hm2)
  exact ⟨hok, hReA ar F _ (fperm% hm3)⟩

private theorem cfo_cap_add {cap top a b : Nat} (h1 : a ≤ cap - top)
    (h2 : b ≤ cap - (top + a)) : a + b ≤ cap - top := by
  rw [Nat.sub_add_eq] at h2
  have h := Nat.add_le_add_left h2 a; rwa [Nat.add_sub_of_le h1] at h

theorem ca_ctx_field_mpoly_from_exts_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hCollect : Γ.Has "ca_collect_exts_desc" caCollectExtsDescFullSpec)
    (hBuildAlg : Γ.Has "ca_field_build_ideal_algebraic" caFieldBuildIdealAlgebraicFullSpec) :
    ∀ xs m Q X, caCtxFieldMpolyFromExtsFullSpec xs m Q X →
      Func.wp Γ ca_ctx_field_mpoly_from_exts.body xs m Q X := by
  rintro ⟨ctx, fidxOut, extsPtr, len, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, wOld, inXs, R,
    hst, har, hInLen, hInBnd, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  dsimp only [Func.wp, ca_ctx_field_mpoly_from_exts, ca_ctx_field_mpoly_from_exts_body]
  fsteps_straight; fbranch hLenZ hLenNz
  · obtain ⟨hok, hm1⟩ := store_cell64 0#64 (fperm% hm : (cell64 fidxOut wOld ⋆ _) m)
    have hInNil : inXs = [] := List.eq_nil_of_length_eq_zero (by rw [hInLen, hLenZ]; rfl)
    fsteps_straight; refine wp_st_imm hok ?_; fsteps_straight
    exact (hQ 1#64 st ar cs 0 _ (Or.inr rfl) (CaStep.refl cs hst har) rfl).1 rfl
      ⟨.qq, hctxWf.2.2.2.2.1, rfl, fun w hw => by rw [hInNil] at hw; cases hw⟩
      (fperm% hm1)
  · have hLenPos : 0 < inXs.length := by
      rw [hInLen]; exact Nat.pos_of_ne_zero (fun h => hLenNz (BitVec.eq_of_toNat_eq h))
    obtain ⟨hMaxPos, hMaxLt24, hMaxBytesLt, hAl1, FA, hldPoly, hldArena, hldExtLen, hldTop, hReA,
      hmEnter⟩ := ca_mpoly_from_exts_enter_setup hctxWf hInBnd hLenPos hm
    fsteps_straight; refine wp_ld hldPoly ?_; fsteps_straight; refine wp_ld hldArena ?_
    fsteps_straight; refine wp_ld hldExtLen ?_; fsteps_straight; refine wp_ld hldTop ?_
    fsteps_straight
    -- Alloc 1: sorted = arena_alloc(arena, max_n * 8)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    have hwfC : ar.clearRetired.Wf := ArenaState.Wf.clearRetired har
    refine ⟨ar.clearRetired, MemDom ar.retired ⋆ FA ⋆ cell64 fidxOut wOld ⋆
      array64 extsPtr inXs ⋆ R, hwfC, fperm% hmEnter, ?_⟩
    dsimp only
    rintro sorted m1 (⟨rfl, hm1⟩ | ⟨hSPtr, hSNe, hCap1, har1, _, hm1⟩)
    · -- sorted == 0: alloc slen_slot, then arena->top = saved_top; return 0
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, MemDom ar.retired ⋆ FA ⋆ cell64 fidxOut wOld ⋆
        array64 extsPtr inXs ⋆ R, hwfC, fperm% hm1, ?_⟩
      dsimp only
      rintro slenSlot m2 (⟨rfl, hm2⟩ | ⟨hSlPtr, _, hCap2, har2, _, hm2⟩)
      · refine wp_join_group (fun _ mr => m2 = mr)
          (fun _ _ mr hEq => by
            subst hEq
            obtain ⟨hok, hm3⟩ := arena_release_zero (m := m2) har
              (fperm% hm2 : (FlintArenaAt L.arenaPtr ar.clearRetired ⋆
                MemDom ar.retired ⋆ (FA ⋆ cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R)) m2)
            have hm3C := hReA ar (cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R)
              (storeMem m2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top))
              (fperm% hm3)
            exact wp_ret_store_off hok
              ((hQ 0#64 st ar cs 0 _ (Or.inl rfl) (CaStep.refl cs hst har) rfl).2 rfl
                (ArenaState.Conserves.refl ar (fun _ => False)) rfl (fperm% hm3C)))
          (fun _ hJErr => by fguard; fsteps_straight; exact hJErr () m2 rfl)
      · have hAl8 : ((if (8 : BitVec 64).toNat = 0 then 8 else (8 : BitVec 64).toNat) + 7) / 8 * 8 =
          8 := by
          decide
        change _ ≤ _ at hCap2
        rw [hAl8] at hCap2 har2 hm2
        dsimp only [ArenaState.clearRetired] at hCap2 hSlPtr
        refine wp_join_group (fun _ mr => m2 = mr)
          (fun _ _ mr hEq => by
            subst hEq
            obtain ⟨hok, hm3C⟩ := ca_mpoly_from_exts_fail_ret_region (m2 := m2) (FA := FA) har hCap2
              rfl hSlPtr hReA (fperm% hm2)
            exact wp_ret_store_off hok
              ((hQ 0#64 st ar cs 0 _ (Or.inl rfl) (CaStep.refl cs hst har) rfl).2 rfl
                (ArenaState.Conserves.refl ar (fun _ => False)) rfl (fperm% hm3C)))
          (fun _ hJErr => by fguard; fsteps_straight; exact hJErr () m2 rfl)
    · -- sorted != 0: alloc slen_slot (8 bytes)
      change _ ≤ _ at hCap1
      rw [hAl1] at hCap1 har1 hm1
      dsimp only [ArenaState.clearRetired] at hCap1 hSPtr
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired.bump (8 * cs.exts.length),
        region sorted (8 * cs.exts.length) ⋆ MemDom ar.retired ⋆ FA ⋆
        cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R, har1, fperm% hm1, ?_⟩
      dsimp only
      rintro slenSlot m2 (⟨rfl, hm2⟩ | ⟨hSlPtr, hSlNe, hCap2, har2, _, hm2⟩)
      · -- slen_slot == 0: release sorted and return 0
        refine wp_join_group (fun _ mr => m2 = mr)
          (fun _ _ mr hEq => by
            subst hEq
            obtain ⟨hok, hm3C⟩ := ca_mpoly_from_exts_fail_ret_region (m2 := m2) (FA := FA) har hCap1
              (Nat.mul_mod_right 8 _) hSPtr hReA (fperm% hm2)
            exact wp_ret_store_off hok
              ((hQ 0#64 st ar cs 0 _ (Or.inl rfl) (CaStep.refl cs hst har) rfl).2 rfl
                (ArenaState.Conserves.refl ar (fun _ => False)) rfl (fperm% hm3C)))
          (fun _ hJErr => by fguard; fguard; fsteps_straight; exact hJErr () m2 rfl)
      · -- Both sorted & slen_slot allocated!
        have hAl8 : ((if (8 : BitVec 64).toNat = 0 then 8 else (8 : BitVec 64).toNat) + 7) / 8 * 8 =
          8 := by decide
        change _ ≤ _ at hCap2
        rw [hAl8] at hCap2 har2 hm2
        refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
        fguard; fguard; fsteps_straight
        have hCap12 : 8 * cs.exts.length + 8 ≤ ar.cap - ar.top := cfo_cap_add hCap1 hCap2
        have hAr12Eq : (ar.clearRetired.bump (8 * cs.exts.length)).bump 8 =
            ar.clearRetired.bump (8 * cs.exts.length + 8) := by
          simp [ArenaState.bump, Nat.add_assoc]
        rw [hAr12Eq] at har2 hm2
        have hSlPtr0 : slenSlot = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * cs.exts.length) := by
          rw [hSlPtr]; dsimp only [ArenaState.bump, ArenaState.clearRetired]
        have hRel0 := fun ws wSl R' ml =>
          @ca_mpoly_from_exts_rel0 L ctx sorted slenSlot st ar cs ws wSl R' ml har hMaxLt24 hCap12
            hSPtr hSlPtr0
        obtain ⟨ws0, wSl0, hws0Len, hm2C⟩ := ca_mpoly_from_exts_init_bufs (m2 := m2) (FA := FA)
          hMaxBytesLt hReA (fperm% hm2)
        -- Call ca_collect_exts_desc(ctx, sorted, slen_slot, ext_idxs, len, max_n)
        have hMaxNat : (BitVec.ofNat 64 cs.exts.length).toNat = cs.exts.length :=
          cfo_bv64_ofNat_lt (Nat.lt_trans hMaxLt24 (by decide))
        refine wp_call_spec hCollect ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar.clearRetired.bump (8 * cs.exts.length + 8), cs, inXs, ws0, wSl0,
          MemDom ar.retired ⋆ cell64 fidxOut wOld ⋆ R, hst, har2, hInLen,
          by rw [hMaxNat]; exact hws0Len, hInBnd, fperm% hm2C,
          fun rcC outXs' slen m3 _ hOutLen => ⟨fun _ hSlenLe hBnd hCov hDesc hm3 => ?_,
            fun _ hm3 => ?_⟩⟩
        · -- ca_collect_exts_desc succeeded!
          rw [hMaxNat] at hOutLen hSlenLe
          fguard; fsteps_straight
          have hldSlen : loadVal m3 i64 slenSlot = some (BitVec.ofNat 64 slen) :=
            loadVal_cell64 (fperm% hm3)
          have hSlenPos : 0 < slen := by
            obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil inXs (List.ne_nil_of_length_pos hLenPos)
            obtain ⟨k0, hk0, _⟩ := hCov w0 hw0; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hk0
          have hSlenLt24 : slen < 2 ^ 24 := Nat.lt_of_le_of_lt hSlenLe hMaxLt24
          have hSlenLt64 : slen < 2 ^ 64 := Nat.lt_trans hSlenLt24 (by decide)
          have hSlenNat : (BitVec.ofNat 64 slen).toNat = slen := cfo_bv64_ofNat_lt hSlenLt64
          have hFCapLt64 : L.fieldCap < 2 ^ 64 :=
            Nat.lt_trans hctxWf.1.2.2.2.2.2.2.1 (by decide)
          have hFLenLt64 : cs.fields.length < 2 ^ 64 :=
            Nat.lt_of_le_of_lt hctxWf.2.2.1 hFCapLt64
          have hFLenNat : (BitVec.ofNat 64 cs.fields.length).toNat = cs.fields.length :=
            cfo_bv64_ofNat_lt hFLenLt64
          have hFCapNat : (BitVec.ofNat 64 L.fieldCap).toNat = L.fieldCap :=
            cfo_bv64_ofNat_lt hFCapLt64
          refine wp_ld hldSlen ?_; fsteps_straight
          -- Dedup scan loop: while (i < ctx->field_len)
          fwhile_vars (μ := fun iv => cs.fields.length - iv.toNat)
            (inv := fun iv ml => m3 = ml ∧ iv.toNat ≤ cs.fields.length)
          · rintro ⟨rfl, hiLe⟩
            have hldFLen := caCtxFullAt_load_fieldLen (m := m3) (fperm% hm3)
            fsteps_straight; refine wp_ld hldFLen ?_; fsteps_straight; fbranch hilt hige
            · rw [hFLenNat] at hilt
              have hi1 : (iv + 1#64).toNat = iv.toNat + 1 :=
                cfo_bv64_add1 (Nat.lt_of_le_of_lt hilt hFLenLt64)
              have hldFields := caCtxFullAt_load_fields (m := m3) (fperm% hm3)
              have hFAddr : L.fieldsPtr + iv * 96#64 = L.fieldsPtr +
                BitVec.ofNat 64 (96 * iv.toNat) := by
                rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, bv64_ofNat_toNat_eq, BitVec.mul_comm]
              fsteps_straight; refine wp_ld hldFields ?_; fsteps_straight
              refine wp_join_group (fun _ ml => m3 = ml)
                (fun _ _ ml hEq => by
                  subst hEq; fsteps_straight
                  exact hBack (iv + 1#64) m3
                    (hi1 ▸ Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _)) ⟨rfl, hi1 ▸ hilt⟩)
                (fun _ hNextI => ?_)
              let fi := cs.fields[iv.toNat]'hilt
              have hfiEq : cs.fields[iv.toNat]? = some fi := List.getElem?_eq_getElem hilt
              have hldKind : loadVal m3 i64 (L.fieldsPtr + iv * 96#64) = some (caFieldKindBv fi) :=
                by rw [hFAddr]; exact caCtxFullAt_load_field_kind (m := m3) hilt (fperm% hm3)
              fsteps_straight; refine wp_ld hldKind ?_; fsteps_straight
              cases hfi : fi with
              | qq | nf _ _ =>
                fbranch hbad _h; · dsimp only [caFieldKindBv] at hbad; cases hbad
                fsteps_straight; exact hNextI () m3 rfl
              | mpoly es id ivF sc vp =>
                dsimp only [caFieldKindBv]; fguard; fsteps_straight
                have hldVieta : loadVal m3 i64 (L.fieldsPtr + iv * 96#64 + 80#64) =
                    some (if ivF then 1#64 else 0#64) := by
                  rw [hFAddr]
                  have h :=
                    caCtxFullAt_load_field_isVieta (m := m3) (by simpa [fi, hfi] using hfiEq)
                    (fperm% hm3)
                  cases ivF <;> exact h
                refine wp_ld hldVieta ?_; fsteps_straight
                cases ivF with
                | true => fguard; fsteps_straight; exact hNextI () m3 rfl
                | false =>
                  fguard; fsteps_straight
                  have hldLen : loadVal m3 i64 (L.fieldsPtr + iv * 96#64 + 8#64) =
                      some (BitVec.ofNat 64 es.length) := by
                    rw [hFAddr]
                    exact caCtxFullAt_load_field_len_ops (m := m3)
                      (by simpa [fi, hfi] using hfiEq) (fperm% hm3)
                  refine wp_ld hldLen ?_; fsteps_straight; fbranch hLenEq hLenNe
                  · have hEsLen : es.length = slen := by
                      have hEsLt : es.length < 2 ^ 24 := by
                        have hfw := hctxWf.2.2.2.2.2.2.1 _ (List.getElem_mem hilt)
                        rw [show (cs.fields[iv.toNat]'hilt) = .mpoly es id false sc vp from hfi]
                          at hfw
                        exact hfw.2.2.1
                      have h1 := congrArg BitVec.toNat hLenEq
                      rwa [cfo_bv64_ofNat_lt (Nat.lt_trans hEsLt (by decide)), hSlenNat] at h1
                    -- Inner equality loop: while (k < slen)
                    refine wp_join_group
                      (fun (eqv, _kv, ()) ml => m3 = ml ∧
                        (eqv ≠ 0#64 → ∀ (k : Nat) (hk : k < slen),
                          BitVec.ofNat 64 (es[k]'(hEsLen.symm ▸ hk)) =
                            outXs'[k]'(hOutLen.symm ▸ Nat.lt_of_lt_of_le hk hSlenLe)))
                      (fun _ (eqv, _kv, ()) ml ⟨hEqM, hAllEq⟩ => by
                        subst hEqM; fsteps_straight; fbranch hEqNz hEqZ
                        · -- Match found! arena->top = saved_top; *fidx_out = i; return 1
                          obtain ⟨hokA, hmRel⟩ := hRel0 outXs' (BitVec.ofNat 64 slen)
                            (cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R) m3 hOutLen
                            (fperm% hm3)
                          obtain ⟨hokF, hmFin⟩ := store_cell64 iv
                            (fperm% hmRel : (cell64 fidxOut wOld ⋆ _)
                              (storeMem m3 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
                          fsteps_straight; refine wp_st hokA ?_; fsteps_straight
                          refine wp_st hokF ?_; fsteps_straight
                          obtain ⟨hSc1, hCovF⟩ := ca_mpoly_from_exts_match_cov hctxWf hilt hfi
                            hEsLen hOutLen hSlenLe hCov (hAllEq hEqNz)
                          have hmFin' : (CaCtxFullAt L ctx st ar cs ⋆
                              cell64 fidxOut (BitVec.ofNat 64 iv.toNat) ⋆
                              array64 extsPtr inXs ⋆ R)
                              (storeMem (storeMem m3 i64 (L.arenaPtr + 8#64)
                                (BitVec.ofNat 64 ar.top)) i64 fidxOut iv) := by
                            rw [bv64_ofNat_toNat_eq]; fperm hmFin
                          exact (hQ 1#64 st ar cs iv.toNat _ (Or.inr rfl)
                            (CaStep.refl cs hst har) rfl).1 rfl
                            ⟨.mpoly es id false sc vp, by simpa [fi, hfi] using hfiEq,
                             by simp [CaFieldEntry.scale], hCovF⟩ hmFin'
                        · fsteps_straight; exact hNextI () m3 rfl)
                      (fun _ hDoneEq => ?_)
                    fwhile_vars (μ := fun kv => slen - kv.toNat)
                      (inv := fun kv mk => m3 = mk ∧ ∃ (hkLe : kv.toNat ≤ slen),
                        ∀ (k : Nat) (hk : k < kv.toNat),
                          BitVec.ofNat 64 (es[k]'(hEsLen.symm ▸ Nat.lt_of_lt_of_le hk hkLe)) =
                            outXs'[k]'(hOutLen.symm ▸
                              Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk hkLe) hSlenLe))
                    · rintro ⟨rfl, hkLe, hPrevEq⟩
                      fsteps_straight; fbranch hklt hkge
                      · rw [hSlenNat] at hklt
                        have hk1 : (kv + 1#64).toNat = kv.toNat + 1 :=
                          cfo_bv64_add1 (Nat.lt_of_le_of_lt hklt hSlenLt64)
                        obtain ⟨ePtr, hldEPtr, _, hldEIdx⟩ :=
                          caCtxFullAt_load_field_extIdx_ops (m := m3)
                            (by simpa [fi, hfi] using hfiEq) (fperm% hm3)
                        have hltE : kv.toNat < es.length := hEsLen.symm ▸ hklt
                        have hltOut : kv.toNat < outXs'.length :=
                          hOutLen.symm ▸ Nat.lt_of_lt_of_le hklt hSlenLe
                        have hldFk : loadVal m3 i64 (ePtr + kv * 8#64) =
                            some (BitVec.ofNat 64 (es[kv.toNat]'hltE)) := by
                          simpa [bv64_ofNat_toNat_eq, CaFieldEntry.extIdxs] using
                            hldEIdx kv.toNat hltE
                        have hldSk : loadVal m3 i64 (sorted + kv * 8#64) =
                            some (outXs'[kv.toNat]'hltOut) := by
                          simpa [bv64_ofNat_toNat_eq] using
                            array64_load_idxC outXs' sorted _ m3 (fperm% hm3) kv.toNat hltOut
                        fsteps_straight; refine wp_ld (by simpa [hFAddr] using hldEPtr) ?_
                        fsteps_straight; refine wp_ld hldFk ?_; fsteps_straight
                        refine wp_ld hldSk ?_; fsteps_straight; fbranch hNeK hEqK
                        · fsteps_straight
                          exact hDoneEq (0#64, kv, ()) m3 ⟨rfl, fun h => absurd rfl h⟩
                        · fsteps_straight
                          refine hBack (kv + 1#64) m3
                            (hk1 ▸ Nat.sub_lt_sub_left hklt (Nat.lt_succ_self _))
                            ⟨rfl, hk1 ▸ hklt, fun k hk => ?_⟩
                          rw [hk1] at hk
                          by_cases hkk : k = kv.toNat
                          · subst hkk; exact hEqK
                          · exact hPrevEq k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkk)
                      · rw [hSlenNat] at hkge; fsteps_straight
                        exact hDoneEq (1#64, kv, ()) m3
                          ⟨rfl, fun _ k hk => hPrevEq k (Nat.lt_of_lt_of_le hk hkge)⟩
                    · fsteps_straight; exact hJ 0#64 m3
                        ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
                  · fsteps_straight; exact hNextI () m3 rfl
            · -- Not found in existing fields! Check field_len >= field_cap
              rw [hFLenNat] at hige
              have hldFLen2 := caCtxFullAt_load_fieldLen (m := m3) (fperm% hm3)
              have hldFCap := caCtxFullAt_load_fieldCap (m := m3) (fperm% hm3)
              fsteps_straight; refine wp_ld hldFLen2 ?_; fsteps_straight
              refine wp_ld hldFCap ?_; fsteps_straight; fbranch hFull hHasRoom
              · obtain ⟨hokA, hmRel⟩ := hRel0 outXs' (BitVec.ofNat 64 slen)
                  (cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R) m3 hOutLen
                  (fperm% hm3)
                exact wp_ret_store_off hokA
                  ((hQ 0#64 st ar cs 0 _ (Or.inl rfl) (CaStep.refl cs hst har) rfl).2 rfl
                    (ArenaState.Conserves.refl ar (fun _ => False)) rfl (fperm% hmRel))
              · rw [hFLenNat, hFCapNat] at hHasRoom
                have hSlenBytesLt : 8 * slen < 2 ^ 64 := cfo_mul8_lt64 hSlenLt24
                have hAlP := ca_mpoly_from_exts_alP hSlenPos hSlenBytesLt
                obtain ⟨FAP, hSpAP, hReAP⟩ := caCtxFullAt_split_arena (fperm% hm3 :
                  (CaCtxFullAt L ctx st (ar.clearRetired.bump (8 * cs.exts.length + 8)) cs ⋆ _) m3)
                refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2, Val]
                refine ⟨ar.clearRetired.bump (8 * cs.exts.length + 8),
                  FAP ⋆ array64 sorted outXs' ⋆ cell64 slenSlot (BitVec.ofNat 64 slen) ⋆
                  MemDom ar.retired ⋆ cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R,
                  har2, fperm% hSpAP, ?_⟩
                dsimp only
                rintro permIdxs m4 (⟨rfl, hm4⟩ | ⟨hPPtr, hPNe, hCapP, harP, _, hm4⟩)
                · -- perm_idxs == 0: release sorted+slenSlot and return 0
                  fguard
                  have hm4C := hReAP (ar.clearRetired.bump (8 * cs.exts.length + 8))
                    (array64 sorted outXs' ⋆ cell64 slenSlot (BitVec.ofNat 64 slen) ⋆
                     MemDom ar.retired ⋆ cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R)
                    m4 (fperm% hm4)
                  obtain ⟨hokA, hmRel⟩ := hRel0 outXs' (BitVec.ofNat 64 slen)
                    (cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R) m4 hOutLen (fperm% hm4C)
                  exact wp_ret_store_off hokA
                    ((hQ 0#64 st ar cs 0 _ (Or.inl rfl) (CaStep.refl cs hst har) rfl).2 rfl
                      (ArenaState.Conserves.refl ar (fun _ => False)) rfl (fperm% hmRel))
                · -- perm_idxs != 0! Copy sorted[0..slen) into perm_idxs[0..slen)
                  change _ ≤ _ at hCapP
                  rw [hAlP] at hCapP harP hm4
                  fguard; fsteps_straight
                  have hArPEq : (ar.clearRetired.bump (8 * cs.exts.length + 8)).bump (8 * slen) =
                      ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen) := by
                    simp [ArenaState.bump, Nat.add_assoc]
                  rw [hArPEq] at harP hm4
                  obtain ⟨ps0, hps0Len, hm4C⟩ := ca_mpoly_from_exts_init_perm (m4 := m4)
                    (FAP := FAP) hSlenBytesLt hReAP (fperm% hm4)
                  -- Copy loop: while (i < slen) perm_idxs[i] = sorted[i]
                  fwhile_vars (μ := fun iv => slen - iv.toNat)
                    (inv := fun iv ml => ∃ (ps : List (BitVec 64)) (hpsLen : ps.length = slen)
                      (hiLe : iv.toNat ≤ slen),
                      (∀ (k : Nat) (hk : k < iv.toNat),
                        ps[k]'(hpsLen.symm ▸ Nat.lt_of_lt_of_le hk hiLe) =
                          outXs'[k]'(hOutLen.symm ▸
                            Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk hiLe) hSlenLe)) ∧
                      (CaCtxFullAt L ctx st
                        (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)) cs ⋆
                       array64 permIdxs ps ⋆ array64 sorted outXs' ⋆
                       cell64 slenSlot (BitVec.ofNat 64 slen) ⋆ MemDom ar.retired ⋆
                       cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R) ml)
                  · rintro ⟨ps, hpsLen, hiLe, hPrevP, hml⟩
                    fsteps_straight; fbranch hilt hige
                    · rw [hSlenNat] at hilt
                      have hi1 : (iv + 1#64).toNat = iv.toNat + 1 :=
                        cfo_bv64_add1 (Nat.lt_of_le_of_lt hilt hSlenLt64)
                      have hltOut : iv.toNat < outXs'.length :=
                        hOutLen.symm ▸ Nat.lt_of_lt_of_le hilt hSlenLe
                      have hldSi : loadVal ml i64 (sorted + iv * 8#64) =
                          some (outXs'[iv.toNat]'hltOut) := by
                        simpa [bv64_ofNat_toNat_eq] using
                          array64_load_idxC outXs' sorted _ ml (fperm% hml) iv.toNat hltOut
                      obtain ⟨hok, hml'⟩ := array64_store_idxC ps permIdxs _ ml
                        (fperm% hml) iv.toNat (hpsLen.symm ▸ hilt) (outXs'[iv.toNat]'hltOut)
                      rw [bv64_ofNat_toNat_eq] at hok hml'
                      fsteps_straight; refine wp_ld hldSi ?_; fsteps_straight
                      refine wp_st hok ?_; fsteps_straight
                      refine hBack (iv + 1#64) _
                        (hi1 ▸ Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
                        ⟨ps.set iv.toNat (outXs'[iv.toNat]'hltOut),
                         by simp [hpsLen], hi1 ▸ hilt, fun k hk => ?_, fperm% hml'⟩
                      rw [hi1] at hk
                      by_cases hki : k = iv.toNat
                      · subst hki; rw [List.getElem_set_self]
                      · rw [List.getElem_set_ne (Ne.symm hki)]
                        exact hPrevP k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hki)
                    -- Copy complete! Initialize f = &ctx->fields[fidx], call build_ideal_algebraic
                    · rw [hSlenNat] at hige
                      let es : List Nat := (outXs'.take slen).map BitVec.toNat
                      obtain ⟨hEsLen, hPsEq, hEsBnd, hEsNodup⟩ :=
                        ca_mpoly_from_exts_es_props hOutLen hSlenLe hpsLen
                          (fun k hk => hPrevP k (Nat.lt_of_lt_of_le hk hige)) hBnd hDesc
                      have hldFLen3 := caCtxFullAt_load_fieldLen (m := ml) (fperm% hml)
                      have hldFields3 := caCtxFullAt_load_fields (m := ml) (fperm% hml)
                      have hFSlot := caCtxFullAt_split_field_slot hHasRoom
                        (fperm% hml :
                          (CaCtxFullAt L ctx st
                            (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)) cs ⋆ _) ml)
                      have hFpAddr : L.fieldsPtr + BitVec.ofNat 64 cs.fields.length *
                        (96 : BitVec 64) =
                          L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length) := by
                        rw [show (96 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
                            ← BitVec.ofNat_mul, Nat.mul_comm]
                      obtain
                        ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, hmInit⟩ :=
                        region96_init_mpoly_cells (permPtr := permIdxs)
                          (slen := BitVec.ofNat 64 slen)
                          (fperm% hFSlot :
                            (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆ _)
                              ml)
                      fsteps_straight; refine wp_ld hldFLen3 ?_; fsteps_straight
                      refine wp_ld hldFields3 ?_; fsteps_straight; rw [hFpAddr]
                      refine wp_st_imm ok0 ?_; fsteps_straight; refine wp_st ok1 ?_; fsteps_straight
                      refine wp_st ok2 ?_; fsteps_straight; refine wp_st_imm ok3 ?_; fsteps_straight
                      refine wp_st_imm ok4 ?_; fsteps_straight; refine wp_st_imm ok5 ?_
                      fsteps_straight; refine wp_st_imm ok6 ?_; fsteps_straight
                      refine wp_st_imm ok7 ?_; fsteps_straight; refine wp_st_imm ok8 ?_
                      fsteps_straight; refine wp_st_imm ok9 ?_; fsteps_straight
                      refine wp_st_imm ok10 ?_; fsteps_straight; refine wp_st_imm ok11 ?_
                      fsteps_straight
                      have hWithF12 := ca_mpoly_from_exts_pack_withDom
                        (fp := L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
                        (permIdxs := permIdxs) (st := st) (mF0 := _)
                        (F := CaCtxCoreAt L ctx st
                          (ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen)) cs 1 0 ⋆
                          array64 sorted outXs' ⋆ cell64 slenSlot (BitVec.ofNat 64 slen) ⋆
                          MemDom ar.retired ⋆ cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R)
                        hEsLen hPsEq hSlenBytesLt (fperm% hmInit)
                      -- Call ca_field_build_ideal_algebraic(ctx, f)
                      refine wp_call_spec hBuildAlg ?_; dsimp only [vals, Arg.val]
                      refine ⟨L, st, ar.clearRetired.bump (8 * cs.exts.length + 8 + 8 * slen),
                        cs, es, _,
                        array64 sorted outXs' ⋆ cell64 slenSlot (BitVec.ofNat 64 slen) ⋆
                        MemDom ar.retired ⋆ cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R,
                        hst, harP, hEsBnd, hEsLen.symm ▸ hSlenPos, hEsLen.symm ▸ hSlenLt24,
                        hEsNodup, fperm% hWithF12,
                        fun rcB st' ar' dF' ideal m5 _ hPolyB hConsB =>
                          ⟨fun _ hfWf hm5 => ?_, fun _ hm5 => ?_⟩⟩
                      -- build_ideal_algebraic succeeded!
                      · fguard; fsteps_straight
                        obtain ⟨arFin, hokFL, hokFO, hStepFin, hCovEs, hmFin⟩ :=
                          ca_mpoly_from_exts_commit_retire (m5 := m5) hctxWf hHasRoom hMaxBytesLt
                            hOutLen hSlenLe rfl hCov hPolyB hfWf (fperm% hm5)
                        refine wp_st hokFL ?_; fsteps_straight; refine wp_st hokFO ?_
                        fsteps_straight; exact (hQ 1#64 st' arFin
                          { cs with fields := cs.fields ++ [.mpoly es ideal false 1 []] }
                          cs.fields.length _ (Or.inr rfl) hStepFin rfl).1
                          rfl ⟨.mpoly es ideal false 1 [], by simp, rfl, hCovEs⟩ hmFin
                      -- build_ideal_algebraic returned 0
                      · fguard; fsteps_straight
                        have hCapAll : 8 * cs.exts.length + 8 + 8 * slen ≤ ar.cap - ar.top :=
                          cfo_cap_add hCap12 hCapP
                        have hSlPtr' : slenSlot = ar.bufPtr +
                          BitVec.ofNat 64 (ar.top + 8 * cs.exts.length) := by
                          rw [hSlPtr]; dsimp only [ArenaState.clearRetired, ArenaState.bump]
                        have hPPtr' : permIdxs = ar.bufPtr +
                          BitVec.ofNat 64 (ar.top + (8 * cs.exts.length + 8)) := by
                          rw [hPPtr]; dsimp only [ArenaState.clearRetired, ArenaState.bump]
                        obtain ⟨hArFinWf, hArFinExt, hConsFin, hmFin⟩ :=
                          ca_mpoly_from_exts_cancel_conserves (ml := ml) (m5 := m5)
                            har hPolyB.2.2.1 hPolyB.2.2.2
                            hCapAll hSPtr hSlPtr' hPPtr' hOutLen hpsLen hConsB
                            (fperm% hFSlot) (fperm% hm5)
                        exact (hQ 0#64 st' _ cs 0 m5 (Or.inl rfl)
                          ⟨hPolyB.1, hPolyB.2.1, hArFinWf, hArFinExt,
                           CaCtxState.Extends.refl cs, id, id⟩ rfl).2 rfl hConsFin rfl
                          (fperm% hmFin)
                  · fsteps_straight; exact hJ 0#64 m4 ⟨ps0, hps0Len, Nat.zero_le _,
                      fun _ h => absurd h (Nat.not_lt_zero _), fperm% hm4C⟩
          · fsteps_straight; exact hJ 0#64 m3 ⟨rfl, Nat.zero_le _⟩
        · -- ca_collect_exts_desc returned 0
          rw [hMaxNat] at hOutLen
          fguard
          obtain ⟨hokA, hmRel⟩ := hRel0 outXs' wSl0
            (cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R) m3 hOutLen (fperm% hm3)
          exact wp_ret_store_off hokA
            ((hQ 0#64 st ar cs 0 _ (Or.inl rfl) (CaStep.refl cs hst har) rfl).2 rfl
              (ArenaState.Conserves.refl ar (fun _ => False)) rfl (fperm% hmRel))

#assert_std3 ca_ctx_field_mpoly_from_exts_wp

end

end LeanQbe.T.Examples.Flint.Proofs
