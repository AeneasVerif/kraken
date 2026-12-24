/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-!
# FrameCalc Binary Branch & Variable Registration Helpers (`Proofs.Definition.FcExtractBin`)
Witness-free `FC.Head` WP proofs for `tarjan_mark`/`wsort` variable registration and the binary
occurrence branch (`PW_BIN_FLAG`) of `kissat_def_kitten_extract_and_solve`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. C0 Expression Abbreviations -/

public noncomputable abbrev fcTmkRegExpr (hp expPtr tmkPtr : BitVec 64)
    (mv_s nv lv : BitVec 32) (abort_in : Bool)
    (K_abort : Expr Val Cont [i64])
    (K_ok : Cont [i32, Ty.bool]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv, ())) fun p_20 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_20.fst, Arg.imm 4, ())) fun p_21 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p_21.fst, ())) fun p_22 =>
  Expr.load i32 (Arg.var p_22.fst) fun ld =>
  Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p_23 =>
  Expr.jnz (Arg.var p_23.fst)
    (Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl) (Arg.var nv, Arg.var mv_s, ())) fun p_24 =>
    Expr.jnz (Arg.var p_24.fst) K_abort
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var nv, ())) fun p_25 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun p_26 =>
      Expr.load i64 (Arg.var p_26.fst) fun ld_1 =>
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_27 =>
      Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var ld_1, Arg.var p_27.fst, ())) fun p_28 =>
      Expr.let_ (Op.mk (OpCode.cmp .uge i64 .bool rfl) (Arg.var p_25.fst, Arg.var p_28.fst, ()))
        fun p_29 =>
      Expr.jnz (Arg.var p_29.fst) K_abort
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var nv, ())) fun p_30 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_30.fst, Arg.imm 4, ())) fun p_31 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var expPtr, Arg.var p_31.fst, ())) fun p_32 =>
        Expr.store (t := i32) (Arg.var lv) (Arg.var p_32.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nv, Arg.imm 1, ())) fun p_33 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv, ())) fun p_34 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_34.fst, Arg.imm 4, ())) fun p_35 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p_35.fst, ())) fun p_36 =>
          Expr.store (t := i32) (Arg.var p_33.fst) (Arg.var p_36.fst)
            (Expr.jump K_ok (Arg.var p_33.fst, Arg.var abort_in, ()))))))
    (Expr.jump K_ok (Arg.var nv, Arg.var abort_in, ()))

public noncomputable abbrev fcBinEmitExpr (tmkPtr scrPtr : BitVec 64)
    (mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32)
    (nc alen n_units triv_unit eid j1 v708 v920 nv' : BitVec 32) (ab' : Bool)
    (K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32])
    (K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl) (Arg.var nc, Arg.var mv2, ())) fun p_20 =>
  Expr.jnz (Arg.var p_20.fst)
    (Expr.jump K284 (Arg.var nv', Arg.var nc, Arg.var alen, Arg.var n_units,
      Arg.var triv_unit, Arg.imm true, Arg.var j1, ()))
    (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var alen, Arg.imm 1, ())) fun p_21 =>
    Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl) (Arg.var p_21.fst, Arg.var acap_s, ()))
      fun p_22 =>
    Expr.jnz (Arg.var p_22.fst)
      (Expr.jump K284 (Arg.var nv', Arg.var nc, Arg.var alen, Arg.var n_units,
        Arg.var triv_unit, Arg.imm true, Arg.var j1, ()))
      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var alen, ())) fun p_23 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_23.fst, ())) fun p_24 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_24.fst, Arg.imm 4, ())) fun p_25 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_25.fst, ())) fun p_26 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var v920, ())) fun p_27 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_27.fst, Arg.imm 4, ())) fun p_28 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p_28.fst, ())) fun p_29 =>
      Expr.load i32 (Arg.var p_29.fst) fun ld =>
      Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var ld, Arg.imm 1, ())) fun p_30 =>
      Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var p_30.fst, Arg.imm 1, ())) fun p_31 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var v708, Arg.imm 1, ())) fun p_32 =>
      Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p_31.fst, Arg.var p_32.fst, ())) fun p_33 =>
      Expr.store (t := i32) (Arg.var p_33.fst) (Arg.var p_26.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_off, Arg.var nc, ())) fun p_34 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_34.fst, ())) fun p_35 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_35.fst, Arg.imm 4, ())) fun p_36 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_36.fst, ())) fun p_37 =>
        Expr.store (t := i32) (Arg.var alen) (Arg.var p_37.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_meta, Arg.var nc, ())) fun p_38 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_38.fst, ())) fun p_39 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_39.fst, Arg.imm 4, ())) fun p_40 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_40.fst, ())) fun p_41 =>
          Expr.store (t := i32) (Arg.imm 1) (Arg.var p_41.fst)
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_aux, Arg.var nc, ())) fun p_42 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_42.fst, ())) fun p_43 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_43.fst, Arg.imm 4, ())) fun p_44 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_44.fst, ())) fun p_45 =>
            Expr.store (t := i32) (Arg.var eid) (Arg.var p_45.fst)
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_units, Arg.var n_units, ()))
                fun p_46 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_46.fst, ())) fun p_47 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_47.fst, Arg.imm 4, ())) fun p_48 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_48.fst, ())) fun p_49 =>
              Expr.store (t := i32) (Arg.var nc) (Arg.var p_49.fst)
                (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var n_units, Arg.imm 1, ())) fun p_50 =>
                Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nc, Arg.imm 1, ())) fun p_51 =>
                Expr.let_ (Op.mk (OpCode.add i32) (Arg.var alen, Arg.imm 1, ())) fun p_52 =>
                Expr.jump K506 (Arg.var nv', Arg.var p_51.fst, Arg.var p_52.fst,
                  Arg.var p_50.fst, Arg.var triv_unit, Arg.var ab', ()))))))))

public noncomputable abbrev fcBinBranchExpr (hp expPtr tmkPtr scrPtr : BitVec 64)
    (mv_s mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32)
    (nv nc alen n_units triv_unit : BitVec 32) (abort_in : Bool)
    (eid j1 w : BitVec 32)
    (K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32])
    (K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w, Arg.imm 2147483647, ())) fun v708 =>
  Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var v708.fst, Arg.imm 1, ())) fun v920 =>
  Expr.group (fun _ : Tup Cont [[i32, Ty.bool]] =>
    Blocks.cons (fun p921 : Tup Val [i32, Ty.bool] =>
      fcBinEmitExpr tmkPtr scrPtr mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
        nc alen n_units triv_unit eid j1 v708.fst v920.fst p921.fst p921.snd.fst
        K284 K506)
    Blocks.nil)
  fun Js_921 =>
  fcTmkRegExpr hp expPtr tmkPtr mv_s nv v920.fst abort_in
    (Expr.jump K284 (Arg.var nv, Arg.var nc, Arg.var alen, Arg.var n_units,
      Arg.var triv_unit, Arg.imm true, Arg.var j1, ()))
    Js_921.fst

/-! ## 2. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem fb_shl1_64 {a : BitVec 64} (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem fb_lshr1_32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem fb_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
private theorem fb_off_add {o x : BitVec 32} {c mv len : Nat} (ho : o.toNat = 4224 + c * mv)
    (h1 : 4224 + c * mv + x.toNat < len) (h2 : len < 2 ^ 30) :
    (o + x).toNat = 4224 + c * mv + x.toNat := by
  rw [BitVec.toNat_add, ho, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans h1 h2) (by decide))]
private theorem fb_addr4 (b : BitVec 64) (idx : BitVec 32) :
    b + idx.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx.setWidth 64 * 4#64).toNat = (BitVec.ofNat 64 (4 * idx.toNat)).toNat
    rw [BitVec.toNat_mul, fc_zext32_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]
private theorem fb_reg_lt {c1 c2 mv i j : Nat} (hc : c1 + 4 ≤ c2) (hi : i < 4 * mv) :
    4224 + c1 * mv + i < 4224 + c2 * mv + j := by
  have hle : c1 * mv + 4 * mv ≤ c2 * mv := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right mv hc
  rw [Nat.add_assoc, Nat.add_assoc]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hle) (Nat.le_add_right _ j)) 4224
private theorem fb_reg_ok {c al len : Nat} {mv o x : BitVec 32} (hmv : mv.toNat ≤ 8192)
    (hc : c + 4 ≤ 47) (hx : x.toNat < 4 * mv.toNat) (ho : o = 4224#32 + BitVec.ofNat 32 c * mv)
    (hcap : 4224 + 47 * mv.toNat + al < len) (hlen : len < 2 ^ 30) :
    4224 + c * mv.toNat + x.toNat < len ∧ (o + x).toNat = 4224 + c * mv.toNat + x.toNat := by
  have hlt := Nat.lt_trans (fb_reg_lt (j := al) hc hx) hcap
  have ho' : o.toNat = 4224 + c * mv.toNat :=
    ho ▸ fc_off_mul hmv (Nat.le_trans (Nat.le_add_right c 4) (Nat.le_trans hc (by decide)))
  exact ⟨hlt, fb_off_add ho' hlt hlen⟩
private theorem fb_lt_reg {i c mv j : Nat} (hi : i < 4224) : i ≠ 4224 + c * mv + j :=
  Nat.ne_of_lt <| Nat.lt_of_lt_of_le hi
    (Nat.le_trans (Nat.le_add_right 4224 _) (Nat.le_add_right _ _))
private theorem fb_add_ne {b i j : Nat} (h : i ≠ j) : b + i ≠ b + j :=
  fun he => h (Nat.add_left_cancel he)
private theorem fb_set5_ne {scr : List (BitVec 32)} {a b c d e idx : Nat}
    {va vb vc vd ve : BitVec 32} (h5 : idx ≠ e) (h4 : idx ≠ d) (h3 : idx ≠ c) (h2 : idx ≠ b)
    (h1 : idx ≠ a) :
    (((((scr.set a va).set b vb).set c vc).set d vd).set e ve)[idx]? = scr[idx]? := by
  rw [List.getElem?_set_ne h5.symm, List.getElem?_set_ne h4.symm, List.getElem?_set_ne h3.symm,
    List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
private theorem fb_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem fb_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem fb_st_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (hm : (P ⋆ array a xs) m) : storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
      (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem fb_ac_tmk {H T A E M S R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ T ⋆ A ⋆ E ⋆ M ⋆ S ⋆ R) m ↔ (H ⋆ E ⋆ M ⋆ (T ⋆ A ⋆ S ⋆ R)) m :=
  Iff.of_eq (congrFun (by
    rw [sep_assoc H T A, sep_assoc H (T ⋆ A) E, sep_comm (T ⋆ A) E, ← sep_assoc H E (T ⋆ A),
      sep_assoc (H ⋆ E) (T ⋆ A) M, sep_comm (T ⋆ A) M, ← sep_assoc (H ⋆ E) M (T ⋆ A),
      sep_assoc (H ⋆ E ⋆ M) (T ⋆ A) S, sep_assoc (H ⋆ E ⋆ M) (T ⋆ A ⋆ S) R]) m)
private theorem fb_ac_emit {H T A E M S R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ T ⋆ A ⋆ E ⋆ M ⋆ S ⋆ R) m ↔ (M ⋆ S ⋆ (H ⋆ T ⋆ A ⋆ E ⋆ R)) m :=
  Iff.of_eq (congrFun (by
    rw [sep_assoc (H ⋆ T ⋆ A ⋆ E) M S, sep_comm (H ⋆ T ⋆ A ⋆ E) (M ⋆ S),
      sep_assoc (M ⋆ S) (H ⋆ T ⋆ A ⋆ E) R]) m)

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem fb_wp_ld32_z {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ((fb_addr4 base idx).symm ▸ hl) hk
private theorem fb_wp_st32_z {base : BitVec 64} {idx : BitVec 32} {v : Arg Val i32}
    {P : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) v.val))
    (hk : ∀ m', P m' → wp Γ Q X k m') : wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .store v (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    let ha := fb_addr4 base idx; ⟨ha.symm ▸ hs.1, hk _ (ha.symm ▸ hs.2)⟩
private theorem fb_wp_st_scr {tmkPtr scrPtr : BitVec 64} {tmk scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {off idx : BitVec 32} {p : Nat} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hm : (array (t := i32) tmkPtr tmk ⋆ array (t := i32) scrPtr scr ⋆ R) m)
    (hp : (off + idx).toNat = p) (hlt : p < scr.length)
    (hk : ∀ m', (array (t := i32) tmkPtr tmk ⋆ array (t := i32) scrPtr (scr.set p v.val) ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (.let_ ⟨.add i32, (.var off, .var idx, ())⟩ fun p0 =>
      .let_ ⟨.zext 32 64, (.var p0.fst, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.fst, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var scrPtr, .var p2.fst, ())⟩ fun p3 => .store v (.var p3.fst) k) m :=
  let hs := fb_st_l hm (fb_st_arr_r v.val (by decide) hlt)
  head_wp_add rfl rfl <| fb_wp_st32_z ⟨hp.symm ▸ hs.1, hp.symm ▸ hs.2⟩ hk
private theorem fb_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e1 e2 : Expr Val Cont [i64]}
    (hT : a.val = b.val → wp Γ Q X e1 m) (hF : a.val ≠ b.val → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem fb_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {e1 e2 : Expr Val Cont [i64]}
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e1 m)
    (hF : a.val.toNat < b.val.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))
private theorem fb_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e1 e2 : Expr Val Cont [i64]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e1 m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
end HeadKit

/-! ## 3. Sub-Step WP Lemmas -/

public theorem fc_idx32_div4 (x : BitVec 32) (hx : x.toNat < 2 ^ 30) :
    (BitVec.setWidth 64 x * 4#64).toNat / 4 = x.toNat := by
  rw [fc_mul4_div4 _ (by rw [fc_zext32_toNat]; exact Nat.lt_trans hx (by decide)), fc_zext32_toNat]

public theorem fc_tmk_reg_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K_abort : Expr Val Cont [i64]} {K_ok : Cont [i32, Ty.bool]}
    {hp : BitVec 64} {h : FullHdr} {exp tmk : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {mv_s nv lv : BitVec 32} {abort_in : Bool}
    (hb : DefHdrBounds h) (hexp : exp.length = 2 * h.max_vars.toNat)
    (htmk : tmk.length = 2 * h.max_vars.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv_s.toNat) (hnv_cv : nv.toNat ≤ 2 * h.cur_vars.toNat)
    (hlv : lv.toNat < h.cur_vars.toNat)
    (htreg : FcTmkReg nv.toNat h.cur_vars.toNat exp tmk)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.wsort exp ⋆
      array (t := i32) h.tarjan_mark tmk ⋆ R) m)
    (hAbort : wp Γ Q X K_abort m)
    (hOk : ∀ (nv' : BitVec 32) (exp' tmk' : List (BitVec 32)) (m' : Mem 64),
      exp'.length = 2 * h.max_vars.toNat → tmk'.length = 2 * h.max_vars.toNat →
      nv.toNat ≤ nv'.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ 2 * h.cur_vars.toNat →
      (∀ k < nv.toNat, exp'[k]? = exp[k]?) →
      tmk'[lv.toNat]?.getD 0#32 ≠ 0#32 →
      FcTmkReg nv'.toNat h.cur_vars.toNat exp' tmk' →
      (Eq (h.At hp) ⋆ array (t := i32) h.wsort exp' ⋆
        array (t := i32) h.tarjan_mark tmk' ⋆ R) m' →
      K_ok (nv', abort_in, ()) m') :
    wp Γ Q X (fcTmkRegExpr hp h.wsort h.tarjan_mark mv_s nv lv abort_in K_abort K_ok) m := by
  have hcur_le := hb.cur_vars_le
  have h2cv_lt30 : 2 * h.cur_vars.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 hcur_le) (show 2 * h.max_vars.toNat < 2 * (2 * Ref.dimacsBound) from
      Nat.mul_lt_mul_of_pos_left hb.max_vars_lt (by decide))
  have hlv_lt : lv.toNat < tmk.length := htmk.symm ▸ Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le hlv hcur_le) (Nat.le_mul_of_pos_left _ (by decide))
  have hld_tmk := fb_ld_l hm fun q =>
    loadVal_array (t := i32) (by decide) hlv_lt (by rw [sep_comm]; exact q)
  refine fb_wp_ld32_z hld_tmk <| fb_jnz_eq (fun hz => ?_) (fun hne => ?_)
  · refine fb_jnz_uge (fun _ => hAbort) fun hnv_lt_mv => ?_
    have hld_cv : loadVal m i64 (hp + BitVec.ofNat 64 776) = some h.cur_vars :=
      fb_ld_l hm fun h1 => fb_ld_l h1 fun h2 => fb_ld_l h2 fun hh => by
        have hbl := FullHdr.toBytes_length h
        have hsp := FC.bytes_slice hp h.toBytes 776 8 (hbl.symm ▸ (by decide))
          (hbl.symm ▸ (by decide))
        rw [h.slice_cur_vars] at hsp; have hm1 : bytes hp h.toBytes _ := hh
        rw [hsp] at hm1; exact loadVal_cell64 hm1
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_load rfl hld_cv <| head_wp_sext_lit (by decide) rfl <|
      head_wp_shl_imm (c := 1) rfl rfl <| fb_jnz_uge (fun _ => hAbort) fun hnv_lt_sh => ?_
    have hnv_lt_cv : nv.toNat < 2 * h.cur_vars.toNat := by
      change (BitVec.setWidth 64 nv).toNat < (h.cur_vars <<< (1 : Nat)).toNat at hnv_lt_sh
      rwa [fc_zext32_toNat, fb_shl1_64 (Nat.lt_trans h2cv_lt30 (by decide))] at hnv_lt_sh
    have hnv_exp : nv.toNat < exp.length :=
      hexp.symm ▸ Nat.lt_of_lt_of_le hnv_lt_cv (Nat.mul_le_mul_left 2 hcur_le)
    have hnv1 : (nv + 1#32).toNat = nv.toNat + 1 :=
      fc_add1_toNat hnv_lt_mv (Nat.lt_of_le_of_lt hmv_hi (by decide))
    have ht0 : tmk[lv.toNat]?.getD 0#32 = 0#32 := by
      rw [List.getElem?_eq_getElem hlv_lt, Option.getD_some]; exact hz
    have hst1 := fb_st_l hm fun h1 => fb_st_l h1 (fb_st_arr_r (t := i32) lv (by decide) hnv_exp)
    refine fb_wp_st32_z hst1 fun m1 hm1 => head_wp_add rfl rfl <|
      fb_wp_st32_z (fb_st_l hm1 (fb_st_arr_r (t := i32) (nv + 1#32) (by decide) hlv_lt))
        fun m2 hm2 => head_wp_jump rfl rfl <| hOk (nv + 1#32) _ _ m2
          (by rw [List.length_set, hexp]) (by rw [List.length_set, htmk]) (hnv1 ▸ Nat.le_succ _)
          (hnv1 ▸ hnv_lt_mv) (hnv1 ▸ hnv_lt_cv) (fun k hk => List.getElem?_set_ne (Nat.ne_of_gt hk))
          (fun h0 => by
            rw [List.getElem?_set_self hlv_lt, Option.getD_some] at h0
            have h0 := congrArg BitVec.toNat h0; rw [hnv1] at h0; exact Nat.succ_ne_zero _ h0)
          (fc_tmkReg_congr (fc_tmkReg_step htreg hnv_lt_cv hlv ht0 hnv_exp hlv_lt h2cv_lt30)
            hnv1.symm (congrArg (exp.set nv.toNat) (fb_ofNat_toNat lv))
            (congrArg (tmk.set lv.toNat) (hnv1 ▸ fb_ofNat_toNat (nv + 1#32)))) hm2
  · exact head_wp_jump rfl rfl <| hOk nv exp tmk m hexp htmk (Nat.le_refl _) hnv_le hnv_cv
      (fun _ _ => rfl) (by rw [List.getElem?_eq_getElem hlv_lt, Option.getD_some]; exact hne)
      htreg hm

public theorem fc_loc_lit_toNat {tv l : BitVec 32} {j nv : Nat}
    (htv : tv.toNat = j + 1) (hj : j < nv) (hnv : nv ≤ 8192) :
    let kl := ((tv - 1#32) <<< (1 : Nat)) ||| (l &&& 1#32)
    kl.toNat = 2 * j + l.toNat % 2 ∧ kl.toNat < 2 * nv := by
  have hsub : (tv - 1#32).toNat = j := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (htv ▸ Nat.succ_le_succ (Nat.zero_le j))), htv]
    exact Nat.add_sub_cancel j 1
  have hsh : ((tv - 1#32) <<< (1 : Nat)).toNat = 2 * j := by
    have h := fc_shl_bv32 (k := 1) (x := tv - 1#32) (by decide)
      (hsub ▸ Nat.lt_trans (Nat.lt_of_lt_of_le hj hnv) (by decide))
    rw [hsub, Nat.pow_one, Nat.mul_comm] at h; exact h
  have hmod2 : l.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  have hkl : (((tv - 1#32) <<< (1 : Nat)) ||| (l &&& 1#32)).toNat = 2 * j + l.toNat % 2 := by
    rw [BitVec.toNat_or, hsh, BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simpa [Nat.mul_comm] using (Nat.two_pow_add_eq_or_of_lt (i := 1) hmod2 j).symm
  refine ⟨hkl, hkl ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmod2 (2 * j)) ?_⟩
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 hj

private theorem fc_bin_emit_ok {ar exp scr scr0 : List (BitVec 32)}
    {v_var np nn mv_n nv_n nc_n al_n nu_n j : Nat} {nc alen eid v708 kl : BitVec 32}
    (hnc_lt : nc_n < 2 * mv_n) (hnu_le : nu_n ≤ nc_n)
    (hcap_ar : 4224 + 47 * mv_n + al_n < scr.length)
    (hnc_eq : nc.toNat = nc_n) (hal_eq : alen.toNat = al_n)
    (heid : eid.toNat < 4096 ∧ (eid &&& 2047#32).toNat < 2001)
    (heid_sem : let side := eid.toNat / 2048; let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32) = v708)
    (hkl_eq : kl.toNat = 2 * j + v708.toNat % 2) (hkl_lt : kl.toNat < 2 * nv_n)
    (hj_exp : (exp[j]?.getD 0#32).toNat = v708.toNat / 2)
    (hcls : FcClsOk mv_n nc_n al_n nu_n scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_n nv_n nc_n nu_n exp scr) :
    let scr' := ((((scr.set (4224 + 47 * mv_n + al_n) kl).set
      (4224 + 29 * mv_n + nc_n) alen).set (4224 + 33 * mv_n + nc_n) 1#32).set
      (4224 + 37 * mv_n + nc_n) eid).set (4224 + 41 * mv_n + nu_n) nc
    FcClsOk mv_n (nc_n + 1) (al_n + 1) (nu_n + 1) scr' ∧
    FcSemClsOk ar scr0 v_var np nn mv_n nv_n (nc_n + 1) (nu_n + 1) exp scr' ∧
    (∀ i < 4224, scr'[i]? = scr[i]?) := by
  intro scr'
  have hnc4 : nc_n < 4 * mv_n := Nat.lt_of_lt_of_le hnc_lt (Nat.mul_le_mul_right mv_n (by decide))
  have hnu4 := Nat.lt_of_le_of_lt hnu_le hnc4
  have hlt : ∀ {c i}, c + 4 ≤ 47 → i < 4 * mv_n → 4224 + c * mv_n + i < scr.length :=
    fun hc hi => Nat.lt_trans (fb_reg_lt hc hi) hcap_ar
  have rl : ∀ {c1 c2 i j}, c1 + 4 ≤ c2 → i < 4 * mv_n →
      4224 + c1 * mv_n + i ≠ 4224 + c2 * mv_n + j := fun hc hi => Nat.ne_of_lt (fb_reg_lt hc hi)
  have rg : ∀ {c1 c2 i j}, c1 + 4 ≤ c2 → i < 4 * mv_n →
      4224 + c2 * mv_n + j ≠ 4224 + c1 * mv_n + i := fun hc hi => Nat.ne_of_gt (fb_reg_lt hc hi)
  have hof_old : ∀ cid < nc_n, scr'[4224 + 29 * mv_n + cid]? = scr[4224 + 29 * mv_n + cid]? :=
    fun _ h => have h4 := Nat.lt_trans h hnc4; fb_set5_ne (rl (by decide) h4) (rl (by decide) h4)
      (rl (by decide) h4) (fb_add_ne (Nat.ne_of_lt h)) (rl (by decide) h4)
  have hmt_old : ∀ cid < nc_n, scr'[4224 + 33 * mv_n + cid]? = scr[4224 + 33 * mv_n + cid]? :=
    fun _ h => have h4 := Nat.lt_trans h hnc4; fb_set5_ne (rl (by decide) h4) (rl (by decide) h4)
      (fb_add_ne (Nat.ne_of_lt h)) (rg (by decide) hnc4) (rl (by decide) h4)
  have hax_old : ∀ cid < nc_n, scr'[4224 + 37 * mv_n + cid]? = scr[4224 + 37 * mv_n + cid]? :=
    fun _ h => have h4 := Nat.lt_trans h hnc4; fb_set5_ne (rl (by decide) h4)
      (fb_add_ne (Nat.ne_of_lt h)) (rg (by decide) hnc4) (rg (by decide) hnc4) (rl (by decide) h4)
  have har_old : ∀ p < al_n, scr'[4224 + 47 * mv_n + p]? = scr[4224 + 47 * mv_n + p]? :=
    fun _ hp => fb_set5_ne (rg (by decide) hnu4) (rg (by decide) hnc4)
      (rg (by decide) hnc4) (rg (by decide) hnc4) (fb_add_ne (Nat.ne_of_lt hp))
  have hun_old : ∀ ui < nu_n, scr'[4224 + 41 * mv_n + ui]? = scr[4224 + 41 * mv_n + ui]? :=
    fun _ hu => have h4 := Nat.lt_trans hu hnu4; fb_set5_ne (fb_add_ne (Nat.ne_of_lt hu))
      (rg (by decide) hnc4) (rg (by decide) hnc4) (rg (by decide) hnc4) (rl (by decide) h4)
  have hget_of : scr'[4224 + 29 * mv_n + nc_n]? = some alen := by
    rw [List.getElem?_set_ne (rg (by decide) hnc4), List.getElem?_set_ne (rg (by decide) hnc4),
      List.getElem?_set_ne (rg (by decide) hnc4),
      List.getElem?_set_self (by rw [List.length_set]; exact hlt (by decide) hnc4)]
  have hget_mt : scr'[4224 + 33 * mv_n + nc_n]? = some 1#32 := by
    rw [List.getElem?_set_ne (rg (by decide) hnc4), List.getElem?_set_ne (rg (by decide) hnc4),
      List.getElem?_set_self (by simp only [List.length_set]; exact hlt (by decide) hnc4)]
  have hget_ax : scr'[4224 + 37 * mv_n + nc_n]? = some eid := by
    rw [List.getElem?_set_ne (rg (by decide) hnc4),
      List.getElem?_set_self (by simp only [List.length_set]; exact hlt (by decide) hnc4)]
  have hget_ar : scr'[4224 + 47 * mv_n + al_n]? = some kl := by
    rw [List.getElem?_set_ne (rl (by decide) hnu4), List.getElem?_set_ne (rl (by decide) hnc4),
      List.getElem?_set_ne (rl (by decide) hnc4), List.getElem?_set_ne (rl (by decide) hnc4),
      List.getElem?_set_self hcap_ar]
  have hget_un : scr'[4224 + 41 * mv_n + nu_n]? = some nc :=
    List.getElem?_set_self (by simp only [List.length_set]; exact hlt (by decide) hnu4)
  have hsz1 : (1#32 &&& 65535#32).toNat = 1 := rfl
  refine ⟨⟨hnc4, fun cid hcid => ?_, Nat.succ_le_succ hnu_le⟩,
    ⟨fun cid hcid => ?_, fun c1 c2 h12 h2 => ?_, fun ui hui => ?_⟩,
    fun i hi => fb_set5_ne (fb_lt_reg hi) (fb_lt_reg hi) (fb_lt_reg hi) (fb_lt_reg hi)
      (fb_lt_reg hi)⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hcid with hcur | hEq
    · have hc0 := hcls.2.1 cid hcur; dsimp only at hc0 ⊢
      rw [hof_old cid hcur, hmt_old cid hcur, hax_old cid hcur]
      exact ⟨Nat.le_succ_of_le hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2⟩
    · rw [hEq]; dsimp only
      rw [hget_of, hget_mt, hget_ax, Option.getD_some, Option.getD_some, Option.getD_some,
        hal_eq, hsz1]; exact ⟨Nat.le_refl _, by decide, heid.1, heid.2⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hcid with hcur | hEq
    · have hc0 := hcls.2.1 cid hcur; have hs0 := hsem.1 cid hcur; dsimp only at hc0 hs0 ⊢
      rw [hof_old cid hcur, hmt_old cid hcur, hax_old cid hcur]
      have har_k : ∀ k < (scr[4224 + 33 * mv_n + cid]?.getD 0#32 &&& 65535#32).toNat,
          scr'[4224 + 47 * mv_n + (scr[4224 + 29 * mv_n + cid]?.getD 0#32).toNat + k]? =
          scr[4224 + 47 * mv_n + (scr[4224 + 29 * mv_n + cid]?.getD 0#32).toNat + k]? :=
        fun k hk => by rw [Nat.add_assoc (4224 + 47 * mv_n),
          har_old _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hc0.1),
          ← Nat.add_assoc (4224 + 47 * mv_n)]
      refine ⟨fun k hk => har_k k hk ▸ hs0.1 k hk, hs0.2.1, hs0.2.2.1, hs0.2.2.2.1, ?_⟩
      let ec := (scr[4224 + 37 * mv_n + cid]?.getD 0#32).toNat
      by_cases hb : (scr0[if ec / 2048 = 0 then ec % 2048
          else m8NegOff + ec % 2048]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
      · have hmb := hs0.2.2.2.2; rw [ite_eq_left hb] at hmb; rw [ite_eq_left hb]
        refine ⟨hmb.1, ?_⟩; have hc1 := hc0.1; rw [hmb.1] at hc1; rw [har_old _ hc1]; exact hmb.2
      · have hmb := hs0.2.2.2.2; rw [ite_eq_right hb] at hmb; rw [ite_eq_right hb]
        intro l hl; rcases hmb l hl with rfl | ⟨k, hk, hval⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨k, hk, har_k k hk ▸ hval⟩
    · rw [hEq]; dsimp only
      rw [hget_of, hget_mt, hget_ax, Option.getD_some, Option.getD_some, Option.getD_some, hal_eq]
      refine ⟨fun k hk => ?_, heid_sem.1, heid_sem.2.1, heid_sem.2.2.1, ?_⟩
      · have hk0 : k = 0 := Nat.lt_one_iff.mp (hsz1 ▸ hk)
        subst hk0; rw [Nat.add_zero, hget_ar, Option.getD_some]; exact hkl_lt
      · rw [ite_eq_left heid_sem.2.2.2.1]; refine ⟨hsz1, ?_⟩
        rw [hget_ar, Option.getD_some, heid_sem.2.2.2.2]
        have hm2 : v708.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [show kl.toNat / 2 = j by
              rw [hkl_eq, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm2, Nat.add_zero],
            show kl.toNat % 2 = v708.toNat % 2 by
              rw [hkl_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm2], hj_exp]
        exact Nat.div_add_mod v708.toNat 2
  · have hc1 : c1 < nc_n := Nat.lt_of_lt_of_le h12 (Nat.le_of_lt_succ h2)
    rw [hof_old c1 hc1, hmt_old c1 hc1]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hc2 | hEq
    · rw [hof_old c2 hc2]; exact hsem.2.1 c1 c2 h12 hc2
    · rw [hEq, hget_of, Option.getD_some, hal_eq]; exact (hcls.2.1 c1 (hEq ▸ h12)).1
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hui with hu | hEq
    · rw [hun_old ui hu]; obtain ⟨hlt, hsz⟩ := hsem.2.2 ui hu; dsimp only at hlt hsz ⊢
      exact ⟨Nat.lt_succ_of_lt hlt, by rw [hmt_old _ hlt]; exact hsz⟩
    · rw [hEq]; dsimp only; rw [hget_un, Option.getD_some, hnc_eq, hget_mt, Option.getD_some]
      exact ⟨Nat.lt_succ_self _, rfl⟩

public theorem fc_bin_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32]}
    {K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]}
    {hp : BitVec 64} {h : FullHdr}
    {tmp ar exp tmk scr scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {v_var np nn : Nat}
    {mv_s mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {nv nc alen n_units triv_unit eid j1 w : BitVec 32} {abort_in : Bool}
    (hb : DefHdrBounds h)
    (htmp : tmp.length = h.max_vars.toNat) (hexp : exp.length = 2 * h.max_vars.toNat)
    (htmk : tmk.length = 2 * h.max_vars.toNat) (hscr : scr.length = h.scratch_cap.toNat)
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hmv2 : mv2.toNat = 2 * mv_s.toNat)
    (hcap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ h.scratch_cap.toNat)
    (hoff_off : o_cl_off = 4224#32 + 29#32 * mv_s)
    (hoff_meta : o_cl_meta = 4224#32 + 33#32 * mv_s)
    (hoff_aux : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (hoff_units : o_cl_units = 4224#32 + 41#32 * mv_s)
    (hoff_ar : o_arena = 4224#32 + 47#32 * mv_s)
    (hnv_le : nv.toNat ≤ mv_s.toNat) (hnv_cv : nv.toNat ≤ 2 * h.cur_vars.toNat)
    (hnc_le : nc.toNat ≤ 2 * mv_s.toNat) (hal_le : alen.toNat ≤ acap_s.toNat)
    (hnu_le : n_units.toNat ≤ nc.toNat)
    (htriv : FcTrivOk ar scr0 v_var np nn triv_unit)
    (heid : eid.toNat < 4096 ∧ (eid &&& 2047#32).toNat < 2001)
    (heid_sem :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32 = w)
    (htreg : FcTmkReg nv.toNat h.cur_vars.toNat exp tmk)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv.toNat nc.toNat n_units.toNat exp scr)
    (hpre0 : ∀ i < m8PosMask, scr[i]? = scr0[i]?)
    (hpre1 : ∀ i, 4132 ≤ i → i < fidK6Base → scr[i]? = scr0[i]?)
    (hent : GateEntryOk ar h.cur_vars.toNat w) (hbin : w &&& 2147483648#32 ≠ 0#32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hK284 : ∀ (nv'' nc'' alen'' n_units'' triv'' : BitVec 32) (ab'' : Bool)
      (tmp' exp' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → exp'.length = 2 * h.max_vars.toNat →
      tmk'.length = 2 * h.max_vars.toNat → scr'.length = h.scratch_cap.toNat →
      nv''.toNat ≤ mv_s.toNat → nv''.toNat ≤ 2 * h.cur_vars.toNat →
      nc''.toNat ≤ 2 * mv_s.toNat → alen''.toNat ≤ acap_s.toNat → n_units''.toNat ≤ nc''.toNat →
      FcTrivOk ar scr0 v_var np nn triv'' →
      FcTmkReg nv''.toNat h.cur_vars.toNat exp' tmk' →
      FcClsOk mv_s.toNat nc''.toNat alen''.toNat n_units''.toNat scr' →
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv''.toNat nc''.toNat n_units''.toNat exp' scr' →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      K284 (nv'', nc'', alen'', n_units'', triv'', ab'', j1, ()) m')
    (hK506 : ∀ (nv'' nc'' alen'' n_units'' triv'' : BitVec 32) (ab'' : Bool)
      (tmp' exp' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → exp'.length = 2 * h.max_vars.toNat →
      tmk'.length = 2 * h.max_vars.toNat → scr'.length = h.scratch_cap.toNat →
      nv''.toNat ≤ mv_s.toNat → nv''.toNat ≤ 2 * h.cur_vars.toNat →
      nc''.toNat ≤ 2 * mv_s.toNat → alen''.toNat ≤ acap_s.toNat → n_units''.toNat ≤ nc''.toNat →
      FcTrivOk ar scr0 v_var np nn triv'' →
      FcTmkReg nv''.toNat h.cur_vars.toNat exp' tmk' →
      FcClsOk mv_s.toNat nc''.toNat alen''.toNat n_units''.toNat scr' →
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv''.toNat nc''.toNat n_units''.toNat exp' scr' →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      K506 (nv'', nc'', alen'', n_units'', triv'', ab'', ()) m') :
    wp Γ Q X (fcBinBranchExpr hp h.wsort h.tarjan_mark h.scratch_buf
      mv_s mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
      nv nc alen n_units triv_unit abort_in eid j1 w K284 K506) m := by
  have _ := hmv_lo; have hcur_le := hb.cur_vars_le
  have hcap_s : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ scr.length := hscr.symm ▸ hcap
  have hsc_lt : scr.length < 2 ^ 30 := hscr.symm ▸ Nat.lt_trans hb.scratch_cap_lt (by decide)
  have hl_lt : (w &&& 2147483647#32).toNat < 2 * h.cur_vars.toNat := by
    unfold GateEntryOk at hent; rw [ite_eq_left hbin] at hent; exact hent
  let v708 := w &&& 2147483647#32; let v920 := v708 >>> (1 : Nat)
  have hlv_lt : v920.toNat < h.cur_vars.toNat := by
    rw [show v920.toNat = v708.toNat / 2 from fb_lshr1_32 v708]; exact Nat.div_lt_of_lt_mul hl_lt
  refine head_wp_and rfl rfl <| head_wp_lshr_imm rfl rfl <| wp_join_group (ts := [i32, Ty.bool])
    (fun p921 m1 => ∃ exp' tmk' : List (BitVec 32),
      exp'.length = 2 * h.max_vars.toNat ∧ tmk'.length = 2 * h.max_vars.toNat ∧
      nv.toNat ≤ p921.fst.toNat ∧ p921.fst.toNat ≤ mv_s.toNat ∧
      p921.fst.toNat ≤ 2 * h.cur_vars.toNat ∧ (∀ k < nv.toNat, exp'[k]? = exp[k]?) ∧
      tmk'[v920.toNat]?.getD 0#32 ≠ 0#32 ∧ FcTmkReg p921.fst.toNat h.cur_vars.toNat exp' tmk' ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m1)
    (fun _ p921 m1 ⟨exp', tmk', hex', htm', hnv_ge, h1, h2, hexp_pr, htnz, hr', hm1⟩ => by
      rw [Blocks.get_here]
      have hsem' := fc_semClsOk_mono_nv hsem hnv_ge hexp_pr
      have hK284' := hK284 p921.fst nc alen n_units triv_unit true tmp exp' tmk' scr m1
        htmp hex' htm' hscr h1 h2 hnc_le hal_le hnu_le htriv hr' hcls hsem' hpre0 hpre1 hm1
      refine fb_jnz_uge (fun _ => head_wp_jump rfl rfl hK284') fun hnc_lt_mv2 => ?_
      have hnc_lt : nc.toNat < 2 * mv_s.toNat := hmv2 ▸ hnc_lt_mv2
      have hnc4 := Nat.lt_of_lt_of_le hnc_lt (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))
      have hnu4 := Nat.lt_of_le_of_lt hnu_le hnc4
      have hal1 : (alen + 1#32).toNat = alen.toNat + 1 := fc_add1_toNat (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.add_le_add_left hal_le _) hcap_s))
        hsc_lt) (by decide)
      refine head_wp_add rfl rfl <| fb_jnz_ugt
        (fun _ => head_wp_jump rfl rfl hK284') fun hal1_le_bv => ?_
      have hal1_le : alen.toNat + 1 ≤ acap_s.toNat := hal1 ▸ hal1_le_bv
      have hcap_ar : 4224 + 47 * mv_s.toNat + alen.toNat < scr.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hal1_le _) hcap_s
      have ha_ar := fb_off_add (hoff_ar ▸ fc_off_mul hmv_hi (by decide)) hcap_ar hsc_lt
      have ⟨hlt_of, ha_of⟩ := fb_reg_ok hmv_hi (by decide) hnc4 hoff_off hcap_ar hsc_lt
      have ⟨hlt_mt, ha_mt⟩ := fb_reg_ok hmv_hi (by decide) hnc4 hoff_meta hcap_ar hsc_lt
      have ⟨hlt_ax, ha_ax⟩ := fb_reg_ok hmv_hi (by decide) hnc4 hoff_aux hcap_ar hsc_lt
      have ⟨hlt_un, ha_un⟩ := fb_reg_ok hmv_hi (by decide) hnu4 hoff_units hcap_ar hsc_lt
      have h2mv := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmv_hi) (by decide : 2 * 8192 < 2 ^ 32)
      have hnc1 := fc_add1_toNat hnc_lt h2mv
      have hnu1 := fc_add1_toNat (Nat.lt_of_le_of_lt hnu_le hnc_lt) h2mv
      have hv920 : v920.toNat < tmk'.length := htm'.symm ▸ Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le hlv_lt hcur_le) (Nat.le_mul_of_pos_left _ (by decide))
      have hm1_e := fb_ac_emit.mp hm1
      have hld_tmk := fb_ld_l hm1_e fun q => loadVal_array (t := i32) (by decide) hv920 q
      let kl := (((tmk'[v920.toNat]'hv920) - 1#32) <<< (1 : Nat)) ||| (v708 &&& 1#32)
      have hs1 := fb_st_l hm1_e (fb_st_arr_r (t := i32) kl (by decide) hcap_ar)
      have haddr_ar := (fb_addr4 h.scratch_buf (o_arena + alen)).trans (by rw [ha_ar])
      refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
        head_wp_add rfl rfl <| fb_wp_ld32_z hld_tmk <| head_wp_sub rfl rfl <|
        head_wp_shl_imm rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
        head_wp_store rfl rfl ⟨haddr_ar.symm ▸ hs1.1, haddr_ar.symm ▸ hs1.2⟩ fun m2 hm2 =>
        fb_wp_st_scr hm2 ha_of (by rw [List.length_set]; exact hlt_of) fun m3 hm3 =>
        fb_wp_st_scr hm3 ha_mt (by simp only [List.length_set]; exact hlt_mt) fun m4 hm4 =>
        fb_wp_st_scr hm4 ha_ax (by simp only [List.length_set]; exact hlt_ax) fun m5 hm5 =>
        fb_wp_st_scr hm5 ha_un (by simp only [List.length_set]; exact hlt_un) fun m6 hm6 =>
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      obtain ⟨j, hj_lt, hj_exp, hj_tmk⟩ := hr'.2.2 _ hlv_lt htnz
      rw [List.getElem?_eq_getElem hv920, Option.getD_some] at hj_tmk
      obtain ⟨hkl_eq, hkl_lt⟩ := fc_loc_lit_toNat (l := v708) hj_tmk hj_lt (Nat.le_trans h1 hmv_hi)
      obtain ⟨hcls', hsem2, hpre_lt⟩ := fc_bin_emit_ok hnc_lt hnu_le hcap_ar rfl rfl heid
        ⟨heid_sem.1, heid_sem.2.1, heid_sem.2.2.1,
          by rw [heid_sem.2.2.2]; exact hbin, by rw [heid_sem.2.2.2]⟩
        hkl_eq hkl_lt (by rw [hj_exp]; exact fb_lshr1_32 v708) hcls hsem'
      exact hK506 p921.fst (nc + 1#32) (alen + 1#32) (n_units + 1#32) triv_unit p921.snd.fst
        tmp exp' tmk' _ m6 htmp hex' htm' (by simp only [List.length_set]; exact hscr) h1 h2
        (hnc1 ▸ hnc_lt) (hal1 ▸ hal1_le) (by rw [hnu1, hnc1]; exact Nat.succ_le_succ hnu_le)
        htriv hr' (by rw [hnc1, hal1, hnu1]; exact hcls') (by rw [hnc1, hnu1]; exact hsem2)
        (fun i hi => (hpre_lt i (Nat.lt_trans hi (by decide))).trans (hpre0 i hi))
        (fun i ha hb => (hpre_lt i (Nat.lt_trans hb (by decide))).trans (hpre1 i ha hb))
        (fb_ac_emit.mpr hm6))
    (fun _ hJ921 => fc_tmk_reg_wp hb hexp htmk hmv_hi hnv_le hnv_cv hlv_lt htreg (fb_ac_tmk.mp hm)
      (head_wp_jump rfl rfl <| hK284 nv nc alen n_units triv_unit true tmp exp tmk scr m
        htmp hexp htmk hscr hnv_le hnv_cv hnc_le hal_le hnu_le htriv htreg
        hcls hsem hpre0 hpre1 hm)
      fun nv' exp' tmk' m' hex' htm' hnv_ge h1 h2 hexp_pr htnz hr' hm' =>
        hJ921 (nv', abort_in, ()) m'
          ⟨exp', tmk', hex', htm', hnv_ge, h1, h2, hexp_pr, htnz, hr', fb_ac_tmk.mpr hm'⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
