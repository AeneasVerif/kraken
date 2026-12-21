/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- c0-scc: lcnf_ffi_get_end lcnf_ffi_carve_scratch lcnf_ffi_restore_scratch
-- c0-scc: lcnf_ffi_ba_ptr lcnf_ffi_ba_len lcnf_ffi_mk_ok
-- c0-scc: lcnf_ffi_ba_of_bytes lcnf_ffi_ba_wrap_ok lcnf_ffi_sentinel_byte_idx
-- c0-scc: lcnf_ffi_nat_bytes_len lcnf_ffi_nat_bytes_ptr lcnf_ffi_nat_of_bytes
-- c0-scc: lcnf_ffi_nat_wrap_ok lcnf_ffi_ba_to_nat_s lcnf_ffi_nat_s_to_ba

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# Coalesced WP Soundness Proofs for `Runtime.Proofs.Ffi` (`Runtime.Proofs.Ffi.Basic`)

Coalesces the shared bump-arena / `ByteArray` / sentineled-`Nat` helpers and all `15` per-function
`Γ`-parametric WP proofs for `ffiMod`:
1. Top-down bump-arena scratch (`lcnf_ffi_get_end`, `lcnf_ffi_carve_scratch`,
   `lcnf_ffi_restore_scratch`).
2. `ByteArray` & `FfiRes.ok` adapters (`lcnf_ffi_ba_ptr`, `lcnf_ffi_ba_len`, `lcnf_ffi_mk_ok`,
   `lcnf_ffi_ba_of_bytes`, `lcnf_ffi_ba_wrap_ok`).
3. Sentineled-`Nat` marshaling & round-trip (`lcnf_ffi_sentinel_byte_idx`,
   `lcnf_ffi_nat_bytes_len`, `lcnf_ffi_nat_bytes_ptr`, `lcnf_ffi_nat_of_bytes`,
   `lcnf_ffi_nat_wrap_ok`, `lcnf_ffi_ba_to_nat_s`, `lcnf_ffi_nat_s_to_ba`).

Zero `public section`, zero `meta import`, direct head-only WP combinators and pure arithmetic
helpers throughout.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Head-Only WP Combinators & Pure Arithmetic / Separation Helpers -/

private theorem wp_step_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_add_eq]; exact hk

private theorem wp_step_sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_sub_eq]; exact hk

private theorem wp_step_mul {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_mul_eq]; exact hk

private theorem wp_step_and {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_and_eq]; exact hk

private theorem wp_step_or {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_or_eq]; exact hk

private theorem wp_step_shl {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_shl_eq]; exact hk

private theorem wp_step_lshr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_lshr_eq]; exact hk

private theorem wp_step_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (a, ())) k) m := by
  rw [LeanQbe.T.wp_let_sext_eq]; exact hk

private theorem wp_step_zext8_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i8} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.zeroExtend 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 8 64) (a, ())) k) m := by
  rw [LeanQbe.T.wp_let_zext_eq]; exact hk

private theorem wp_step_trunc32_8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i8] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.truncate 8, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (a, ())) k) m := by
  rw [LeanQbe.T.wp_let_trunc_eq]; exact hk

private theorem wp_step_cmp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : CmpOp} {a b : Arg Val i64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.evalBits a.val b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) k) m := by
  rw [LeanQbe.T.wp_let_cmp_eq]; exact hk

private theorem wp_step_cmp_jnz_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : CmpOp} {a b : Arg Val i64} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.evalBits a.val b.val = true) (ht : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) fun p => .jnz (.var p.1) e₁ e₂) m :=
  wp_step_cmp (wp_jnz_true hc ht)

private theorem wp_step_cmp_jnz_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : CmpOp} {a b : Arg Val i64} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.evalBits a.val b.val = false) (hf : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) fun p => .jnz (.var p.1) e₁ e₂) m :=
  wp_step_cmp (wp_jnz_false hc hf)

private theorem wp_step_ret {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {args : Tup (Arg Val) rs} (h : Q (vals args) m) :
    wp Γ Q X (.ret args) m := by
  rw [wp_ret]; exact h

private theorem wp_step_jump {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {j : Cont ts} {args : Tup (Arg Val) ts} (h : j (vals args) m) :
    wp Γ Q X (.jump j args) m := by
  rw [wp_jump]; exact h

private theorem wp_ld64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {addr v : BitVec 64} {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont rs}
    (ha : a.val = addr) (hm : (cell64 addr v ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨v, ha ▸ loadVal_cell64 hm, hk⟩

private theorem wp_st64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v0 : BitVec 64} {v a : Arg Val i64} {addr : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (ha : a.val = addr) (hm : (cell64 addr v0 ⋆ R) m)
    (hk : ∀ m', (cell64 addr v.val ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  let ⟨hok, hm'⟩ := store_cell64 v.val hm
  ⟨ha ▸ hok, hk _ (ha ▸ hm')⟩

private theorem wp_st8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v0 : BitVec 8} {v : Arg Val i8} {a : Arg Val i64} {addr : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (ha : a.val = addr) (hm : (cell (t := i8) addr v0 ⋆ R) m)
    (hk : ∀ m', (cell (t := i8) addr v.val ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  let ⟨hok, hm'⟩ := store_cell (t := i8) v.val (by decide) hm
  ⟨ha ▸ hok, hk _ (ha ▸ hm')⟩

private theorem wp_load_rt_cur_end {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hm : (rtC0Inv rt st ⋆ R) m) (hk : wp Γ Q X (k st.hdr.s_cur st.hdr.s_end) m) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var rt, .imm 33552, ())) fun p1 =>
        .load i64 (.var p1.1) fun ld =>
          .let_ (Op.mk (.add i64) (.var rt, .imm 33560, ())) fun p2 =>
            .load i64 (.var p2.1) fun ld1 => k ld ld1) m := by
  refine wp_step_add ⟨st.hdr.s_cur, LcnfC0Rt.load_s_cur (RtCommon.rtC0Inv_hdr_focus hm), ?_⟩
  exact wp_step_add ⟨st.hdr.s_end, LcnfC0Rt.load_s_end (RtCommon.rtC0Inv_hdr_focus hm), hk⟩

private theorem bv_ult_true {x y : BitVec 64} (h : x.toNat < y.toNat) : x.ult y = true := by
  rw [BitVec.ult, decide_eq_true_eq]; exact h

private theorem bv_ult_false {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : x.ult y = false := by
  rw [BitVec.ult, decide_eq_false_iff_not]; exact Nat.not_lt_of_ge h

private theorem bv_ule_true {x y : BitVec 64} (h : x.toNat ≤ y.toNat) : x.ule y = true := by
  rw [BitVec.ule, decide_eq_true_eq]; exact h

private theorem bv_ule_false {x y : BitVec 64} (h : y.toNat < x.toNat) : x.ule y = false := by
  rw [BitVec.ule, decide_eq_false_iff_not]; exact Nat.not_le_of_gt h

private theorem bv_beq_true {x y : BitVec 64} (h : x = y) : (x == y) = true := by
  subst h; exact beq_self_eq_true _

private theorem bv_beq_false {x y : BitVec 64} (h : x ≠ y) : (x == y) = false :=
  beq_false_of_ne h

private theorem bv_bne_true {x y : BitVec 64} (h : x ≠ y) : (x != y) = true := by
  rw [bne, beq_false_of_ne h]; rfl

private theorem bv_bne_false {x y : BitVec 64} (h : x = y) : (x != y) = false := by
  subst h; rw [bne, beq_self_eq_true]; rfl

private theorem rt_rem_eq_sub_toNat (st : RtC0State) :
    (st.hdr.s_end - st.hdr.s_cur).toNat = st.rem :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr st.curLeEnd)

private theorem wp_check_rem_ok {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : RtC0State} {need : Arg Val i64} {eFail eOk : Expr Val Cont rs} {m : Mem 64}
    (hrem : need.val.toNat ≤ st.rem) (hok : wp Γ Q X eOk m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var st.hdr.s_end, .var st.hdr.s_cur, ())) fun p1 =>
        .jnz (.var p1.1) eFail
          (.let_ (Op.mk (.sub i64) (.var st.hdr.s_end, .var st.hdr.s_cur, ())) fun p2 =>
            .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (need, .var p2.1, ())) fun p3 =>
              .jnz (.var p3.1) eFail eOk)) m := by
  refine wp_step_cmp_jnz_f (bv_ult_false st.curLeEnd) (wp_step_sub ?_)
  exact wp_step_cmp_jnz_f (bv_ult_false (rt_rem_eq_sub_toNat st ▸ hrem)) hok

private theorem wp_check_rem_fail {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : RtC0State} {need : Arg Val i64} {eFail eOk : Expr Val Cont rs} {m : Mem 64}
    (hrem : st.rem < need.val.toNat) (hfail : wp Γ Q X eFail m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var st.hdr.s_end, .var st.hdr.s_cur, ())) fun p1 =>
        .jnz (.var p1.1) eFail
          (.let_ (Op.mk (.sub i64) (.var st.hdr.s_end, .var st.hdr.s_cur, ())) fun p2 =>
            .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (need, .var p2.1, ())) fun p3 =>
              .jnz (.var p3.1) eFail eOk)) m := by
  refine wp_step_cmp_jnz_f (bv_ult_false st.curLeEnd) (wp_step_sub ?_)
  exact wp_step_cmp_jnz_t (bv_ult_true (rt_rem_eq_sub_toNat st ▸ hrem)) hfail

private theorem align8_ge (n : Nat) : n ≤ align8 n := by
  unfold align8
  have hd := Nat.div_add_mod (n + 7) 8
  have hm : (n + 7) % 8 ≤ 7 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  rw [Nat.mul_comm] at hd
  have hle : n + 7 ≤ (n + 7) / 8 * 8 + 7 := by
    conv => lhs; rw [← hd]
    exact Nat.add_le_add_left hm _
  exact Nat.le_of_add_le_add_right hle

private theorem align8_le_add7 (n : Nat) : align8 n ≤ n + 7 := by
  unfold align8
  exact Nat.div_mul_le_self (n + 7) 8

private theorem align8_mono {a b : Nat} (h : a ≤ b) : align8 a ≤ align8 b :=
  Nat.mul_le_mul_right 8 (Nat.div_le_div_right (Nat.add_le_add_right h 7))

private theorem align8_mul8 (k : Nat) : align8 (8 * k) = 8 * k := by
  unfold align8
  rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_comm]

private theorem ffi_ba_sz_mask_toNat (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    ((24 + len + 7 &&& 18446744073709551608 : BitVec 64)).toNat = baAllocBytes len.toNat := by
  have h1 : 24 + len.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left h 24) (by decide)
  have h2 : 24 + len.toNat + 7 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left h 24) 7) (by decide)
  have hsum : (24 + len + 7 : BitVec 64).toNat = 24 + len.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl,
      show (7 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rw [show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl,
    bv64_and_not7_toNat, hsum]
  rfl

private theorem ffi_ba_alloc_le_max {len : Nat} (h : len ≤ ffiBaMaxCap) :
    baAllocBytes len ≤ 268435448 :=
  Nat.le_trans (align8_mono (Nat.add_le_add_left h 24)) (by decide)

private theorem ffi_ba_alloc_ge_24 (len : Nat) : 24 ≤ baAllocBytes len :=
  Nat.le_trans (Nat.le_add_right 24 len) (align8_ge (24 + len))

private theorem ffi_ba_alloc_bounds {len : Nat} (h : len ≤ ffiBaMaxCap) :
    rtMinObjBytes ≤ baAllocBytes len ∧ baAllocBytes len < rtMaxObjBytes ∧
    24 ≤ baAllocBytes len ∧ baAllocBytes len ≤ 2 ^ 64 ∧
    baAllocBytes len ≤ 268435448 := by
  have h24 := ffi_ba_alloc_ge_24 len
  have hle := ffi_ba_alloc_le_max h
  exact ⟨Nat.le_trans (by decide) h24, Nat.lt_of_le_of_lt hle (by decide),
    h24, Nat.le_trans hle (by decide), hle⟩

private theorem ffi_ba_wrap_sz_toNat (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    (((24 + len + 7 &&& 18446744073709551608 : BitVec 64) + 16)).toNat =
      baAllocBytes len.toNat + 16 := by
  have hlt : baAllocBytes len.toNat + 16 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (ffi_ba_alloc_le_max h) 16) (by decide)
  rw [BitVec.toNat_add, ffi_ba_sz_mask_toNat len h, show (16 : BitVec 64).toNat = 16 from rfl,
    Nat.mod_eq_of_lt hlt]

private theorem ffi_nat_nlimbs_bv (len : BitVec 64) :
    ((len >>> 3) + 1#64) = BitVec.ofNat 64 (natSLimbCount len.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (2 ^ 3 : Nat) = 8 from rfl, show (1#64 : BitVec 64).toNat = 1 from rfl,
    BitVec.toNat_ofNat]
  rfl

private theorem ffi_nat_nlimbs_le {n : Nat} (h : n ≤ ffiNatMaxBytes) :
    natSLimbCount n ≤ ffiMpzMaxLimbs :=
  Nat.le_trans (Nat.add_le_add_right (Nat.div_le_div_right h) 1) (by decide)

private theorem ffi_nat_alloc_eq {n : Nat} (hgt : 7 < n) :
    natSAllocBytes n = 16 + 8 * natSLimbCount n := by
  unfold natSAllocBytes; rw [ite_eq_right (Nat.not_le_of_gt hgt)]

private theorem ffi_nat_alloc_le {n : Nat} (hgt : 7 < n) (hmax : n ≤ ffiNatMaxBytes) :
    natSAllocBytes n ≤ 268435448 := by
  rw [ffi_nat_alloc_eq hgt]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (ffi_nat_nlimbs_le hmax)) 16)
    (by decide)

private theorem ffi_nat_sz_bv (len : BitVec 64) (hgt : 7 < len.toNat) :
    ((16 : BitVec 64) + (8 : BitVec 64) * ((len >>> 3) + (1 : BitVec 64))) =
      BitVec.ofNat 64 (natSAllocBytes len.toNat) := by
  rw [show (1 : BitVec 64) = 1#64 from rfl, ffi_nat_nlimbs_bv, ffi_nat_alloc_eq hgt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (16 : BitVec 64).toNat = 16 from rfl,
    show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mul_mod_mod, Nat.add_mod_mod]

private theorem ffi_nat_sz_toNat (len : BitVec 64) (hmax : len.toNat ≤ ffiNatMaxBytes)
    (hgt : 7 < len.toNat) :
    ((16 : BitVec 64) + (8 : BitVec 64) * ((len >>> 3) + (1 : BitVec 64))).toNat =
      natSAllocBytes len.toNat := by
  rw [ffi_nat_sz_bv len hgt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ffi_nat_alloc_le hgt hmax) (by decide))]

private theorem ffi_nat_wrap_sz_toNat (len : BitVec 64) (hmax : len.toNat ≤ ffiNatMaxBytes)
    (hgt : 7 < len.toNat) :
    ((16 : BitVec 64) + (8 : BitVec 64) * ((len >>> 3) + (1 : BitVec 64)) +
      (16 : BitVec 64)).toNat = natSAllocBytes len.toNat + 16 := by
  have hlt : natSAllocBytes len.toNat + 16 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (ffi_nat_alloc_le hgt hmax) 16) (by decide)
  rw [BitVec.toNat_add, ffi_nat_sz_toNat len hmax hgt,
    show (16 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt hlt]

private theorem boxNat_and1_shr1 {val : Nat} (hsmall : val < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * val + 1) &&& 1#64) = 1#64 ∧
    (BitVec.ofNat 64 (2 * val + 1) >>> 1) = BitVec.ofNat 64 val := by
  have h2lt : 2 * val + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_pred_of_lt hsmall)) 1)
      (by decide)
  have hlt64 : val < 2 ^ 64 := Nat.lt_trans hsmall (by decide)
  refine ⟨by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by decide : 1 < 2)], ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mod_eq_of_lt h2lt, Nat.mod_eq_of_lt hlt64,
    Nat.mul_add_div (by decide : 0 < 2), show 1 / 2 = 0 from rfl, Nat.add_zero]

private theorem bv8_zext_to_ofNat64 (b : UInt8) :
    (BitVec.ofNat 8 b.toNat).zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt,
    Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide))]

private theorem region_pop_u8 {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < n) (hn : n ≤ 2 ^ 64) (hm : (region a n ⋆ R) m) :
    ∃ b : BitVec 8, (cell (t := i8) a b ⋆ region (a + 1#64) (n - 1) ⋆ R) m := by
  have heq : 1 + (n - 1) = n := Nat.add_sub_of_le hpos
  rw [← heq, region_split (heq.symm ▸ hn)] at hm
  obtain ⟨m12, mR, rfl, hdR, h12, hR⟩ := sep_iff.mp hm
  obtain ⟨m1, m2, rfl, hd12, h1, h2⟩ := sep_iff.mp h12
  obtain ⟨b, hb⟩ := region_to_cell_bits (b := 1) h1
  refine ⟨b, fperm% (sep_iff.mpr ⟨m1.union m2, mR, rfl, hdR,
    sep_iff.mpr ⟨m1, m2, rfl, hd12, hb, h2⟩, hR⟩)⟩

private theorem cell_i8_0_eq (a : BitVec 64) : cell (t := i8) a 0#8 = bytes a [(0 : UInt8)] := rfl
private theorem cell_i8_1_eq (a : BitVec 64) : cell (t := i8) a 1#8 = bytes a [(1 : UInt8)] := rfl

private theorem bytes_snoc_u8 {a : BitVec 64} {bs : List UInt8} {c : UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : bs.length + 1 ≤ 2 ^ 64)
    (hm : ((bytes a bs ⋆ bytes (a + BitVec.ofNat 64 bs.length) [c]) ⋆ R) m) :
    (bytes a (bs ++ [c]) ⋆ R) m := by
  rw [bytes_append a bs [c] (by rw [List.length_singleton]; exact hfit)]
  exact hm

private theorem sep_comm_l (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep_ba_st3 {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (hm : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G)) m) :
    (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ G)) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l A C, sep_comm_l B C, sep_comm_l B A] at hm; exact hm

private theorem sep_mpz_copy_pre {A B R1 RT SRC FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (B ⋆ (A ⋆ R1 ⋆ RT ⋆ SRC ⋆ FR)) m) :
    (SRC ⋆ R1 ⋆ (A ⋆ B ⋆ RT ⋆ FR)) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l RT SRC, sep_comm_l R1 SRC, sep_comm_l A SRC, sep_comm_l B SRC,
    sep_comm_l A R1, sep_comm_l B R1, sep_comm_l B A] at hm; exact hm

private theorem sep_mpz_pop_init {SRC BS REG A B RT FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (SRC ⋆ BS ⋆ REG ⋆ (A ⋆ B ⋆ RT ⋆ FR)) m) :
    (REG ⋆ (BS ⋆ A ⋆ B ⋆ RT ⋆ SRC ⋆ FR)) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l BS REG, sep_comm_l SRC REG, sep_comm_l SRC BS,
    sep_comm_l SRC A, sep_comm_l SRC B, sep_comm_l SRC RT] at hm; exact hm

private theorem sep_mpz_pad_fold {CELL REG BS A B RT SRC FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (CELL ⋆ (REG ⋆ (BS ⋆ A ⋆ B ⋆ RT ⋆ SRC ⋆ FR))) m) :
    ((BS ⋆ CELL) ⋆ (REG ⋆ A ⋆ B ⋆ RT ⋆ SRC ⋆ FR)) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l CELL REG, sep_comm_l CELL BS, sep_comm_l REG BS, sep_comm_l REG CELL] at hm
  exact hm

private theorem sep_mpz_pad_unfold {BS REG A B RT SRC FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (BS ⋆ (REG ⋆ A ⋆ B ⋆ RT ⋆ SRC ⋆ FR)) m) :
    (BS ⋆ REG ⋆ A ⋆ B ⋆ RT ⋆ SRC ⋆ FR) m := by
  simp only [sep_assoc] at hm ⊢; exact hm

private theorem sep_mpz_pad_pop {BS REG A B RT SRC FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (BS ⋆ REG ⋆ A ⋆ B ⋆ RT ⋆ SRC ⋆ FR) m) :
    (REG ⋆ (BS ⋆ A ⋆ B ⋆ RT ⋆ SRC ⋆ FR)) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l BS REG] at hm; exact hm

private theorem sep_mpz_finish {BS A B RT SRC FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (BS ⋆ emp ⋆ A ⋆ B ⋆ RT ⋆ SRC ⋆ FR) m) :
    (RT ⋆ (A ⋆ B ⋆ BS) ⋆ SRC ⋆ FR) m := by
  simp only [sep_assoc, sep_emp] at hm ⊢
  rw [sep_comm_l B RT, sep_comm_l A RT, sep_comm_l BS RT,
    sep_comm_l BS A, sep_comm_l BS B] at hm; exact hm

private theorem sep_ba_copy_pre {A B C REG RT SRC FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (C ⋆ (A ⋆ B ⋆ REG ⋆ RT ⋆ SRC ⋆ FR)) m) :
    (SRC ⋆ REG ⋆ (A ⋆ B ⋆ C ⋆ RT ⋆ FR)) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l RT SRC, sep_comm_l REG SRC, sep_comm_l B SRC, sep_comm_l A SRC, sep_comm_l C SRC,
    sep_comm_l B REG, sep_comm_l A REG, sep_comm_l C REG, sep_comm_l C A, sep_comm_l C B] at hm
  exact hm

private theorem sep_ba_nil_fold {A B C REG RT SRC FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (C ⋆ (A ⋆ B ⋆ REG ⋆ RT ⋆ SRC ⋆ FR)) m) :
    (A ⋆ B ⋆ C ⋆ REG ⋆ (RT ⋆ SRC ⋆ FR)) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l C A, sep_comm_l C B] at hm; exact hm

/-! ## 2. Bump-Arena Scratch WPs (`get_end`, `carve_scratch`, `restore_scratch`) -/

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_get_end`. -/
public theorem lcnf_ffi_get_end_wp (Γ : Env) :
    ∀ xs m Q X, ffiGetEndSpec xs m Q X →
      Func.wp Γ lcnf_ffi_get_end_body xs m Q X := by
  intro ⟨rt, ⟨⟩⟩ m Q X ⟨st, R, hm, hQ⟩
  dsimp only [Func.wp, lcnf_ffi_get_end_body]
  exact wp_step_add ⟨st.hdr.s_end, LcnfC0Rt.load_s_end (RtCommon.rtC0Inv_hdr_focus hm),
    wp_step_ret hQ⟩

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_carve_scratch`. -/
public theorem lcnf_ffi_carve_scratch_wp (Γ : Env) :
    ∀ xs m Q X, ffiCarveScratchSpec xs m Q X →
      Func.wp Γ lcnf_ffi_carve_scratch_body xs m Q X := by
  intro ⟨rt, reqBytes, ⟨⟩⟩ m Q X ⟨st, R, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_carve_scratch_body]
  by_cases h0 : reqBytes = 0#64
  · have hnotOk : ¬ ffiCarveOk st reqBytes := fun h => h.1 h0
    rw [dite_eq_right hnotOk] at hPost
    exact wp_step_cmp_jnz_t (bv_beq_true h0) (wp_step_ret hPost)
  · refine wp_step_cmp_jnz_f (bv_beq_false h0) ?_
    by_cases hgt : 2 ^ 64 - 8 < reqBytes.toNat
    · have hnotOk : ¬ ffiCarveOk st reqBytes := fun h => Nat.not_le_of_gt hgt h.2.1
      rw [dite_eq_right hnotOk] at hPost
      exact wp_step_cmp_jnz_t
        (bv_ult_true (show (18446744073709551608#64 : BitVec 64).toNat < reqBytes.toNat from hgt))
        (wp_step_ret hPost)
    · have hhi : reqBytes.toNat ≤ 2 ^ 64 - 8 := Nat.le_of_not_lt hgt
      refine wp_step_cmp_jnz_f
        (bv_ult_false (show reqBytes.toNat ≤ (18446744073709551608#64 : BitVec 64).toNat from hhi))
        ?_
      refine wp_load_rt_cur_end hm (wp_step_and (wp_step_add (wp_step_and ?_)))
      have hwcapBv : ((reqBytes + 7#64) &&& 0xfffffffffffffff8#64) =
          BitVec.ofNat 64 (ffiCarveWcap reqBytes) := ffiCarveWcap_bv_eq hhi
      have hwcapLt : ffiCarveWcap reqBytes < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (align8_le_add7 reqBytes.toNat)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_right hhi 7) (by decide))
      have hwcapToNat :
          (BitVec.ofNat 64 (ffiCarveWcap reqBytes)).toNat = ffiCarveWcap reqBytes := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt]
      by_cases hcur : (ffiCarveWend st.hdr.s_end).toNat < st.hdr.s_cur.toNat
      · have hnotOk : ¬ ffiCarveOk st reqBytes := fun h => Nat.not_le_of_gt hcur h.2.2.1
        rw [dite_eq_right hnotOk] at hPost
        exact wp_step_cmp_jnz_t (bv_ult_true hcur) (wp_step_ret hPost)
      · have hcurLe : st.hdr.s_cur.toNat ≤ (ffiCarveWend st.hdr.s_end).toNat :=
          Nat.le_of_not_lt hcur
        refine wp_step_cmp_jnz_f (bv_ult_false hcurLe) (wp_step_sub ?_)
        have hdiffToNat : (ffiCarveWend st.hdr.s_end - st.hdr.s_cur).toNat =
            (ffiCarveWend st.hdr.s_end).toNat - st.hdr.s_cur.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcurLe)
        by_cases hfit : ffiCarveWcap reqBytes ≤
            (ffiCarveWend st.hdr.s_end).toNat - st.hdr.s_cur.toNat
        · have hok : ffiCarveOk st reqBytes := ⟨h0, hhi, hcurLe, hfit⟩
          rw [dite_eq_left hok] at hPost
          have hprops := ffiCarveWptr_props hok
          have hsplit := rtC0Inv_carve_top_split hok
          have hwcapGe : reqBytes.toNat ≤ ffiCarveWcap reqBytes := align8_ge reqBytes.toNat
          have huleF : (ffiCarveWend st.hdr.s_end - st.hdr.s_cur).ult
              ((reqBytes + 7#64) &&& 0xfffffffffffffff8#64) = false := by
            rw [hwcapBv]; exact bv_ult_false (by rw [hdiffToNat, hwcapToNat]; exact hfit)
          refine wp_step_cmp_jnz_f huleF (wp_step_sub (wp_step_add ?_))
          have hst :=
            LcnfC0Rt.store_s_end (ffiCarveWptr st reqBytes) (RtCommon.rtC0Inv_hdr_focus hm)
          dsimp only [Arg.val, vals]
          rw [show (7 : BitVec 64) = 7#64 from rfl,
            show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl, hwcapBv]
          refine ⟨hst.1, wp_step_ret ?_⟩
          refine hPost _ hprops.2.2.2.2.2.1 hprops.2.2.2.2.2.2.1 hwcapGe hsplit.2.2 rfl ?_
          have hm' := hst.2
          rw [hsplit.1] at hm'
          unfold rtC0Inv
          change (array64 rt st.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
            array64 (rt + 33024#64) st.freeList ⋆ LcnfC0Rt.At rt { st.hdr with s_end := _ } ⋆
            array64 st.hdr.s_work st.workBuf ⋆ smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
            largeFreeList st.hdr.s_large_free st.largeNodes ⋆
            region st.hdr.s_cur (st.withEnd (ffiCarveWptr st reqBytes) hprops.2.2.2.2.1).rem ⋆
            region (ffiCarveWptr st reqBytes) (ffiCarveWcap reqBytes) ⋆
            region (ffiCarveWend st.hdr.s_end)
              (st.hdr.s_end.toNat - (ffiCarveWend st.hdr.s_end).toNat) ⋆ R)
            (storeMem m i64 (rt + 33560) (ffiCarveWptr st reqBytes))
          fperm hm'
        · have hnotOk : ¬ ffiCarveOk st reqBytes := fun h => hfit h.2.2.2
          rw [dite_eq_right hnotOk] at hPost
          have hultT : (ffiCarveWend st.hdr.s_end - st.hdr.s_cur).ult
              ((reqBytes + 7#64) &&& 0xfffffffffffffff8#64) = true := by
            rw [hwcapBv]
            exact bv_ult_true (by rw [hdiffToNat, hwcapToNat]; exact Nat.lt_of_not_le hfit)
          exact wp_step_cmp_jnz_t hultT (wp_step_ret hPost)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_restore_scratch`. -/
public theorem lcnf_ffi_restore_scratch_wp (Γ : Env) :
    ∀ xs m Q X, ffiRestoreScratchSpec xs m Q X →
      Func.wp Γ lcnf_ffi_restore_scratch_body xs m Q X := by
  intro ⟨rt, savedEnd, ⟨⟩⟩ m Q X
    ⟨stMid, wptr, wend, wcap, tailPad, R, hMidEnd, hadd1, hnat1, hnat2, hm, hk⟩
  dsimp only [Func.wp, lcnf_ffi_restore_scratch_body]
  have hmerge := rtC0Inv_restore_top_merge (st := stMid) hMidEnd hadd1 hnat1 hnat2
  have hle : stMid.hdr.s_cur.toNat ≤ savedEnd.toNat := by
    have h1 : stMid.hdr.s_cur.toNat ≤ wptr.toNat := hMidEnd ▸ stMid.curLeEnd
    have h2 : wptr.toNat ≤ wend.toNat := hnat1 ▸ Nat.le_add_right wptr.toNat wcap
    have h3 : wend.toNat ≤ savedEnd.toNat := hnat2 ▸ Nat.le_add_right wend.toNat tailPad
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  refine wp_step_add ?_
  have hst := LcnfC0Rt.store_s_end savedEnd
    (RtCommon.rtC0Inv_hdr_focus (R := region wptr wcap ⋆ region wend tailPad ⋆ R) (fperm% hm))
  refine ⟨hst.1, wp_step_ret ?_⟩
  refine hk (stMid.withEnd savedEnd hle) _
    (stMid.withEnd_preservesMetaExceptEnd savedEnd hle) rfl hmerge.2.1 ?_
  have hm1 : (LcnfC0Rt.At rt (stMid.withEnd savedEnd hle).hdr ⋆
      array64 rt stMid.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff) stMid.globals ⋆
      array64 (rt + 33024#64) stMid.freeList ⋆ array64 stMid.hdr.s_work stMid.workBuf ⋆
      smallPoolsAt stMid.freeList stMid.smallPools rtNumClasses ⋆
      largeFreeList stMid.hdr.s_large_free stMid.largeNodes ⋆
      (region stMid.hdr.s_cur stMid.rem ⋆ region wptr wcap ⋆ region wend tailPad) ⋆ R)
      (storeMem m i64 (rt + 33560) savedEnd) := by
    fperm hst.2
  rw [hmerge.1] at hm1
  unfold rtC0Inv
  dsimp only [Arg.val]
  fperm hm1

/-! ## 3. `ByteArray` & `FfiRes.ok` WPs (`ba_ptr`, `ba_len`, `mk_ok`, `ba_of_bytes`, `wrap_ok`) -/

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_ptr`. -/
public theorem lcnf_ffi_ba_ptr_wp (Γ : Env) :
    ∀ xs m Q X, ffiBaPtrSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_ptr_body xs m Q X := by
  intro ⟨ba, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lcnf_ffi_ba_ptr_body, ffiBaPtrSpec] at hQ ⊢
  exact wp_step_add (wp_step_ret hQ)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_len`. -/
public theorem lcnf_ffi_ba_len_wp (Γ : Env) :
    ∀ xs m Q X, ffiBaLenSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_len_body xs m Q X := by
  intro ⟨ba, ⟨⟩⟩ m Q X ⟨baObj, R, haddr, hcanon, hm, hQ⟩
  subst haddr
  dsimp only [Func.wp, lcnf_ffi_ba_len_body]
  rw [lcnfObjMem_sarray_eq hcanon.2.2.2.2.2.1] at hm
  refine wp_step_add (wp_ld64 rfl (fperm% hm :
    (cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
      (cell64 baObj.addr baObj.header ⋆ cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
        bytes (baObj.addr + 24#64) baObj.scalarData ⋆
        region (baObj.addr + BitVec.ofNat 64 (24 + baObj.scalarData.length))
          (baObj.totalBytes - (24 + baObj.scalarData.length)) ⋆ R)) m) (wp_step_ret ?_))
  dsimp only [Arg.val, vals]
  rw [hcanon.2.2.2.2.2.2.1]
  exact hQ

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_mk_ok`. -/
public theorem lcnf_ffi_mk_ok_wp (Γ : Env) (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, ffiMkOkSpec xs m Q X →
      Func.wp Γ lcnf_ffi_mk_ok_body xs m Q X := by
  intro ⟨rt, val, ⟨⟩⟩ m Q X ⟨st, R, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_mk_ok_body]
  refine wp_load_rt_cur_end hm ?_
  by_cases hrem : 16 ≤ st.rem
  · rw [ite_eq_left hrem] at hPost
    refine wp_check_rem_ok hrem (wp_call_of_spec _ _ (hAlloc _ _ _ _ ?_))
    dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
    refine ⟨st, R, by decide, by decide, by decide, Or.inr hrem, hm,
      fun p st' m1 hp0 hp8 hpr hremLe hremLo hm1 => ?_⟩
    rw [show align8 (BitVec.toNat 16) = 16 by decide] at hm1
    obtain ⟨w0, w1, hp2⟩ := region_to_2cells_rem_ffi (by decide) (by decide)
      (fperm% hm1 : (region p 16 ⋆ (rtC0Inv rt st' ⋆ R)) m1)
    rw [Nat.sub_self, region_zero] at hp2
    refine wp_st64 rfl (fperm% hp2 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ rtC0Inv rt st' ⋆ R)) m1)
      fun m2 hm2 => wp_step_add ?_
    refine wp_st64 rfl
      (fperm% hm2 : (cell64 (p + 8#64) w1 ⋆ (cell64 p ffiResOkHeader ⋆ rtC0Inv rt st' ⋆ R)) m2)
      fun m3 hm3 => wp_step_ret ?_
    refine hPost p st' m3 hp0 hp8 hpr hremLe hremLo (mkFfiResOkObj_canon hp0 hp8) ?_
    dsimp only [Arg.val] at hm3
    rw [lcnfObjMem_mkFfiResOkObj]
    fperm hm3
  · rw [ite_eq_right hrem] at hPost
    exact wp_check_rem_fail (Nat.lt_of_not_le hrem) (wp_step_ret hPost)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_of_bytes`. -/
public theorem lcnf_ffi_ba_of_bytes_wp (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec)
    (hCopy : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec) :
    ∀ xs m Q X, ffiBaOfBytesSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_of_bytes_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_ba_of_bytes_body]
  by_cases hcap : len.toNat ≤ ffiBaMaxCap
  · refine wp_step_cmp_jnz_f (bv_ult_false hcap) ?_
    refine wp_load_rt_cur_end (fperm% hm : (rtC0Inv rt st ⋆ (bytes srcPtr srcData ⋆ R)) m)
      (wp_step_add (wp_step_add (wp_step_and ?_)))
    have hbaEq := ffi_ba_sz_mask_toNat len hcap
    by_cases hrem : baAllocBytes len.toNat ≤ st.rem
    · rw [ite_eq_left ⟨hcap, hrem⟩] at hPost
      have hbounds := ffi_ba_alloc_bounds hcap
      have hid : align8 (baAllocBytes len.toNat) = baAllocBytes len.toNat :=
        align8_idemp (24 + len.toNat)
      refine wp_check_rem_ok (by dsimp only [Arg.val]; rw [hbaEq]; exact hrem)
        (wp_call_of_spec _ _ (hAlloc _ _ _ _ ?_))
      dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
      rw [hbaEq, hid]
      refine ⟨st, bytes srcPtr srcData ⋆ R, hbounds.2.2.2.2, hbounds.1, hbounds.2.1, Or.inr hrem,
        fperm% hm, fun p st' m1 hp0 hp8 hpr hremLe hremLo hm1 => ?_⟩
      obtain ⟨w0, w1, w2, hp3⟩ := region_to_3cells_rem hbounds.2.2.1 hbounds.2.2.2.1
        (fperm% hm1 : (region p (baAllocBytes len.toNat) ⋆
          (rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R)) m1)
      have hlenbv : BitVec.ofNat 64 srcData.length = len := by
        rw [hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hbaCan : BaCanon (mkBaObj p 1#32 len.toNat srcData) :=
        mkBaObj_canon hp0 hp8 (by decide) (Nat.le_of_eq hlen) hcap
      refine wp_st64 rfl
        (fperm% hp3 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
          region (p + 24#64) (baAllocBytes len.toNat - 24) ⋆ rtC0Inv rt st' ⋆
          bytes srcPtr srcData ⋆ R)) m1)
        fun m2 hm2 => wp_step_add ?_
      dsimp only [Arg.val] at hm2
      refine wp_st64 rfl
        (fperm% hm2 : (cell64 (p + 8#64) w1 ⋆ (cell64 p baHeaderWord ⋆ cell64 (p + 16#64) w2 ⋆
          region (p + 24#64) (baAllocBytes len.toNat - 24) ⋆ rtC0Inv rt st' ⋆
          bytes srcPtr srcData ⋆ R)) m2)
        fun m3 hm3 => wp_step_add ?_
      dsimp only [Arg.val] at hm3
      rw [show (8 : BitVec 64) = 8#64 from rfl] at hm3
      refine wp_st64 (addr := p + 16#64) rfl (sep_ba_st3 hm3) fun m4 hm4 => ?_
      dsimp only [Arg.val] at hm4
      refine wp_join0
        (fun mJ => (rtC0Inv rt st' ⋆ lcnfObjMem (mkBaObj p 1#32 len.toNat srcData) ⋆
          bytes srcPtr srcData ⋆ R) mJ)
        (fun _ mJ hmJ => wp_step_ret (hPost p st' mJ hp0 hp8 hpr hremLe hremLo hbaCan hmJ))
        (fun J hJ => ?_)
      by_cases hpos : 0 < len.toNat
      · refine wp_step_cmp_jnz_t (bv_ult_true hpos) (wp_step_add ?_)
        refine wp_call_of_spec _ _ (hCopy _ _ _ _ ?_)
        dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
        refine ⟨srcData, baAllocBytes len.toNat - 24,
          cell64 p baHeaderWord ⋆ cell64 (p + 8#64) len ⋆ cell64 (p + 16#64) len ⋆
            rtC0Inv rt st' ⋆ R,
          hlen, Nat.le_sub_of_add_le' (align8_ge (24 + len.toNat)),
          Nat.le_trans (Nat.sub_le _ _) hbounds.2.2.2.1,
          by rw [show (24 : BitVec 64) = 24#64 from rfl]; exact sep_ba_copy_pre hm4,
          fun m5 hm5 => ?_⟩
        refine wp_step_jump (hJ m5 ?_)
        have hmObj := mkBaObj_mem_of_parts (r := p) (cap := len.toNat) (data := srcData)
          (R := rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) (by
            rw [hlenbv, hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            rw [show (24 : BitVec 64) = 24#64 from rfl] at hm5
            fperm hm5)
        fperm hmObj
      · have hlen0 : len.toNat = 0 := Nat.eq_zero_of_not_pos hpos
        have hnil : srcData = [] := List.eq_nil_of_length_eq_zero (hlen.trans hlen0)
        subst hnil
        refine wp_step_cmp_jnz_f (bv_ult_false (hlen0 ▸ Nat.le_refl 0)) (wp_step_jump (hJ m4 ?_))
        have hlenZ : len = 0#64 := BitVec.eq_of_toNat_eq hlen0
        have hmObj := mkBaObj_mem_of_parts (r := p) (cap := len.toNat) (data := [])
          (R := rtC0Inv rt st' ⋆ bytes srcPtr [] ⋆ R) (by
            rw [List.length_nil, Nat.sub_zero, BitVec.add_zero, bytes_nil_eq, sep_emp,
              BitVec.ofNat_toNat, BitVec.setWidth_eq,
              show (0#64 : BitVec 64) = len from hlenZ.symm]
            exact sep_ba_nil_fold hm4)
        fperm hmObj
    · rw [ite_eq_right (fun h => hrem h.2)] at hPost
      exact wp_check_rem_fail
        (by dsimp only [Arg.val]; rw [hbaEq]; exact Nat.lt_of_not_le hrem)
        (wp_step_ret hPost)
  · rw [ite_eq_right (fun h => hcap h.1)] at hPost
    exact wp_step_cmp_jnz_t (bv_ult_true (Nat.lt_of_not_le hcap)) (wp_step_ret hPost)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_wrap_ok`. -/
public theorem lcnf_ffi_ba_wrap_ok_wp (Γ : Env)
    (hBaOfBytes : Γ.Has "lcnf_ffi_ba_of_bytes" ffiBaOfBytesSpec)
    (hMkOk : Γ.Has "lcnf_ffi_mk_ok" ffiMkOkSpec) :
    ∀ xs m Q X, ffiBaWrapOkSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_wrap_ok_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_ba_wrap_ok_body]
  by_cases hcap : len.toNat ≤ ffiBaMaxCap
  · refine wp_step_cmp_jnz_f (bv_ult_false hcap) ?_
    refine wp_load_rt_cur_end (fperm% hm : (rtC0Inv rt st ⋆ (bytes srcPtr srcData ⋆ R)) m)
      (wp_step_add (wp_step_add (wp_step_and ?_)))
    have hsum := ffi_ba_wrap_sz_toNat len hcap
    by_cases hrem : baAllocBytes len.toNat + 16 ≤ st.rem
    · rw [ite_eq_left ⟨hcap, hrem⟩] at hPost
      refine wp_step_cmp_jnz_f (bv_ult_false st.curLeEnd) (wp_step_add (wp_step_sub ?_))
      refine wp_step_cmp_jnz_f
        (bv_ult_false (by dsimp only [Arg.val]; rw [rt_rem_eq_sub_toNat, hsum]; exact hrem)) ?_
      refine wp_call_of_spec _ _ (hBaOfBytes _ _ _ _ ?_)
      dsimp only [ffiBaOfBytesSpec, vals, Tup.map, Arg.val]
      refine ⟨st, srcData, R, hlen, hm, ?_⟩
      rw [ite_eq_left ⟨hcap, Nat.le_trans (Nat.le_add_right _ 16) hrem⟩]
      intro ba st1 m1 hba0 hba8 hpr1 hrem1Le hrem1Lo hbaCanon hm1
      refine wp_call_of_spec _ _ (hMkOk _ _ _ _ ?_)
      dsimp only [ffiMkOkSpec, vals, Tup.map, Arg.val]
      refine ⟨st1, lcnfObjMem (mkBaObj ba 1#32 len.toNat srcData) ⋆ bytes srcPtr srcData ⋆ R,
        fperm% hm1, ?_⟩
      have h16 : 16 ≤ st1.rem :=
        Nat.le_trans (Nat.le_sub_of_add_le' hrem) hrem1Lo
      rw [ite_eq_left h16]
      intro p st2 m2 hp0 hp8 hpr2 hrem2Le hrem2Lo hokCanon hm2
      refine wp_step_ret (hPost p ba st2 m2 hp0 hp8 hba0 hba8 (hpr1.trans hpr2)
        (Nat.le_trans hrem2Le hrem1Le)
        (Nat.le_trans (by rw [← Nat.sub_sub]; exact Nat.sub_le_sub_right hrem1Lo 16) hrem2Lo)
        hbaCanon hokCanon (fperm% hm2))
    · rw [ite_eq_right (fun h => hrem h.2)] at hPost
      refine wp_step_cmp_jnz_f (bv_ult_false st.curLeEnd) (wp_step_add (wp_step_sub ?_))
      exact wp_step_cmp_jnz_t
        (bv_ult_true (by dsimp only [Arg.val]; rw [rt_rem_eq_sub_toNat, hsum]
                         exact Nat.lt_of_not_le hrem))
        (wp_step_ret hPost)
  · rw [ite_eq_right (fun h => hcap h.1)] at hPost
    exact wp_step_cmp_jnz_t (bv_ult_true (Nat.lt_of_not_le hcap)) (wp_step_ret hPost)

/-! ## 4. Sentineled-`Nat` Inspection WPs (`sentinel_byte_idx`, `nat_bytes_len`, `nat_bytes_ptr`) -/

private theorem bv64_shr_byte_nat (w : BitVec 64) {k : BitVec 64} (hk : k.toNat < 8) :
    (w >>> ((8#64 * k).toNat % 64) &&& 255#64) =
      BitVec.ofNat 64 ((w.toNat / 2 ^ (8 * k.toNat)) % 256) := by
  have h8k64 : 8 * k.toNat < 64 := Nat.mul_lt_mul_of_pos_left hk (by decide)
  have hsh : (8#64 * k).toNat % 64 = 8 * k.toNat := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans h8k64 (by decide)), Nat.mod_eq_of_lt h8k64]
  apply BitVec.eq_of_toNat_eq
  rw [hsh, BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (2 ^ 8 : Nat) = 256 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem bv64_byte_log2_gt_zero {w : BitVec 64} (hne : w ≠ 0#64) {k : Nat}
    (hgt : w.toNat.log2 / 8 < k) : (w.toNat / 2 ^ (8 * k)) % 256 = 0 := by
  have hnz : w.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hlt : w.toNat < 2 ^ (w.toNat.log2 + 1) := (Nat.log2_lt hnz).mp (Nat.lt_succ_self _)
  have hle8 : w.toNat.log2 + 1 ≤ 8 * k := by
    have h1 : w.toNat.log2 < 8 * (w.toNat.log2 / 8 + 1) := by
      rw [Nat.mul_succ]
      have hd := Nat.div_add_mod w.toNat.log2 8
      have hm := Nat.mod_lt w.toNat.log2 (by decide : 0 < 8)
      conv => lhs; rw [← hd]
      exact Nat.add_lt_add_left hm _
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 8 hgt)
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle8)),
    Nat.zero_mod]

private theorem bv64_byte_log2_top_props {w : BitVec 64} (hne : w ≠ 0#64) :
    let t := w.toNat.log2 / 8
    t < 8 ∧
    (w.toNat / 2 ^ (8 * t)) % 256 ≠ 0 ∧
    ((w.toNat / 2 ^ (8 * t)) % 256 = 1 ↔ w.toNat.log2 % 8 = 0) := by
  have hnz : w.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hlogLt64 : w.toNat.log2 < 64 := (Nat.log2_lt hnz).mpr w.isLt
  have htLt : w.toNat.log2 / 8 < 8 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr hlogLt64
  have hlo : 2 ^ w.toNat.log2 ≤ w.toNat := (Nat.le_log2 hnz).mp (Nat.le_refl _)
  have hhi : w.toNat < 2 ^ (w.toNat.log2 + 1) := (Nat.log2_lt hnz).mp (Nat.lt_succ_self _)
  have hpowLo : 2 ^ (8 * (w.toNat.log2 / 8)) ≤ 2 ^ w.toNat.log2 :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_div_le w.toNat.log2 8)
  have hle8 : w.toNat.log2 + 1 ≤ 8 * (w.toNat.log2 / 8) + 8 := by
    have hd := Nat.div_add_mod w.toNat.log2 8
    conv => lhs; rw [← hd]
    exact Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 8)) _
  have hpowHi : 2 ^ (w.toNat.log2 + 1) ≤ 2 ^ (8 * (w.toNat.log2 / 8) + 8) :=
    Nat.pow_le_pow_right (by decide) hle8
  have hmulPow : 2 ^ (8 * (w.toNat.log2 / 8) + 8) = 2 ^ (8 * (w.toNat.log2 / 8)) * 256 := by
    rw [Nat.pow_add]
  have hdivGe1 : 1 ≤ w.toNat / 2 ^ (8 * (w.toNat.log2 / 8)) :=
    Nat.div_pos (Nat.le_trans hpowLo hlo) (Nat.two_pow_pos _)
  have hdivLt256 : w.toNat / 2 ^ (8 * (w.toNat.log2 / 8)) < 256 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hmulPow]
    exact Nat.lt_of_lt_of_le hhi hpowHi
  dsimp only
  rw [Nat.mod_eq_of_lt hdivLt256]
  refine ⟨htLt, Nat.ne_of_gt hdivGe1, ⟨fun h1 => ?_, fun hmod => ?_⟩⟩
  · have hlt2 : w.toNat < 2 ^ (8 * (w.toNat.log2 / 8) + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
      have hd := Nat.div_add_mod w.toNat (2 ^ (8 * (w.toNat.log2 / 8)))
      rw [h1, Nat.mul_one] at hd
      conv => lhs; rw [← hd]
      exact Nat.add_lt_add_left (Nat.mod_lt _ (Nat.two_pow_pos _)) _
    have hlogLe : w.toNat.log2 ≤ 8 * (w.toNat.log2 / 8) :=
      Nat.le_of_lt_succ ((Nat.log2_lt hnz).mpr hlt2)
    have hd := Nat.div_add_mod w.toNat.log2 8
    exact Nat.eq_zero_of_le_zero
      (Nat.le_of_add_le_add_left (a := 8 * (w.toNat.log2 / 8))
        (by rw [hd, Nat.add_zero]; exact hlogLe))
  · have hlogEq : 8 * (w.toNat.log2 / 8) = w.toNat.log2 := by
      have hd := Nat.div_add_mod w.toNat.log2 8; rw [hmod, Nat.add_zero] at hd; exact hd
    rw [hlogEq]
    have hdivLt2 : w.toNat / 2 ^ w.toNat.log2 < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_succ]; exact hhi
    exact Nat.le_antisymm (Nat.le_of_lt_succ hdivLt2) (Nat.div_pos hlo (Nat.two_pow_pos _))

private theorem sentinel_k_eq_target {w : BitVec 64} (hw0 : w ≠ 0#64) {k : BitVec 64}
    (htle : w.toNat.log2 / 8 ≤ k.toNat) (hk7 : k.toNat ≤ 7)
    (hneq0 : (w >>> ((8#64 * k).toNat % 64) &&& 255#64) ≠ 0#64) :
    k.toNat = w.toNat.log2 / 8 := by
  by_cases hgt : w.toNat.log2 / 8 < k.toNat
  · exfalso
    have hb := bv64_shr_byte_nat w (Nat.lt_succ_of_le hk7)
    rw [bv64_byte_log2_gt_zero hw0 hgt] at hb
    exact hneq0 hb
  · exact Nat.le_antisymm (Nat.le_of_not_lt hgt) htle

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_sentinel_byte_idx`. -/
public theorem lcnf_ffi_sentinel_byte_idx_wp (Γ : Env) :
    ∀ xs m Q X, ffiSentinelByteIdxSpec xs m Q X →
      Func.wp Γ lcnf_ffi_sentinel_byte_idx_body xs m Q X := by
  intro ⟨w, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lcnf_ffi_sentinel_byte_idx_body, ffiSentinelByteIdxSpec] at hQ ⊢
  by_cases hw0 : w = 0#64
  · refine wp_step_cmp_jnz_t (bv_beq_true hw0) (wp_step_ret ?_)
    rw [hw0, sentinelByteIdx, ite_eq_left rfl] at hQ; exact hQ
  · let target : Nat := w.toNat.log2 / 8
    have htProps := bv64_byte_log2_top_props hw0
    have htLt : target < 8 := htProps.1
    refine wp_step_cmp_jnz_f (bv_beq_false hw0) ?_
    refine wp_join_group
      (fun (kv : Tup Val [i64]) m' => m' = m ∧ kv.1.toNat = target)
      ?_ ?_
    · intro _ ⟨k, ⟨⟩⟩ m' ⟨hm', hkEq⟩
      subst m'; dsimp only [Blocks.get_here] at hkEq ⊢
      refine wp_step_mul (wp_step_lshr (wp_step_and ?_))
      have hbEq := bv64_shr_byte_nat w (hkEq.symm ▸ htLt)
      rw [hkEq] at hbEq
      by_cases hmod : w.toNat.log2 % 8 = 0
      · have h1 : (w >>> ((8#64 * k).toNat % 64) &&& 255#64) = 1#64 := by
          rw [hbEq, htProps.2.2.mpr hmod]
        refine wp_step_cmp_jnz_f (bv_bne_false h1) (wp_step_ret ?_)
        have hkbv : BitVec.ofNat 64 (sentinelByteIdx w) = k := by
          apply BitVec.eq_of_toNat_eq
          rw [sentinelByteIdx, ite_eq_right hw0, ite_eq_left hmod, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_trans htLt (by decide)), hkEq]
        rw [← hkbv]; exact hQ
      · have hne1 : (w >>> ((8#64 * k).toNat % 64) &&& 255#64) ≠ 1#64 := fun heq => by
          rw [hbEq] at heq
          have hv := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))] at hv
          exact hmod (htProps.2.2.mp hv)
        refine wp_step_cmp_jnz_t (bv_bne_true hne1) (wp_step_ret ?_)
        rw [sentinelByteIdx, ite_eq_right hw0, ite_eq_right hmod] at hQ; exact hQ
    · intro Jbrk hJbrk
      refine wp_while_state1 (proj := fun k : BitVec 64 => k) (μ := fun k => k.toNat)
        (Inv := fun k m' => m' = m ∧ target ≤ k.toNat ∧ k.toNat ≤ 7)
        (fun L hL => wp_step_jump (hL 7#64 m ⟨rfl, Nat.le_pred_of_lt htLt, by decide⟩))
        ?_
      intro L k m' ⟨hm', htle, hk7⟩ ih
      subst m'; dsimp only [Blocks.get_here]
      by_cases hkPos : 0 < k.toNat
      · refine wp_step_cmp_jnz_t (bv_ult_true hkPos) (wp_step_mul (wp_step_lshr (wp_step_and ?_)))
        by_cases hnzB : (w >>> ((8#64 * k).toNat % 64) &&& 255#64) ≠ 0#64
        · exact wp_step_cmp_jnz_t (bv_bne_true hnzB)
            (wp_step_jump (hJbrk (k, ()) m ⟨rfl, sentinel_k_eq_target hw0 htle hk7 hnzB⟩))
        · have hzB : (w >>> ((8#64 * k).toNat % 64) &&& 255#64) = 0#64 :=
            Classical.not_not.mp hnzB
          refine wp_step_cmp_jnz_f (bv_bne_false hzB) (wp_step_sub (wp_step_jump ?_))
          have hsub : (k - 1#64).toNat = k.toNat - 1 :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr hkPos)
          have hgt : target < k.toNat := by
            by_cases heqt : k.toNat = target
            · exfalso
              have hb := bv64_shr_byte_nat w (Nat.lt_succ_of_le hk7)
              rw [heqt, hzB] at hb
              have h0 := congrArg BitVec.toNat hb.symm
              rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
                Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))] at h0
              exact htProps.2.1 h0
            · exact Nat.lt_of_le_of_ne htle (Ne.symm heqt)
          exact ih (k - 1#64) m (by rw [hsub]; exact Nat.sub_lt hkPos Nat.one_pos)
            ⟨rfl, by rw [hsub]; exact Nat.le_pred_of_lt hgt,
              by rw [hsub]; exact Nat.le_trans (Nat.sub_le _ _) hk7⟩
      · have hk0 : k.toNat = 0 := Nat.eq_zero_of_not_pos hkPos
        exact wp_step_cmp_jnz_f (bv_ult_false (hk0 ▸ Nat.le_refl 0))
          (wp_step_jump (hJbrk (k, ()) m ⟨rfl, Nat.le_antisymm (hk0 ▸ Nat.zero_le _) htle⟩))

private theorem mpzMeta_shr32_of_obj (o : LcnfObj) (hcap : o.cap < 2 ^ 32)
    (harr : o.arrSize < 2 ^ 32) :
    (o.mpzMeta >>> 32) = BitVec.ofNat 64 o.arrSize := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have hm : o.mpzMeta = BitVec.ofNat 64 o.cap ||| (BitVec.ofNat 64 o.arrSize <<< 32) := rfl
  rw [hm]
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat]
  by_cases hi32 : i < 32
  · have hcf : o.cap.testBit (32 + i) = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hcap (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 32 i)))
    have h64 : 32 + i < 64 := Nat.add_lt_add_left hi32 32
    simp [Nat.lt_trans hi32 (by decide : 32 < 64), h64, hcf]
  · have hiGe : 32 ≤ i := Nat.le_of_not_lt hi32
    have haf : o.arrSize.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le harr (Nat.pow_le_pow_right (by decide) hiGe))
    have hnot : ¬ (32 + i < 64) := Nat.not_lt_of_ge (Nat.add_le_add_left hiGe 32)
    by_cases hi64 : i < 64 <;> simp [hi64, haf, hnot]

private theorem sentinelByteIdx_le_8 (w : BitVec 64) : sentinelByteIdx w ≤ 8 := by
  unfold sentinelByteIdx
  split
  · exact Nat.le_refl _
  · next hne =>
    have hnz : w.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    have hlog : w.toNat.log2 < 64 := (Nat.log2_lt hnz).mpr w.isLt
    split
    · exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr hlog)
    · exact Nat.le_refl _

private theorem sentinelByteIdx_tagged_iff {val : Nat} (hlt : val < 2 ^ 63) :
    let k := sentinelByteIdx (BitVec.ofNat 64 val)
    match bytesOfNatS val with
    | some bs => k < 8 ∧ k = bs.length
    | none => 8 ≤ k := by
  by_cases h0 : val = 0
  · subst h0; simp [sentinelByteIdx, bytesOfNatS]
  · have hpos : 0 < val := Nat.pos_of_ne_zero h0
    have hlt64 : val < 2 ^ 64 := Nat.lt_trans hlt (by decide)
    have htoNat : (BitVec.ofNat 64 val).toNat = val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hbv : BitVec.ofNat 64 val ≠ 0#64 := fun h =>
      h0 (htoNat.symm.trans (congrArg BitVec.toNat h))
    have hlogLt : val.log2 < 63 := (Nat.log2_lt h0).mpr hlt
    unfold sentinelByteIdx bytesOfNatS
    rw [ite_eq_right hbv, htoNat]
    by_cases hmod : val.log2 % 8 = 0
    · rw [ite_eq_left hmod, ite_eq_left ⟨hpos, hmod⟩]
      exact ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr (Nat.lt_trans hlogLt (by decide)),
        (natToBytesLE_length _ _).symm⟩
    · have hnot : ¬ (0 < val ∧ val.log2 % 8 = 0) := fun ⟨_, hm⟩ => hmod hm
      rw [ite_eq_right hmod, ite_eq_right hnot]; exact Nat.le_refl _

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_bytes_len`. -/
public theorem lcnf_ffi_nat_bytes_len_wp (Γ : Env)
    (hSent : Γ.Has "lcnf_ffi_sentinel_byte_idx" ffiSentinelByteIdxSpec) :
    ∀ xs m Q X, ffiNatBytesLenSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_bytes_len_body xs m Q X := by
  intro ⟨a, ⟨⟩⟩ m Q X ⟨val, objs, R, hrep, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_nat_bytes_len_body]
  by_cases hsmall : val < 2 ^ 63
  · rw [RtNatRep, ite_eq_left hsmall] at hrep
    subst hrep
    obtain ⟨hand1, hshr1⟩ := boxNat_and1_shr1 hsmall
    refine wp_step_and (wp_step_cmp_jnz_t
      (by dsimp only [Arg.val, CmpOp.evalBits]
          rw [show (1 : BitVec 64) = 1#64 from rfl, hand1]; rfl)
      (wp_step_sext32_64 (wp_step_lshr (wp_call_of_spec _ _ (hSent _ _ _ _ ?_)))))
    dsimp only [ffiSentinelByteIdxSpec, vals, Tup.map, Arg.val]
    rw [show (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 from rfl, hshr1]
    have hspec := sentinelByteIdx_tagged_iff hsmall
    have hkToNat : (BitVec.ofNat 64 (sentinelByteIdx (BitVec.ofNat 64 val))).toNat =
        sentinelByteIdx (BitVec.ofNat 64 val) := by
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (sentinelByteIdx_le_8 _) (by decide))]
    cases hbs : bytesOfNatS val with
    | none =>
      rw [hbs] at hspec hPost; dsimp only at hspec hPost
      exact wp_step_cmp_jnz_t
        (bv_ule_true (by dsimp only [Arg.val]; rw [hkToNat]; exact hspec)) (wp_step_ret hPost)
    | some bs =>
      rw [hbs] at hspec hPost; dsimp only at hspec hPost
      refine wp_step_cmp_jnz_f
        (bv_ule_false (by dsimp only [Arg.val]; rw [hkToNat]; exact hspec.1)) (wp_step_ret ?_)
      dsimp only [Arg.val, vals]; rw [hspec.2]; exact hPost
  · rw [RtNatRep, ite_eq_right hsmall] at hrep
    rcases hrep with ⟨heven, obj, hmem, haddr, hcanon⟩
    subst haddr
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [lcnfHeap_focus objs hidx, lcnfObjMem_mpz_eq hcanon.2.1] at hm
    have hwf := hcanon.1
    have htag : objs[idx].tag = mpzTag := hcanon.2.1
    have harrLen : objs[idx].arrSize = objs[idx].limbs.length := hcanon.2.2.2.1
    have hge1 : 1 ≤ objs[idx].limbs.length := hcanon.2.2.2.2.1
    have hleMax : objs[idx].limbs.length ≤ ffiMpzMaxLimbs := hcanon.2.2.2.2.2.1
    have hcap32 : objs[idx].cap < 2 ^ 32 := by
      have htagWf := hwf.2.2.2.2.2.2.2.2.2
      simp only [htag, mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
        show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
        show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide, ↓reduceIte] at htagWf
      exact Nat.lt_of_le_of_lt htagWf.2.1 (by decide)
    have harr32 : objs[idx].arrSize < 2 ^ 32 :=
      harrLen ▸ Nat.lt_of_le_of_lt hleMax (by decide)
    have hmeta : (objs[idx].mpzMeta >>> 32) = BitVec.ofNat 64 objs[idx].limbs.length :=
      harrLen ▸ mpzMeta_shr32_of_obj objs[idx] hcap32 harr32
    have hlimLt64 : objs[idx].limbs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hleMax (by decide)
    have hlimToNat : (BitVec.ofNat 64 objs[idx].limbs.length).toNat = objs[idx].limbs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlimLt64]
    have hne : objs[idx].limbs ≠ [] := fun h => by rw [h, List.length_nil] at hge1; cases hge1
    have htopLt : objs[idx].limbs.length - 1 < objs[idx].limbs.length :=
      Nat.sub_lt hge1 Nat.one_pos
    have htopEq :
        objs[idx].limbs[objs[idx].limbs.length - 1]'htopLt = objs[idx].limbs.getLast! := by
      rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem]
    have hspec := sentinelByteIdx_mpz_spec hcanon
    refine wp_step_and (wp_step_cmp_jnz_f
      (by dsimp only [Arg.val, CmpOp.evalBits]
          rw [show (1 : BitVec 64) = 1#64 from rfl, heven]; rfl)
      (wp_step_add (wp_ld64 rfl
        (fperm% hm : (cell64 (objs[idx].addr + 8#64) objs[idx].mpzMeta ⋆
          (cell64 objs[idx].addr objs[idx].header ⋆
            array64 (objs[idx].addr + 16#64) objs[idx].limbs ⋆
            lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1)) ⋆ R)) m)
        (wp_step_sext32_64 (wp_step_lshr ?_)))))
    have hsh32 : objs[idx].mpzMeta >>> ((BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64) =
        BitVec.ofNat 64 objs[idx].limbs.length := hmeta
    have hlimNz : BitVec.ofNat 64 objs[idx].limbs.length ≠ 0#64 := fun h =>
      Nat.ne_of_gt hge1 (hlimToNat.symm.trans (congrArg BitVec.toNat h))
    refine wp_step_cmp_jnz_f
      (by dsimp only [Arg.val, CmpOp.evalBits]; rw [hsh32]; exact bv_beq_false hlimNz) ?_
    refine wp_step_cmp_jnz_f (by
      dsimp only [Arg.val, CmpOp.evalBits]; rw [hsh32]
      exact bv_ult_false (by rw [hlimToNat]; exact hleMax)) ?_
    have hsubBv : BitVec.ofNat 64 objs[idx].limbs.length - 1#64 =
        BitVec.ofNat 64 (objs[idx].limbs.length - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlimToNat]; exact hge1)),
        hlimToNat, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlimLt64)]
    have hmulBv : (BitVec.ofNat 64 objs[idx].limbs.length - 1#64) * 8#64 =
        BitVec.ofNat 64 (8 * (objs[idx].limbs.length - 1)) := by
      rw [hsubBv, BitVec.mul_comm, ← BitVec.ofNat_mul]
    refine wp_step_add (wp_step_sub (wp_step_mul (wp_step_add
      (wp_load_array64 (i := objs[idx].limbs.length - 1)
        (by dsimp only [Arg.val]
            rw [hsh32, show (16 : BitVec 64) = 16#64 from rfl,
              show (1 : BitVec 64) = 1#64 from rfl,
              show (8 : BitVec 64) = 8#64 from rfl, hmulBv])
        htopLt (fperm% hm : (array64 (objs[idx].addr + 16#64) objs[idx].limbs ⋆
          (cell64 objs[idx].addr objs[idx].header ⋆
            cell64 (objs[idx].addr + 8#64) objs[idx].mpzMeta ⋆
            lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1)) ⋆ R)) m) ?_))))
    refine wp_call_of_spec _ _ (hSent _ _ _ _ ?_)
    dsimp only [ffiSentinelByteIdxSpec, vals, Tup.map, Arg.val]
    rw [htopEq]
    have hkToNat : (BitVec.ofNat 64 (sentinelByteIdx objs[idx].limbs.getLast!)).toNat =
        sentinelByteIdx objs[idx].limbs.getLast! := by
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (sentinelByteIdx_le_8 _) (by decide))]
    cases hbs : bytesOfNatS val with
    | none =>
      rw [hbs] at hPost; dsimp only at hPost
      have hge8 : 8 ≤ sentinelByteIdx objs[idx].limbs.getLast! :=
        Nat.le_of_not_lt fun hlt => by
          obtain ⟨bs, hbs'⟩ := hspec.1.mp hlt; rw [hbs] at hbs'; nomatch hbs'
      exact wp_step_cmp_jnz_t
        (bv_ule_true (by dsimp only [Arg.val]; rw [hkToNat]; exact hge8)) (wp_step_ret hPost)
    | some bs =>
      rw [hbs] at hPost; dsimp only at hPost
      obtain ⟨hlt8, hlenEq⟩ := hspec.2 bs hbs
      refine wp_step_cmp_jnz_f
        (bv_ule_false (by dsimp only [Arg.val]; rw [hkToNat]; exact hlt8))
        (wp_step_sub (wp_step_mul (wp_step_add (wp_step_ret ?_))))
      dsimp only [Arg.val, vals]
      rw [hsh32, show (1 : BitVec 64) = 1#64 from rfl, hsubBv,
        show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul,
        ← BitVec.ofNat_add, hlenEq]
      exact hPost

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_bytes_ptr`. -/
public theorem lcnf_ffi_nat_bytes_ptr_wp (Γ : Env) :
    ∀ xs m Q X, ffiNatBytesPtrSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_bytes_ptr_body xs m Q X := by
  intro ⟨rt, a, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_ffi_nat_bytes_ptr_body, ffiNatBytesPtrSpec] at hPre ⊢
  by_cases hodd : (a &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hodd] at hPre
    rcases hPre with ⟨scr, scrLimbs, R, hcapLt, hm, hPost⟩
    refine wp_step_and (wp_step_cmp_jnz_t (bv_bne_true hodd) ?_)
    refine wp_step_add (wp_ld64 rfl (fperm% hm : (cell64 (rt + 33672#64) scr ⋆
      (cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrLimbs ⋆ R)) m)
      (wp_step_add (wp_ld64 rfl
        (fperm% hm : (cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
          (cell64 (rt + 33672#64) scr ⋆ array64 scr scrLimbs ⋆ R)) m) ?_)))
    by_cases hscr0 : scr = 0#64
    · rw [ite_eq_left (Or.inl hscr0)] at hPost
      exact wp_step_cmp_jnz_t (bv_beq_true hscr0) (wp_step_ret hPost)
    · refine wp_step_cmp_jnz_f (bv_beq_false hscr0) ?_
      by_cases hlen0 : scrLimbs.length = 0
      · rw [ite_eq_left (Or.inr hlen0)] at hPost
        exact wp_step_cmp_jnz_t (bv_beq_true (by rw [hlen0]; rfl)) (wp_step_ret hPost)
      · have hnotFail : ¬ (scr = 0#64 ∨ scrLimbs.length = 0) := fun h => h.elim hscr0 hlen0
        rw [ite_eq_right hnotFail] at hPost
        have hbvNe : BitVec.ofNat 64 scrLimbs.length ≠ 0#64 := fun h => by
          have hv := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt] at hv
          exact hlen0 hv
        refine wp_step_cmp_jnz_f (bv_beq_false hbvNe) (wp_step_sext32_64 (wp_step_lshr ?_))
        rcases scrLimbs with _ | ⟨w0, tl⟩
        · exact absurd rfl hlen0
        · rw [array64_cons] at hm
          refine wp_st64 rfl (fperm% hm : (cell64 scr w0 ⋆
            (array64 (scr + 8#64) tl ⋆ cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 (w0 :: tl).length) ⋆ R)) m)
            fun m' hm' => wp_step_ret ?_
          dsimp only [Arg.val] at hm'
          rw [show (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 from rfl] at hm'
          refine hPost m' ?_
          rw [List.set_cons_zero, array64_cons]
          fperm hm'
  · rw [ite_eq_right hodd] at hPre
    have heven : (a &&& 1#64) = 0#64 := Classical.not_not.mp hodd
    exact wp_step_and (wp_step_cmp_jnz_f (bv_bne_false heven) (wp_step_add (wp_step_ret hPre)))

/-! ## 5. Sentineled-`Nat` Construction & Round-Trip WPs -/

private theorem bv64_or_byte_shift {a k b : Nat} (hk : k < 8) (ha : a < 2 ^ (8 * k))
    (hb : b < 256) :
    (BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< (8 * k))) =
      BitVec.ofNat 64 (a + 2 ^ (8 * k) * b) := by
  have h8kLe : 8 * k ≤ 56 := Nat.mul_le_mul_left 8 (Nat.le_pred_of_lt hk)
  have h8k1Le : 8 * (k + 1) ≤ 64 := Nat.mul_le_mul_left 8 hk
  have ha64 : a < 2 ^ 64 :=
    Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_trans h8kLe (by decide)))
  have hb64 : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have h256 : 2 ^ (8 * k) * 256 = 2 ^ (8 * (k + 1)) := by
    rw [Nat.mul_succ 8 k, Nat.pow_add]
  have hsum64 : a + 2 ^ (8 * k) * b < 2 ^ 64 := by
    have hmul : 2 ^ (8 * k) * (b + 1) ≤ 2 ^ (8 * (k + 1)) := by
      rw [← h256]; exact Nat.mul_le_mul_left _ hb
    rw [Nat.mul_succ] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_comm a _ ▸ Nat.add_lt_add_left ha _)
      (Nat.le_trans hmul (Nat.pow_le_pow_right (by decide) h8k1Le))
  have hmul64 : 2 ^ (8 * k) * b < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ a) hsum64
  have hand : (BitVec.ofNat 64 a &&& (BitVec.ofNat 64 b <<< (8 * k))) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft]
    by_cases hi8 : i < 8 * k
    · simp [Nat.not_le_of_gt hi8]
    · have haBit : (BitVec.ofNat 64 a).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        have hlt : a < 2 ^ i :=
          Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi8))
        simp [hi, Nat.testBit_lt_two_pow hlt]
      simp [haBit]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.shiftLeft_eq,
    Nat.mul_comm b (2 ^ (8 * k)), Nat.mod_eq_of_lt hmul64, Nat.mod_eq_of_lt hsum64]

private theorem bv64_or_sentinel_shift {a k : Nat} (hk : k ≤ 7) (ha : a < 2 ^ (8 * k)) :
    (BitVec.ofNat 64 a ||| (1#64 <<< (8 * k))) = BitVec.ofNat 64 (2 ^ (8 * k) + a) := by
  simpa [Nat.mul_one, Nat.add_comm] using
    bv64_or_byte_shift (a := a) (k := k) (b := 1) (Nat.lt_succ_of_le hk) ha (by decide)

private theorem bv64_shl1_or1_boxNat {n : Nat} (hn : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n <<< 1) ||| 1#64) = boxNat n := by
  have hlt64 : n < 2 ^ 64 := Nat.lt_trans hn (by decide)
  have h2n : n * 2 < 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hn (by decide : 0 < 2)
  have h2n1 : 2 * n + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_pred_of_lt hn)) 1)
      (by decide)
  have hand : ((BitVec.ofNat 64 n <<< 1) &&& 1#64) = 0#64 :=
    (BvBits.bv_and_bit_eq_zero_iff _ (k := 0) (by decide)).mpr (by simp)
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BvBits.bv_toNat_ofNat_lt hlt64,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt h2n, Nat.mul_comm n 2, Nat.mod_eq_of_lt h2n1, boxNat,
    BvBits.bv_toNat_ofNat_lt h2n1]

private theorem limbsVal_lt_pow_of_last_zero :
    ∀ (xs : List (BitVec 64)), xs ≠ [] → xs.getLast! = 0#64 →
      limbsVal xs < 2 ^ (64 * (xs.length - 1))
  | [], hne, _ => absurd rfl hne
  | [x], _, hlast => by
    have hx : x = 0#64 := by simpa [List.getLast!] using hlast
    simp [hx, limbsVal]
  | x :: y :: ys, _, hlast => by
    have hne1 : x :: y :: ys ≠ [] := List.cons_ne_nil _ _
    have hne' : y :: ys ≠ [] := List.cons_ne_nil _ _
    have hlast' : (y :: ys).getLast! = 0#64 := by
      rw [list_getLast!_eq_getLast _ hne1, List.getLast_cons hne'] at hlast
      rwa [list_getLast!_eq_getLast _ hne']
    have ih := limbsVal_lt_pow_of_last_zero (y :: ys) hne' hlast'
    have hlen : (x :: y :: ys).length - 1 = (y :: ys).length - 1 + 1 := by
      simp only [List.length_cons, Nat.add_sub_cancel]
    have hpow : 2 ^ (64 * ((x :: y :: ys).length - 1)) =
        2 ^ 64 * 2 ^ (64 * ((y :: ys).length - 1)) := by
      rw [hlen, Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [limbsVal_cons, hpow]
    have h1 := Nat.mul_le_mul_left (2 ^ 64) ih
    rw [Nat.mul_succ, Nat.add_comm] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right x.isLt _) h1

private theorem mkMpzNatObj_canon_of_natOfBytesS {p : BitVec 64} {srcData : List UInt8}
    {limbs : List (BitVec 64)}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0)
    (hge8 : 8 ≤ srcData.length) (hlenMax : srcData.length ≤ ffiNatMaxBytes)
    (hlimbsLen : limbs.length = natSLimbCount srcData.length)
    (hval : limbsVal limbs = natOfBytesS srcData) :
    RtMpzNatCanon (mkMpzNatObj p limbs) (natOfBytesS srcData) ∧
      MpzCanon (mkMpzNatObj p limbs) := by
  have hn1 : 1 ≤ limbs.length := hlimbsLen ▸ Nat.succ_le_succ (Nat.zero_le _)
  have hne : limbs ≠ [] := fun h => by rw [h, List.length_nil] at hn1; cases hn1
  have hnMax : limbs.length ≤ ffiMpzMaxLimbs := hlimbsLen ▸ ffi_nat_nlimbs_le hlenMax
  have hlast : limbs.getLast! ≠ 0#64 := by
    intro hz
    have hlt := limbsVal_lt_pow_of_last_zero limbs hne hz
    have hpow : 64 * (limbs.length - 1) ≤ 8 * srcData.length := by
      rw [hlimbsLen, natSLimbCount, Nat.add_sub_cancel, show (64 : Nat) = 8 * 8 from rfl,
        Nat.mul_assoc]
      exact Nat.mul_le_mul_left 8 (Nat.mul_div_le srcData.length 8)
    have hlb := Nat.le_trans (Nat.pow_le_pow_right (by decide) hpow) (natOfBytesS_bounds srcData).1
    exact Nat.not_lt_of_ge hlb (hval ▸ hlt)
  have htb : (mkMpzNatObj p limbs).totalBytes = 16 + 8 * limbs.length := by
    simp [LcnfObj.totalBytes, mkMpzNatObj, mpzTag, arrayTag, sarrayTag, stringTag]
  have htbLe : 16 + 8 * limbs.length ≤ 268435448 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hnMax) 16) (by decide)
  have hwf : (mkMpzNatObj p limbs).Wf := by
    refine ⟨hp0, hp8, by dsimp [mkMpzNatObj]; decide, by dsimp [mkMpzNatObj]; decide,
      by dsimp [mkMpzNatObj]; decide, by dsimp [mkMpzNatObj]; decide, ?_, ?_, ?_, ?_⟩
    · rw [htb]; exact Nat.le_add_right 16 _
    · rw [htb]; exact Nat.lt_of_le_of_lt htbLe (by decide)
    · rw [htb, show (16 : Nat) = 8 * 2 from rfl, ← Nat.mul_add, Nat.mul_mod_right]
    · simp only [mkMpzNatObj, mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
        show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
        show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide, ↓reduceIte]
      exact ⟨trivial, hnMax, Nat.lt_of_le_of_lt hnMax (by decide)⟩
  exact ⟨⟨hwf, rfl, rfl, rfl, hn1, hnMax, hlast, hval, natOfBytesS_ge_2p63 hge8⟩,
    ⟨hp0, hp8, by dsimp [mkMpzNatObj]; decide, by dsimp [mkMpzNatObj]; decide,
      rfl, rfl, rfl, Nat.le_refl _, hnMax⟩⟩

private theorem ffi_nat_of_bytes_small_wp (Γ : Env)
    {rt srcPtr len : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {srcData : List UInt8} {RT R : Mem 64 → Prop}
    (hlen : srcData.length = len.toNat) (hle7 : len.toNat ≤ 7)
    (hm : (RT ⋆ bytes srcPtr srcData ⋆ R) m)
    (hPost : Q (boxNat (natOfBytesS srcData), ()) m) :
    Func.wp Γ lcnf_ffi_nat_of_bytes_body (rt, srcPtr, len, ()) m Q X := by
  dsimp only [Func.wp, lcnf_ffi_nat_of_bytes_body]
  refine wp_step_cmp_jnz_t (bv_ule_true hle7) ?_
  refine wp_while_state
    (proj := fun k : Nat => (BitVec.ofNat 64 (bytesToNatLE (srcData.take k)),
      BitVec.ofNat 64 k, ()))
    (μ := fun k : Nat => len.toNat - k)
    (Inv := fun k m' => m' = m ∧ k ≤ len.toNat)
    (fun L hL => wp_step_jump (hL 0 m ⟨rfl, Nat.zero_le _⟩))
    ?_
  intro L k m' ⟨hmEq, hkLe⟩ ih
  subst m'; dsimp only [Blocks.get_here]
  have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hkLe hle7) (by decide)
  have hkbv : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64]
  by_cases hltNat : k < len.toNat
  · have hltSrc : k < srcData.length := hlen.symm ▸ hltNat
    have hkLt8 : k < 8 := Nat.lt_of_lt_of_le hltNat (Nat.le_trans hle7 (by decide : 7 ≤ 8))
    have h8k64 : 8 * k < 64 := Nat.mul_lt_mul_of_pos_left hkLt8 (by decide)
    have h8kMod : (8#64 * BitVec.ofNat 64 k).toNat % 64 = 8 * k := by
      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, hkbv,
        Nat.mod_eq_of_lt (Nat.lt_trans h8k64 (by decide)), Nat.mod_eq_of_lt h8k64]
    refine wp_step_cmp_jnz_t (bv_ult_true (by dsimp only [Arg.val]; rw [hkbv]; exact hltNat))
      (wp_step_add ?_)
    have hld := loadu8_At hltSrc (Nat.le_trans (hlen ▸ hle7) (by decide))
      (fperm% hm : (bytes srcPtr srcData ⋆ (RT ⋆ R)) m)
    refine ⟨BitVec.ofNat 8 srcData[k].toNat, hld,
      wp_step_zext8_64 (wp_step_mul (wp_step_shl (wp_step_or (wp_step_add (wp_step_jump ?_)))))⟩
    dsimp only [Arg.val, vals]
    rw [bv8_zext_to_ofNat64, show (8 : BitVec 64) = 8#64 from rfl, h8kMod]
    have htake : srcData.take (k + 1) = srcData.take k ++ [srcData[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hltSrc, Option.toList_some]
    have hkLeSrc : k ≤ srcData.length := Nat.le_of_lt hltSrc
    have hbytesSum : bytesToNatLE (srcData.take (k + 1)) =
        bytesToNatLE (srcData.take k) + 2 ^ (8 * k) * srcData[k].toNat := by
      rw [htake, bytesToNatLE_append, List.length_take_of_le hkLeSrc,
        bytesToNatLE_cons, bytesToNatLE_nil, Nat.mul_zero, Nat.add_zero]
    have hvLt : bytesToNatLE (srcData.take k) < 2 ^ (8 * k) := by
      have h := bytesToNatLE_lt (srcData.take k); rwa [List.length_take_of_le hkLeSrc] at h
    rw [bv64_or_byte_shift hkLt8 hvLt srcData[k].toNat_lt, ← hbytesSum,
      show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact ih (k + 1) m (Nat.sub_lt_sub_left hltNat (Nat.lt_succ_self k)) ⟨rfl, hltNat⟩
  · have hkEq : k = len.toNat := Nat.le_antisymm hkLe (Nat.le_of_not_lt hltNat)
    subst hkEq
    refine wp_step_cmp_jnz_f
      (bv_ult_false (by dsimp only [Arg.val]; rw [hkbv]; exact Nat.le_refl _))
      (wp_step_mul (wp_step_shl (wp_step_or (wp_step_sext32_64
        (wp_step_shl (wp_step_or (wp_step_ret ?_)))))))
    dsimp only [Arg.val, vals]
    rw [← hlen, List.take_length]
    have h8len64 : 8 * srcData.length < 64 :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (hlen ▸ hle7)) (by decide)
    have h8len : (8#64 * len).toNat % 64 = 8 * srcData.length := by
      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, ← hlen,
        Nat.mod_eq_of_lt (Nat.lt_trans h8len64 (by decide)), Nat.mod_eq_of_lt h8len64]
    rw [show (8 : BitVec 64) = 8#64 from rfl, h8len, show (1 : BitVec 64) = 1#64 from rfl,
      bv64_or_sentinel_shift (hlen ▸ hle7) (bytesToNatLE_lt srcData),
      show (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 from rfl,
      show 2 ^ (8 * srcData.length) + bytesToNatLE srcData = natOfBytesS srcData from rfl,
      bv64_shl1_or1_boxNat (natOfBytesS_lt_2p63 (hlen ▸ hle7))]
    exact hPost

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_of_bytes`. -/
public theorem lcnf_ffi_nat_of_bytes_wp (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec)
    (hCopy : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec) :
    ∀ xs m Q X, ffiNatOfBytesSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_of_bytes_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  by_cases hle7 : len.toNat ≤ 7
  · rw [ite_eq_left hle7] at hPost
    exact ffi_nat_of_bytes_small_wp Γ hlen hle7 hm hPost
  · dsimp only [Func.wp, lcnf_ffi_nat_of_bytes_body]
    rw [ite_eq_right hle7] at hPost
    have hgt7 : 7 < len.toNat := Nat.lt_of_not_le hle7
    refine wp_step_cmp_jnz_f (bv_ule_false hgt7) ?_
    by_cases hmax : len.toNat ≤ ffiNatMaxBytes
    · refine wp_step_cmp_jnz_f (bv_ult_false hmax)
        (wp_step_sext32_64 (wp_step_lshr (wp_step_add (wp_step_mul (wp_step_add ?_)))))
      refine wp_load_rt_cur_end (fperm% hm : (rtC0Inv rt st ⋆ (bytes srcPtr srcData ⋆ R)) m) ?_
      have hszEq : natSAllocBytes len.toNat = 16 + 8 * natSLimbCount len.toNat :=
        ffi_nat_alloc_eq hgt7
      have hszToNat := ffi_nat_sz_toNat len hmax hgt7
      by_cases hrem : natSAllocBytes len.toNat ≤ st.rem
      · rw [ite_eq_left ⟨hmax, hrem⟩] at hPost
        have hszLeMax : natSAllocBytes len.toNat ≤ 268435448 := ffi_nat_alloc_le hgt7 hmax
        have hszLt64 : natSAllocBytes len.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hszLeMax (by decide)
        have hszAlign : align8 (natSAllocBytes len.toNat) = natSAllocBytes len.toNat := by
          rw [hszEq, show 16 + 8 * natSLimbCount len.toNat =
            8 * (2 + natSLimbCount len.toNat) by rw [Nat.mul_add]]
          exact align8_mul8 _
        refine wp_check_rem_ok (by
            dsimp only [Arg.val]
            rw [show (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 from rfl, hszToNat]
            exact hrem)
          (wp_call_of_spec _ _ (hAlloc _ _ _ _ ?_))
        dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
        rw [show (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 from rfl,
          hszToNat, hszAlign]
        refine ⟨st, bytes srcPtr srcData ⋆ R, hszLeMax,
          hszEq ▸ Nat.le_add_right 16 _, Nat.lt_of_le_of_lt hszLeMax (by decide), Or.inr hrem,
          fperm% hm, fun p st' m1 hp0 hp8 hpr hremLe hremLo hm1 => ?_⟩
        rw [hszEq] at hm1
        obtain ⟨w0, w1, hm1'⟩ := region_to_2cells_rem_ffi
          (Nat.le_add_right 16 _) (hszEq ▸ Nat.le_of_lt hszLt64)
          (fperm% hm1 : (region p (16 + 8 * natSLimbCount len.toNat) ⋆
            (rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R)) m1)
        rw [Nat.add_sub_cancel_left] at hm1'
        let nlimbs := natSLimbCount len.toNat
        let totalB := 8 * nlimbs
        let metaW : BitVec 64 := BitVec.ofNat 64 nlimbs ||| (BitVec.ofNat 64 nlimbs <<< 32)
        have htotLt64 : totalB < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.le_add_left totalB 16) (hszEq ▸ hszLt64)
        have hlenLtTot : len.toNat < totalB := by
          dsimp only [totalB, nlimbs, natSLimbCount]
          rw [Nat.mul_succ]
          have hd := Nat.div_add_mod len.toNat 8
          conv => lhs; rw [← hd]
          exact Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 8)) _
        have hnlimbsEq := ffi_nat_nlimbs_bv len
        have hm1'' : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ region (p + 16#64) totalB ⋆
            rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R)) m1 := by
          dsimp only [totalB, nlimbs]; fperm hm1'
        refine wp_st64 rfl hm1''
          fun m2 hm2 => wp_step_add (wp_step_sext32_64 (wp_step_shl (wp_step_or ?_)))
        refine wp_st64 rfl
          (fperm% hm2 : (cell64 (p + 8#64) w1 ⋆ (cell64 p mpzHeaderWord ⋆
            region (p + 16#64) totalB ⋆ rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R)) m2)
          fun m3 hm3 => wp_step_add ?_
        dsimp only [Arg.val] at hm3
        refine wp_call_of_spec _ _ (hCopy _ _ _ _ ?_)
        dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
        refine ⟨srcData, totalB,
          cell64 p mpzHeaderWord ⋆ cell64 (p + 8#64) metaW ⋆ rtC0Inv rt st' ⋆ R,
          hlen, Nat.le_of_lt hlenLtTot, Nat.le_of_lt htotLt64,
          by
            have hmetaEq : (len >>> 3 + 1#64 ||| (len >>> 3 + 1#64) <<< 32) = metaW := by
              rw [hnlimbsEq]
            rw [show (8 : BitVec 64) = 8#64 from rfl,
              show (BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64 = 32 from rfl,
              show (1 : BitVec 64) = 1#64 from rfl, hmetaEq] at hm3
            exact sep_mpz_copy_pre hm3,
          fun m4 hm4 => ?_⟩
        obtain ⟨b0, hm4'⟩ := region_pop_u8 (Nat.sub_pos_of_lt hlenLtTot)
          (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt htotLt64)) (sep_mpz_pop_init hm4)
        refine wp_step_add (wp_step_add (wp_step_trunc32_8 ?_))
        refine wp_st8 (addr := p + 16#64 + len) rfl (sep_cast hm4' (sep_assoc _ _ _))
          fun m5 hm5 => wp_step_add (wp_step_mul ?_)
        dsimp only [Arg.val] at hm5
        rw [show BitVec.truncate 8 (1 : BitVec 32) = 1#8 from rfl] at hm5
        have hlenBv : BitVec.ofNat 64 srcData.length = len := by
          rw [hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hlen1ToNat : (len + 1#64).toNat = len.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlenLtTot htotLt64)]
        have htotBv : ((8 : BitVec 64) * ((len >>> 3) + (1 : BitVec 64))) =
            BitVec.ofNat 64 totalB := by
          rw [show (1 : BitVec 64) = 1#64 from rfl, hnlimbsEq,
            show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul]
        have htotToNat : (BitVec.ofNat 64 totalB).toNat = totalB := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotLt64]
        have hm5' : (bytes (p + 16#64) (srcData ++ [1]) ⋆
            region (p + 16#64 + (len + 1#64)) (totalB - (len + 1#64).toNat) ⋆
            cell64 p mpzHeaderWord ⋆ cell64 (p + 8#64) metaW ⋆
            rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) m5 := by
          have hm5a := sep_mpz_pad_fold hm5
          have hcell1 : cell (t := i8) (p + 16#64 + len) 1#8 =
              bytes (p + 16#64 + BitVec.ofNat 64 srcData.length) [(1 : UInt8)] := by
            rw [hlenBv]; rfl
          rw [show (16 : BitVec 64) = 16#64 from rfl, hcell1,
            BitVec.add_assoc (p + 16#64) len 1#64, Nat.sub_sub, ← hlen1ToNat] at hm5a
          exact sep_mpz_pad_unfold (bytes_snoc_u8
            (Nat.le_trans (hlen ▸ hlenLtTot) (Nat.le_of_lt htotLt64)) hm5a)
        refine wp_while_state1 (proj := fun pad : BitVec 64 => pad)
          (μ := fun pad => totalB - pad.toNat)
          (Inv := fun pad mL =>
            len.toNat + 1 ≤ pad.toNat ∧ pad.toNat ≤ totalB ∧
            (bytes (p + 16#64) (srcData ++ [1] ++
                List.replicate (pad.toNat - len.toNat - 1) 0) ⋆
              region (p + 16#64 + pad) (totalB - pad.toNat) ⋆
              cell64 p mpzHeaderWord ⋆ cell64 (p + 8#64) metaW ⋆
              rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) mL)
          (fun L hL => wp_step_jump (hL (len + 1#64) m5 ⟨Nat.le_of_eq hlen1ToNat.symm,
            hlen1ToNat ▸ hlenLtTot, by
              rw [hlen1ToNat, Nat.add_sub_cancel_left, Nat.sub_self, List.replicate_zero,
                List.append_nil, ← hlen1ToNat]
              exact hm5'⟩))
          ?_
        intro L pad mL ⟨hpadLo, hpadHi, hmL⟩ ih
        dsimp only [Blocks.get_here]
        by_cases hcLt : pad.toNat < totalB
        · have hpad1ToNat : (pad + 1#64).toNat = pad.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hcLt htotLt64)]
          refine wp_step_cmp_jnz_t
            (by dsimp only [Arg.val, CmpOp.evalBits]; rw [htotBv]
                exact bv_ult_true (htotToNat.symm ▸ hcLt)) ?_
          obtain ⟨b1, hmL0⟩ := region_pop_u8 (Nat.sub_pos_of_lt hcLt)
            (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt htotLt64)) (sep_mpz_pad_pop hmL)
          refine wp_step_add (wp_step_add (wp_step_trunc32_8 ?_))
          refine wp_st8 (addr := p + 16#64 + pad) rfl (sep_cast hmL0 (sep_assoc _ _ _))
            fun mL' hmL' => wp_step_add (wp_step_jump ?_)
          dsimp only [Arg.val] at hmL'
          rw [show BitVec.truncate 8 (0 : BitVec 32) = 0#8 from rfl] at hmL'
          let curBs := srcData ++ [1] ++ List.replicate (pad.toNat - len.toNat - 1) (0 : UInt8)
          have hcurLen : curBs.length = pad.toNat := by
            dsimp only [curBs]
            rw [List.length_append, List.length_append, List.length_singleton,
              List.length_replicate, hlen, ← Nat.sub_add_eq, Nat.add_sub_of_le hpadLo]
          have hcurBv : BitVec.ofNat 64 curBs.length = pad := by
            rw [hcurLen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have hrepSucc : curBs ++ [0] =
              srcData ++ [1] ++ List.replicate ((pad + 1#64).toNat - len.toNat - 1) 0 := by
            dsimp only [curBs]
            rw [hpad1ToNat, ← Nat.sub_add_eq, ← Nat.sub_add_eq,
              Nat.sub_add_comm hpadLo, List.replicate_succ', ← List.append_assoc]
          have hmNext : (bytes (p + 16#64) (curBs ++ [0]) ⋆
              region (p + 16#64 + (pad + 1#64)) (totalB - (pad + 1#64).toNat) ⋆
              cell64 p mpzHeaderWord ⋆ cell64 (p + 8#64) metaW ⋆
              rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) mL' := by
            have h1 := sep_mpz_pad_fold hmL'
            have hcell0 : cell (t := i8) (p + 16#64 + pad) 0#8 =
                bytes (p + 16#64 + BitVec.ofNat 64 curBs.length) [(0 : UInt8)] := by
              rw [hcurBv]; rfl
            rw [hcell0, BitVec.add_assoc (p + 16#64) pad 1#64, Nat.sub_sub totalB pad.toNat 1,
              ← hpad1ToNat] at h1
            exact sep_mpz_pad_unfold (bytes_snoc_u8
              (Nat.le_trans (hcurLen ▸ hcLt) (Nat.le_of_lt htotLt64)) h1)
          rw [hrepSucc] at hmNext
          exact ih (pad + 1#64) mL'
            (by rw [hpad1ToNat]; exact Nat.sub_lt_sub_left hcLt (Nat.lt_succ_self _))
            ⟨hpad1ToNat ▸ Nat.le_succ_of_le hpadLo, hpad1ToNat ▸ hcLt, hmNext⟩
        · have hpadEq : pad.toNat = totalB := Nat.le_antisymm hpadHi (Nat.le_of_not_lt hcLt)
          refine wp_step_cmp_jnz_f
            (by dsimp only [Arg.val, CmpOp.evalBits]; rw [htotBv]
                exact bv_ult_false (htotToNat.symm ▸ Nat.le_of_not_lt hcLt))
            (wp_step_ret ?_)
          rw [hpadEq, Nat.sub_self, region_zero] at hmL
          let fullBs := srcData ++ [1] ++ List.replicate (totalB - len.toNat - 1) (0 : UInt8)
          have hfullLen : fullBs.length = totalB := by
            dsimp only [fullBs]
            rw [List.length_append, List.length_append, List.length_singleton,
              List.length_replicate, hlen, ← Nat.sub_add_eq, Nat.add_sub_of_le hlenLtTot]
          obtain ⟨hll, _, hvalL, harrL⟩ :=
            bytes_eq_array64_of_len_mul8 (a := p + 16#64) (k := nlimbs) hfullLen
              (Nat.le_of_lt htotLt64)
          let limbs := bytesToLimbs64 nlimbs fullBs
          have hvalS : limbsVal limbs = natOfBytesS srcData := by
            dsimp only [limbs, fullBs]
            rw [hvalL, bytesToNatLE_append, bytesToNatLE_replicate_zero, Nat.mul_zero, Nat.add_zero]
            exact (natOfBytesS_eq_bytesToNatLE_snoc srcData).symm
          have hcanons := mkMpzNatObj_canon_of_natOfBytesS hp0 hp8 (hlen ▸ hgt7) (hlen ▸ hmax)
            (hlen ▸ hll) hvalS
          refine hPost p st' (mkMpzNatObj p limbs) mL hp0 hp8 (bv64_and1_zero_of_mod8 hp8)
            hpr hremLe hremLo rfl hcanons.1 hcanons.2 ?_
          rw [lcnfObjMem_mkMpzNatObj, hll, ← harrL]
          exact sep_mpz_finish hmL
      · rw [ite_eq_right (fun h => hrem h.2)] at hPost
        exact wp_check_rem_fail
          (by dsimp only [Arg.val]
              rw [show (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 from rfl, hszToNat]
              exact Nat.lt_of_not_le hrem)
          (wp_step_ret hPost)
    · rw [ite_eq_right (fun h => hmax h.1)] at hPost
      exact wp_step_cmp_jnz_t (bv_ult_true (Nat.lt_of_not_le hmax)) (wp_step_ret hPost)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_wrap_ok`. -/
public theorem lcnf_ffi_nat_wrap_ok_wp (Γ : Env)
    (hNatOfBytes : Γ.Has "lcnf_ffi_nat_of_bytes" ffiNatOfBytesSpec)
    (hMkOk : Γ.Has "lcnf_ffi_mk_ok" ffiMkOkSpec) :
    ∀ xs m Q X, ffiNatWrapOkSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_wrap_ok_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_nat_wrap_ok_body]
  refine wp_load_rt_cur_end (fperm% hm : (rtC0Inv rt st ⋆ (bytes srcPtr srcData ⋆ R)) m) ?_
  by_cases hle7 : len.toNat ≤ 7
  · rw [ite_eq_left hle7] at hPost
    refine wp_step_cmp_jnz_t (bv_ule_true hle7) ?_
    by_cases hrem16 : 16 ≤ st.rem
    · rw [ite_eq_left hrem16] at hPost
      refine wp_check_rem_ok hrem16 (wp_call_of_spec _ _ (hNatOfBytes _ _ _ _ ?_))
      dsimp only [ffiNatOfBytesSpec, vals, Tup.map, Arg.val]
      refine ⟨st, srcData, R, hlen, hm, ?_⟩
      rw [ite_eq_left hle7]
      refine wp_call_of_spec _ _ (hMkOk _ _ _ _ ?_)
      dsimp only [ffiMkOkSpec, vals, Tup.map, Arg.val]
      refine ⟨st, bytes srcPtr srcData ⋆ R, fperm% hm, ?_⟩
      rw [ite_eq_left hrem16]
      intro p st' m' hp0 hp8 hpr hremLe hremLo hokCanon hm'
      exact wp_step_ret (hPost p st' m' hp0 hp8 hpr hremLe hremLo hokCanon (fperm% hm'))
    · rw [ite_eq_right hrem16] at hPost
      exact wp_check_rem_fail (Nat.lt_of_not_le hrem16) (wp_step_ret hPost)
  · rw [ite_eq_right hle7] at hPost
    have hgt7 : 7 < len.toNat := Nat.lt_of_not_le hle7
    refine wp_step_cmp_jnz_f (bv_ule_false hgt7) ?_
    by_cases hmax : len.toNat ≤ ffiNatMaxBytes
    · refine wp_step_cmp_jnz_f (bv_ult_false hmax)
        (wp_step_sext32_64 (wp_step_lshr (wp_step_add (wp_step_mul (wp_step_add ?_)))))
      have hwrapToNat := ffi_nat_wrap_sz_toNat len hmax hgt7
      by_cases hrem : natSAllocBytes len.toNat + 16 ≤ st.rem
      · rw [ite_eq_left ⟨hmax, hrem⟩] at hPost
        refine wp_step_cmp_jnz_f (bv_ult_false st.curLeEnd) (wp_step_add (wp_step_sub ?_))
        refine wp_step_cmp_jnz_f
          (bv_ult_false (by
            dsimp only [Arg.val]
            rw [rt_rem_eq_sub_toNat,
              show (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 from rfl, hwrapToNat]
            exact hrem)) ?_
        refine wp_call_of_spec _ _ (hNatOfBytes _ _ _ _ ?_)
        dsimp only [ffiNatOfBytesSpec, vals, Tup.map, Arg.val]
        refine ⟨st, srcData, R, hlen, hm, ?_⟩
        rw [ite_eq_right hle7, ite_eq_left ⟨hmax, Nat.le_trans (Nat.le_add_right _ 16) hrem⟩]
        intro natP st1 newObj m1 hnat0 hnat8 hnatEven hpr1 hrem1Le hrem1Lo haddr hrtCan hmpzCan hm1
        refine wp_call_of_spec _ _ (hMkOk _ _ _ _ ?_)
        dsimp only [ffiMkOkSpec, vals, Tup.map, Arg.val]
        refine ⟨st1, lcnfObjMem newObj ⋆ bytes srcPtr srcData ⋆ R, fperm% hm1, ?_⟩
        have h16 : 16 ≤ st1.rem := Nat.le_trans (Nat.le_sub_of_add_le' hrem) hrem1Lo
        rw [ite_eq_left h16]
        intro p st2 m2 hp0 hp8 hpr2 hrem2Le hrem2Lo hokCanon hm2
        exact wp_step_ret (hPost p natP st2 newObj m2 hp0 hp8 hnat0 hnat8 hnatEven
          (hpr1.trans hpr2) (Nat.le_trans hrem2Le hrem1Le)
          (Nat.le_trans (by rw [← Nat.sub_sub]; exact Nat.sub_le_sub_right hrem1Lo 16) hrem2Lo)
          haddr hrtCan hmpzCan hokCanon (fperm% hm2))
      · rw [ite_eq_right (fun h => hrem h.2)] at hPost
        refine wp_step_cmp_jnz_f (bv_ult_false st.curLeEnd) (wp_step_add (wp_step_sub ?_))
        exact wp_step_cmp_jnz_t
          (bv_ult_true (by
            dsimp only [Arg.val]
            rw [rt_rem_eq_sub_toNat,
              show (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 from rfl, hwrapToNat]
            exact Nat.lt_of_not_le hrem))
          (wp_step_ret hPost)
    · rw [ite_eq_right (fun h => hmax h.1)] at hPost
      exact wp_step_cmp_jnz_t (bv_ult_true (Nat.lt_of_not_le hmax)) (wp_step_ret hPost)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_to_nat_s`. -/
public theorem lcnf_ffi_ba_to_nat_s_wp (Γ : Env)
    (hBaLen : Γ.Has "lcnf_ffi_ba_len" ffiBaLenSpec)
    (hNatWrapOk : Γ.Has "lcnf_ffi_nat_wrap_ok" ffiNatWrapOkSpec) :
    ∀ xs m Q X, ffiBaToNatSSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_to_nat_s_body xs m Q X := by
  intro ⟨rt, ba, ⟨⟩⟩ m Q X ⟨st, baObj, R, haddr, hcanon, hm, hPost⟩
  subst haddr
  dsimp only [Func.wp, lcnf_ffi_ba_to_nat_s_body]
  refine wp_call_of_spec _ _ (hBaLen _ _ _ _ ?_)
  dsimp only [ffiBaLenSpec, vals, Tup.map, Arg.val]
  refine ⟨baObj, rtC0Inv rt st ⋆ R, rfl, hcanon, fperm% hm, ?_⟩
  refine wp_step_add (wp_call_of_spec _ _ (hNatWrapOk _ _ _ _ ?_))
  dsimp only [ffiNatWrapOkSpec, vals, Tup.map, Arg.val]
  have hbaEq := lcnfObjMem_sarray_eq hcanon.2.2.2.2.2.1
  let objFrame : Mem 64 → Prop :=
    cell64 baObj.addr baObj.header ⋆
    cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
    cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
    region (baObj.addr + BitVec.ofNat 64 (24 + baObj.scalarData.length))
      (baObj.totalBytes - (24 + baObj.scalarData.length)) ⋆ R
  have hcapLt : baObj.scalarData.length ≤ ffiBaMaxCap :=
    Nat.le_trans (hcanon.2.2.2.2.2.2.1 ▸ hcanon.2.2.2.2.2.2.2.1) hcanon.2.2.2.2.2.2.2.2
  have hlenToNat : (BitVec.ofNat 64 baObj.scalarData.length).toNat = baObj.scalarData.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hcapLt (by decide))]
  have hlenNatMax : baObj.scalarData.length ≤ ffiNatMaxBytes :=
    Nat.le_trans hcapLt (by decide)
  refine ⟨st, baObj.scalarData, objFrame, hlenToNat.symm,
    (by rw [hbaEq] at hm; dsimp only [objFrame]; fperm hm), ?_⟩
  rw [hlenToNat]
  dsimp only at hPost
  by_cases hle7 : baObj.scalarData.length ≤ 7
  · rw [ite_eq_left hle7] at hPost ⊢
    by_cases hrem : 16 ≤ st.rem
    · rw [ite_eq_left hrem] at hPost ⊢
      intro p st' m' hp0 hp8 hpr hremLe hremLo hokCanon hm'
      exact wp_step_ret (hPost p st' m' hp0 hp8 hpr hremLe hremLo hokCanon
        (by rw [hbaEq]; dsimp only [objFrame] at hm'; fperm hm'))
    · rw [ite_eq_right hrem] at hPost ⊢; exact wp_step_ret hPost
  · rw [ite_eq_right hle7] at hPost ⊢
    by_cases hrem : natSAllocBytes baObj.scalarData.length + 16 ≤ st.rem
    · rw [ite_eq_left hrem] at hPost
      rw [ite_eq_left ⟨hlenNatMax, hrem⟩]
      intro p natP st' newObj m' hp0 hp8 hnat0 hnat8 hnatEven hpr hremLe hremLo haddr hrtCan
        hmpzCan hokCanon hm'
      exact wp_step_ret (hPost p natP st' newObj m' hp0 hp8 hnat0 hnat8 hnatEven hpr hremLe hremLo
        haddr hrtCan hmpzCan hokCanon
        (by rw [hbaEq]; dsimp only [objFrame] at hm'; fperm hm'))
    · rw [ite_eq_right hrem] at hPost
      rw [ite_eq_right (fun h => hrem h.2)]; exact wp_step_ret hPost

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_s_to_ba`. -/
public theorem lcnf_ffi_nat_s_to_ba_wp (Γ : Env)
    (hNatBytesLen : Γ.Has "lcnf_ffi_nat_bytes_len" ffiNatBytesLenSpec)
    (hNatBytesPtr : Γ.Has "lcnf_ffi_nat_bytes_ptr" ffiNatBytesPtrSpec)
    (hBaWrapOk : Γ.Has "lcnf_ffi_ba_wrap_ok" ffiBaWrapOkSpec) :
    ∀ xs m Q X, ffiNatSToBaSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_s_to_ba_body xs m Q X := by
  intro ⟨rt, a, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, val, objs, R, hcapLt, hrep, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_nat_s_to_ba_body]
  refine wp_call_of_spec _ _ (hNatBytesLen _ _ _ _ ?_)
  dsimp only [ffiNatBytesLenSpec, vals, Tup.map, Arg.val]
  refine ⟨val, objs,
    rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrLimbs ⋆ R,
    hrep, fperm% hm, ?_⟩
  cases hbs : bytesOfNatS val with
  | none =>
    rw [hbs] at hPost; dsimp only at hPost ⊢
    exact wp_step_cmp_jnz_t (bv_beq_true rfl) (wp_step_ret hPost)
  | some bs =>
    rw [hbs] at hPost; dsimp only at hPost ⊢
    have hnatEq : natOfBytesS bs = val := natOfBytesS_of_bytesOfNatS hbs
    have hbsMax : bs.length ≤ ffiNatMaxBytes := by
      by_cases hsmall : val < 2 ^ 63
      · exact Nat.le_trans ((natOfBytesS_lt_2p63_iff bs).mp (hnatEq.symm ▸ hsmall)) (by decide)
      · rw [RtNatRep, ite_eq_right hsmall] at hrep
        rcases hrep with ⟨_, obj, _, _, hcanon⟩
        rw [← hnatEq] at hcanon
        have hlimbs := (mpzNatCanon_natOfBytesS_bytesN8 hcanon).2.1
        have hmax := hcanon.2.2.2.2.2.1
        have hdivLe : bs.length / 8 ≤ ffiMpzMaxLimbs - 1 :=
          Nat.le_sub_of_add_le
            (show bs.length / 8 + 1 ≤ ffiMpzMaxLimbs by rw [← natSLimbCount, ← hlimbs]; exact hmax)
        have h1 := Nat.mul_le_mul_left 8 hdivLe
        have hd := Nat.div_add_mod bs.length 8
        have hm8 : bs.length % 8 ≤ 7 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
        exact Nat.le_trans (hd ▸ Nat.add_le_add h1 hm8) (by decide)
    have hbsLt64 : bs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hbsMax (by decide)
    have hbsToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsLt64]
    have hbsNeInv : BitVec.ofNat 64 bs.length ≠ 0xffffffffffffffff#64 := fun h => by
      have hv := congrArg BitVec.toNat h
      rw [hbsToNat] at hv
      exact Nat.ne_of_lt (Nat.lt_of_le_of_lt hbsMax (by decide)) hv
    refine wp_step_cmp_jnz_f (bv_beq_false hbsNeInv)
      (wp_call_of_spec _ _ (hNatBytesPtr _ _ _ _ ?_))
    dsimp only [ffiNatBytesPtrSpec, vals, Tup.map, Arg.val]
    by_cases hsmall : val < 2 ^ 63
    · have hle7 : bs.length ≤ 7 := (natOfBytesS_lt_2p63_iff bs).mp (hnatEq.symm ▸ hsmall)
      rw [RtNatRep, ite_eq_left hsmall] at hrep
      obtain ⟨hand1, hshr1'⟩ := boxNat_and1_shr1 hsmall
      have hodd : (a &&& 1#64) ≠ 0#64 := by rw [hrep, hand1]; decide
      have hshr1 : (a >>> 1) = BitVec.ofNat 64 (natOfBytesS bs) := by
        rw [hrep, hnatEq]; exact hshr1'
      rw [ite_eq_left hodd]
      refine ⟨scr, scrLimbs, rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R, hcapLt, fperm% hm, ?_⟩
      by_cases hmiss : scr = 0#64 ∨ scrLimbs.length = 0
      · rw [ite_eq_left hmiss]
        rw [ite_eq_left (⟨hle7, hmiss⟩ : bs.length ≤ 7 ∧ _)] at hPost
        refine wp_join0 (fun _ => False) (fun _ _ h => h.elim) (fun _ _ => ?_)
        exact wp_step_and (wp_step_cmp_jnz_t (bv_bne_true hodd)
          (wp_step_cmp_jnz_t (bv_beq_true rfl) (wp_step_ret hPost)))
      · have hscrNz : scr ≠ 0#64 := fun h => hmiss (Or.inl h)
        have hlenPos : 0 < scrLimbs.length := Nat.pos_of_ne_zero fun h => hmiss (Or.inr h)
        rw [ite_eq_right hmiss]
        rw [ite_eq_right (fun h : bs.length ≤ 7 ∧ _ => hmiss h.2)] at hPost
        intro m1 hm1
        rw [hshr1] at hm1; rw [ite_eq_left hle7] at hPost
        refine wp_join0 (fun mJ => m1 = mJ) ?_ (fun J hJ =>
          wp_step_and (wp_step_cmp_jnz_t (bv_bne_true hodd)
            (wp_step_cmp_jnz_f (bv_beq_false hscrNz) (wp_step_jump (hJ m1 rfl)))))
        intro _ mJ hmJ; rcases hmJ with rfl
        rcases scrLimbs with _ | ⟨_, tl⟩
        · exact absurd rfl (Nat.ne_of_gt hlenPos)
        · simp only [List.set_cons_zero] at hm1 hPost
          have hcellSplit := taggedNat_natOfBytesS_cell64_split scr hle7
          refine wp_call_of_spec _ _ (hBaWrapOk _ _ _ _ ?_)
          dsimp only [ffiBaWrapOkSpec, vals, Tup.map, Arg.val]
          let frame' : Mem 64 → Prop :=
            bytes (scr + BitVec.ofNat 64 bs.length) ([1] ++ List.replicate (7 - bs.length) 0) ⋆
            array64 (scr + 8#64) tl ⋆ cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 (tl.length + 1)) ⋆ lcnfHeap objs ⋆ R
          refine ⟨st, bs, frame', hbsToNat.symm,
            (by rw [array64_cons, hcellSplit] at hm1; dsimp only [frame']; fperm hm1), ?_⟩
          rw [hbsToNat]
          by_cases hfit : bs.length ≤ ffiBaMaxCap ∧ baAllocBytes bs.length + 16 ≤ st.rem
          · rw [ite_eq_left hfit] at hPost ⊢
            intro p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo hbaCan hokCan hm2
            exact wp_step_ret (hPost p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo hbaCan hokCan
              (by rw [array64_cons, hcellSplit]; dsimp only [frame'] at hm2; fperm hm2))
          · rw [ite_eq_right hfit] at hPost ⊢
            exact wp_step_ret (hPost m1 (by fperm hm1))
    · have hnotLe7 : ¬ bs.length ≤ 7 := fun h =>
        hsmall (hnatEq ▸ natOfBytesS_lt_2p63 h)
      have hnotCond : ¬ (bs.length ≤ 7 ∧ (scr = 0#64 ∨ scrLimbs.length = 0)) :=
        fun h => hnotLe7 h.1
      rw [RtNatRep, ite_eq_right hsmall] at hrep
      rcases hrep with ⟨heven, obj, hmem, haddr, hcanon⟩
      subst haddr
      rw [ite_eq_right (fun h : (obj.addr &&& 1#64) ≠ 0#64 => h heven)]
      rw [ite_eq_right hnotCond, ite_eq_right hnotLe7] at hPost
      refine wp_join0 (fun mJ => m = mJ) ?_ (fun J hJ =>
        wp_step_and (wp_step_cmp_jnz_f (bv_bne_false heven) (wp_step_jump (hJ m rfl))))
      intro _ mJ hmJ; rcases hmJ with rfl
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hcanonS : RtMpzNatCanon objs[idx] (natOfBytesS bs) := hnatEq ▸ hcanon
      let tailBytes : Mem 64 → Prop :=
        bytes (objs[idx].addr + 16#64 + BitVec.ofNat 64 bs.length)
          ([1] ++ List.replicate (8 * objs[idx].limbs.length - bs.length - 1) 0)
      refine wp_call_of_spec _ _ (hBaWrapOk _ _ _ _ ?_)
      dsimp only [ffiBaWrapOkSpec, vals, Tup.map, Arg.val]
      let frame' : Mem 64 → Prop :=
        tailBytes ⋆ cell64 objs[idx].addr objs[idx].header ⋆
        cell64 (objs[idx].addr + 8#64) objs[idx].mpzMeta ⋆
        lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1)) ⋆
        cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
        array64 scr scrLimbs ⋆ R
      refine ⟨st, bs, frame', hbsToNat.symm,
        (by rw [lcnfHeap_focus objs hidx, lcnfObjMem_mpz_eq hcanonS.2.1,
              mpzNatCanon_natOfBytesS_split hcanonS] at hm
            change (rtC0Inv rt st ⋆ bytes (objs[idx].addr + 16#64) bs ⋆ frame') m
            dsimp only [frame', tailBytes]; fperm hm), ?_⟩
      rw [hbsToNat]
      by_cases hfit : bs.length ≤ ffiBaMaxCap ∧ baAllocBytes bs.length + 16 ≤ st.rem
      · rw [ite_eq_left hfit] at hPost ⊢
        intro p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo hbaCan hokCan hm2
        exact wp_step_ret (hPost p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo hbaCan hokCan
          (by rw [lcnfHeap_focus objs hidx, lcnfObjMem_mpz_eq hcanonS.2.1,
                mpzNatCanon_natOfBytesS_split hcanonS]
              change (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p ba) ⋆
                lcnfObjMem (mkBaObj ba 1#32 bs.length bs) ⋆
                bytes (objs[idx].addr + 16#64) bs ⋆ frame') m2 at hm2
              dsimp only [frame', tailBytes] at hm2; fperm hm2))
      · rw [ite_eq_right hfit] at hPost ⊢
        exact wp_step_ret (hPost m hm)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
