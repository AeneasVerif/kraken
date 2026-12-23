/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_lucky_polar` (`Proofs.Lucky.kissat_lucky_polar`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lucky

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Src.Lucky

/-! ## 0. Pure Bounds, Address, Read-Only Memory & Head-Step Micro-Kit -/

private theorem lp_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem lp_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem lp_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem lp_sub64 {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem lp_shl1 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem lp_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem lp_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]
private theorem lp_add1_lt {a b : BitVec 64} (h : a.toNat < b.toNat) :
    a.toNat < (a + 1#64).toNat := by
  rw [lp_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt)]; exact Nat.lt_succ_self _
private theorem lp_add2_lt {a b : BitVec 64} (h : a.toNat < b.toNat) (hb : b.toNat < 2 ^ 30) :
    a.toNat < (a + 2#64).toNat := by
  rw [lp_add64 (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans h hb) 2) (by decide))]
  exact Nat.lt_add_of_pos_right (by decide)
private theorem lp_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem lp_ld_r {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, S m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  lp_ld_l (sep_comm P S ▸ hm) hl
private theorem lp_hdr_ld_base {h : FullHdr} {hp val : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem lp_arr_ld_base {t : Ty} {base : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (ha : array base xs m) :
    loadVal m t (base + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi ((sep_emp (array base xs)).symm ▸ ha)
private theorem lp_arena_mem {hp : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {fl ar wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LuckyPolarMem hp h vals fl ar wvec wstk ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
       array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆ R)) m := by
  dsimp only [LuckyPolarMem] at hm
  have hvf : Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.arena ar = (Eq (h.At hp) ⋆ array (t := i32) h.arena ar) ⋆
        (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl) := by
    rw [sep_assoc (Eq (h.At hp)) _ (array (t := i32) h.flags fl),
      sep_assoc (Eq (h.At hp)) _ (array (t := i32) h.arena ar),
      sep_comm (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl),
      ← sep_assoc (Eq (h.At hp))]
  have h1 : (((Eq (h.At hp) ⋆ array (t := i32) h.arena ar) ⋆
      (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl)) ⋆
      array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆ R) m := by
    rw [← hvf]; simpa only [sep_assoc] using hm
  simpa only [sep_assoc] using h1

section Kit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem lp_ld_hdr {hp val : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {fl ar wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (LuckyPolarMem hp h vals fl ar wvec wstk ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (lp_ld_l hm fun h1 => lp_ld_l h1 fun h2 =>
    lp_ld_l h2 fun h3 => lp_ld_l h3 fun h4 => lp_ld_l h4 fun h5 => lp_ld_l h5 fun h6 =>
      lp_hdr_ld_base hoff hs h6) hk
private theorem lp_ld_i8 {base idx : BitVec 64} {len n : Nat} {k : Val i8 → Expr Val Cont rs}
    (harr : ∀ i < len, ∃ v, loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) = some v)
    (hn : idx.toNat = n) (hlt : n < len) (hk : ∀ v, wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  let ⟨v, hv⟩ := harr n hlt
  head_wp_add rfl rfl <| head_wp_load rfl (lp_addr1 hn ▸ hv) (hk v)
private theorem lp_ld_i32 {base idx : BitVec 64} {len n : Nat} {k : Val i32 → Expr Val Cont rs}
    (harr : ∀ i < len, ∃ v, loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hn : idx.toNat = n) (hlt : n < len) (hk : ∀ v, wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  let ⟨v, hv⟩ := harr n hlt
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (lp_addr4 hn ▸ hv) (hk v)
private theorem lp_shl1_step {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl rfl h
private theorem lp_zext32 {x : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) h
private theorem lp_trunc32 {x : BitVec 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (h : wp Γ Q X (k (x.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (.var x, ())) k) m := head_wp_trunc rfl (by decide) h
private theorem lp_add_imm {n : Nat} {x c : BitVec n} {k : Tup Val [.bits n] → Expr Val Cont rs}
    (h : wp Γ Q X (k (x + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var x, .imm c, ())) k) m := head_wp_add rfl rfl h
private theorem lp_add_var {n : Nat} {x y : BitVec n} {k : Tup Val [.bits n] → Expr Val Cont rs}
    (h : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var x, .var y, ())) k) m := head_wp_add rfl rfl h
private theorem lp_sub_var {n : Nat} {x y : BitVec n} {k : Tup Val [.bits n] → Expr Val Cont rs}
    (h : wp Γ Q X (k (x - y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub (.bits n)) (.var x, .var y, ())) k) m := head_wp_sub rfl rfl h
private theorem lp_and_imm {n : Nat} {x c : BitVec n} {k : Tup Val [.bits n] → Expr Val Cont rs}
    (h : wp Γ Q X (k (x &&& c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and (.bits n)) (.var x, .imm c, ())) k) m := head_wp_and rfl rfl h
private theorem lp_or_imm {n : Nat} {x c : BitVec n} {k : Tup Val [.bits n] → Expr Val Cont rs}
    (h : wp Γ Q X (k (x ||| c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or (.bits n)) (.var x, .imm c, ())) k) m := head_wp_or rfl rfl h
private theorem lp_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : va.toNat < vb.toNat → wp Γ Q X e₁ m) (h₂ : ¬ va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => h₁ (of_decide_eq_true ht)) (fun hf => h₂ (of_decide_eq_false hf))
private theorem lp_jnz_ule {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (h₂ : ¬ va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun ht => h₁ (of_decide_eq_true ht)) (fun hf => h₂ (of_decide_eq_false hf))
private theorem lp_jnz_i8_cmp0 {o : CmpOp} {v : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : wp Γ Q X e₁ m) (h₂ : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p0 =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun sv =>
      .let_ (Op.mk (.sext 8 32) (.var p0.1, ())) fun s0 =>
      .let_ (Op.mk (.cmp o i32 .bool rfl) (.var sv.1, .var s0.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_bits rfl rfl <|
    head_wp_jnz rfl (fun _ => h₁) (fun _ => h₂)
private theorem lp_jnz_and_cmp0 {o : CmpOp} {x mask : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : wp Γ Q X e₁ m) (h₂ : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var x, .imm mask, ())) fun a =>
      .let_ (Op.mk (.cmp o i32 .bool rfl) (.var a.1, .imm 0#32, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_and rfl rfl <| head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl (fun _ => h₁) (fun _ => h₂)

private theorem lp_jnz_not2 {a b : Val .bool} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : wp Γ Q X e₁ m) (h₂ : wp Γ Q X e₂ m) :
    wp Γ Q X (.jnz (.var a) (.jnz (.var b) e₁ e₂) e₂) m :=
  head_wp_jnz rfl (fun _ => head_wp_jnz rfl (fun _ => h₁) (fun _ => h₂)) (fun _ => h₂)

private theorem lp_jmp_done {ts : List Ty} {J : Cont ts} {args : Tup (Arg Val) ts}
    (hJ : ∀ xs m', m = m' → J xs m') : wp Γ Q X (.jump J args) m :=
  head_wp_jump rfl rfl (hJ _ _ rfl)

private theorem lp_join_ro {ts : List Ty}
    {body : Tup Val ts → Expr Val Cont rs} {rest : Tup Cont [ts] → Expr Val Cont rs}
    (hb : ∀ xs, wp Γ Q X (body xs) m)
    (hr : ∀ (J : Cont ts), (∀ xs m', m = m' → J xs m') → wp Γ Q X (rest (J, ())) m) :
    wp Γ Q X (.group (fun _ => Blocks.cons body Blocks.nil) rest) m :=
  wp_join_group (ts := ts) (fun _ m' => m = m')
    (fun _ xs _ hm => hm ▸ (by rw [Blocks.get_here]; exact hb xs))
    (fun J hJ => hr J fun xs m' hm => hJ xs m' hm)

private theorem lp_loop_ro {ts : List Ty} (meas : Tup Val ts → Nat)
    {body : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {init : Tup Cont [ts] → Expr Val Cont rs}
    (hi : ∀ (J : Cont ts), (∀ xs m', m = m' → J xs m') → wp Γ Q X (init (J, ())) m)
    (hb : ∀ (J : Cont ts) (xs : Tup Val ts),
      (∀ ys m', meas ys < meas xs → m = m' → J ys m') → wp Γ Q X (body (J, ()) xs) m) :
    wp Γ Q X (.group (fun Js => Blocks.cons (body Js) Blocks.nil) init) m :=
  wp_loop_inv (ts := ts) (fun _ m' => m = m') (fun xs _ => meas xs)
    (fun J hJ => hi J fun xs m' hm => hJ xs m' hm)
    (fun J xs _ hm hJ => hm ▸ (by rw [Blocks.get_here]; exact hb J xs hJ))

end Kit

/-! ## 1. Binary-Watch Inner Loop & Range Guard -/

private theorem polar_watch_range_wp (Γ : Env) {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {fl ar wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop}
    {flag0 : Val .bool} {woff wsz : BitVec 32} {J_done : Cont [.bool, i64]} (isEq : Bool)
    (hok : LuckyPolarOk h vals fl ar wvec wstk)
    (hm : (LuckyPolarMem hp h vals fl ar wvec wstk ⋆ R) m)
    (hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hcv_lt : 2 * h.cur_vars.toNat ≤ vals.length)
    (hVals : ∀ i < vals.length, ∃ v,
      loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some v)
    (hWstk : ∀ i < wstk.length, ∃ v,
      loadVal m i32 (h.watch_stk + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hDone : ∀ xs m', m = m' → J_done xs m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var hp, .imm 56#64, ())) fun p0 => .load i64 (.var p0.1) fun wl0 =>
       .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var (woff.setWidth 64), .var wl0, ())) fun c0 =>
       .jnz (.var c0.1)
         (.let_ (Op.mk (.add i64) (.var hp, .imm 56#64, ())) fun p1 =>
          .load i64 (.var p1.1) fun wl1 =>
          .let_ (Op.mk (.sub i64) (.var wl1, .var (woff.setWidth 64), ())) fun d1 =>
          .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var (wsz.setWidth 64), .var d1.1, ())) fun c1 =>
          .jnz (.var c1.1)
            (.let_ (Op.mk (.add i64) (.var (woff.setWidth 64), .var (wsz.setWidth 64), ()))
              fun pe =>
             .group (fun (Js : Tup Cont [[.bool, i64]]) => Blocks.cons
               (fun (p : Tup Val [.bool, i64]) =>
                 .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.2.1, .var pe.1, ())) fun p1 =>
                 .jnz (.var p1.1) (.jnz (.var p.1) (.jump J_done (.var p.1, .var p.2.1, ()))
                   (.let_ (Op.mk (.mul i64) (.var p.2.1, .imm 4#64, ())) fun p2 =>
                    .let_ (Op.mk (.add i64) (.var h.watch_stk, .var p2.1, ())) fun p3 =>
                    .load i32 (.var p3.1) fun ld =>
                    .group (fun (_ : Tup Cont [[.bool, i64]]) => Blocks.cons
                      (fun p4 => .jump Js.1 (.var p4.1, .var p4.2.1, ())) Blocks.nil) fun Js1 =>
                    .let_ (Op.mk (.and i32) (.var ld, .imm 2147483648#32, ())) fun p4 =>
                    .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p4.1, .imm 0#32, ())) fun p5 =>
                    .jnz (.var p5.1)
                      (.let_ (Op.mk (.and i32) (.var ld, .imm 2147483647#32, ())) fun p6 =>
                       .group (fun (_ : Tup Cont [[.bool]]) => Blocks.cons (fun p7 =>
                         .let_ (Op.mk (.add i64) (.var p.2.1, .imm 1#64, ())) fun p8 =>
                         .jump Js1.1 (.var p7.1, .var p8.1, ())) Blocks.nil) fun Js2 =>
                       .let_ (Op.mk (.zext 32 64) (.var p6.1, ())) fun p7 =>
                       .let_ (Op.mk (.cmp .ult i64 .bool rfl)
                         (.var p7.1, .var (h.cur_vars <<< (1 : Nat)), ())) fun p8 =>
                       .jnz (.var p8.1)
                         (.let_ (Op.mk (.zext 32 64) (.var p6.1, ())) fun p9 =>
                          .let_ (Op.mk (.add i64) (.var h.values, .var p9.1, ())) fun p10 =>
                          .load i8 (.var p10.1) fun ld1 =>
                          .group (fun (_ : Tup Cont [[.bool]]) => Blocks.cons
                            (fun p11 => .jump Js2.1 (.var p11.1, ())) Blocks.nil) fun Js3 =>
                          .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p11 =>
                          .let_ (Op.mk (.sext 8 32) (.var ld1, ())) fun p12 =>
                          .let_ (Op.mk (.sext 8 32) (.var p11.1, ())) fun p13 =>
                          .let_ (Op.mk (.cmp .slt i32 .bool rfl) (.var p12.1, .var p13.1, ()))
                            fun p14 =>
                          .jnz (.var p14.1) (.jump Js3.1 (.imm true, ()))
                            (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p15 =>
                             .let_ (Op.mk (.sext 8 32) (.var ld1, ())) fun p16 =>
                             .let_ (Op.mk (.sext 8 32) (.var p15.1, ())) fun p17 =>
                             .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p16.1, .var p17.1, ()))
                               fun p18 =>
                             .jnz (.var p18.1)
                               (.let_ (Op.mk (.and i32) (.var p6.1, .imm 1#32, ())) fun p19 =>
                                .let_ (Op.mk (match isEq with
                                    | true => .cmp .eq i32 .bool rfl
                                    | false => .cmp .ne i32 .bool rfl
                                    : OpCode [i32, i32] [.bool])
                                  (.var p19.1, .imm 0#32, ())) fun p20 =>
                                .jnz (.var p20.1) (.jump Js3.1 (.imm true, ()))
                                  (.jump Js3.1 (.var p.1, ())))
                               (.jump Js3.1 (.var p.1, ()))))
                         (.jump Js2.1 (.var p.1, ())))
                      (.let_ (Op.mk (.add i64) (.var p.2.1, .imm 2#64, ())) fun p6 =>
                       .jump Js1.1 (.var p.1, .var p6.1, ()))))
                 (.jump J_done (.var p.1, .var p.2.1, ()))) Blocks.nil)
               (fun Js => .jump Js.1 (.var flag0, .var (woff.setWidth 64), ())))
            (.jump J_done (.var flag0, .var (woff.setWidth 64), ())))
         (.jump J_done (.var flag0, .var (woff.setWidth 64), ()))) m := by
  refine lp_ld_hdr (by decide) h.slice_wlen hm <|
    lp_jnz_ule (fun hoff => ?_) (fun _ => lp_jmp_done hDone)
  refine lp_ld_hdr (by decide) h.slice_wlen hm <| lp_sub_var <|
    lp_jnz_ule (fun hsz => ?_) (fun _ => lp_jmp_done hDone)
  rw [lp_sub64 hoff] at hsz
  have hend_le : (woff.setWidth 64 + wsz.setWidth 64).toNat ≤ wstk.length := by
    have hsum : (woff.setWidth 64).toNat + (wsz.setWidth 64).toNat ≤ h.wlen.toNat :=
      Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hoff hsz
    rw [lp_add64 (Nat.lt_of_le_of_lt hsum h.wlen.isLt), hok.wstk_len]
    exact Nat.le_trans hsum hok.wlen_le
  have hw_lt : wstk.length < 2 ^ 30 := hok.wstk_len.symm ▸ Nat.lt_trans hok.wcap_lt (by decide)
  refine lp_add_var <| lp_loop_ro (ts := [.bool, i64])
    (fun x => (woff.setWidth 64 + wsz.setWidth 64).toNat - x.2.1.toNat)
    (fun _ hW => lp_jmp_done hW) fun _ ⟨_, o, ⟨⟩⟩ hW => ?_
  dsimp only
  refine lp_jnz_ult (fun ho_lt => ?_) (fun _ => lp_jmp_done hDone)
  refine head_wp_jnz rfl (fun _ => lp_jmp_done hDone) fun _ => ?_
  refine lp_ld_i32 hWstk rfl (Nat.lt_of_lt_of_le ho_lt hend_le) fun _ => ?_
  refine wp_join_group (ts := [.bool, i64]) (fun x mx => m = mx ∧ o.toNat < x.2.1.toNat)
    (fun _ ⟨_, _, ⟨⟩⟩ _ ⟨rfl, hgt⟩ => by
      rw [Blocks.get_here]; dsimp only
      exact head_wp_jump rfl rfl (hW _ _ (Nat.sub_lt_sub_left ho_lt hgt) rfl))
    fun _ hStep => ?_
  refine lp_jnz_and_cmp0 ?_ (lp_add_imm <| head_wp_jump rfl rfl
    (hStep _ _ ⟨rfl, lp_add2_lt ho_lt (Nat.lt_of_le_of_lt hend_le hw_lt)⟩))
  refine lp_and_imm <| lp_join_ro
    (fun ⟨_, ⟨⟩⟩ => lp_add_imm <| head_wp_jump rfl rfl (hStep _ _ ⟨rfl, lp_add1_lt ho_lt⟩))
    fun _ hBin => ?_
  refine lp_zext32 <| lp_jnz_ult (fun hot_lt => ?_) (fun _ => lp_jmp_done hBin)
  rw [lp_z64, hnlits] at hot_lt
  refine lp_zext32 <| lp_ld_i8 hVals (lp_z64 _) (Nat.lt_of_lt_of_le hot_lt hcv_lt) fun _ => ?_
  refine lp_join_ro (fun ⟨_, ⟨⟩⟩ => lp_jmp_done hBin) fun _ hOr => ?_
  refine lp_jnz_i8_cmp0 (lp_jmp_done hOr) <| lp_jnz_i8_cmp0 ?_ (lp_jmp_done hOr)
  cases isEq <;> dsimp only
  · exact lp_jnz_and_cmp0 (lp_jmp_done hOr) (lp_jmp_done hOr)
  · exact lp_jnz_and_cmp0 (lp_jmp_done hOr) (lp_jmp_done hOr)

/-! ## 2. Top-Level `kissat_lucky_polar` WP Proof -/

public theorem kissat_lucky_polar_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, luckyPolarSpec a m Q X →
      Func.wp Γ kissat_lucky_polar_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vals, fl, ar, wvec, wstk, R, hok, hm, hQ⟩
  have hmv30 : h.max_vars.toNat < 2 ^ 30 := Nat.lt_trans hok.max_vars_lt (by decide)
  have har30 : h.arena_cap.toNat < 2 ^ 30 := Nat.lt_trans hok.arena_cap_lt (by decide)
  have hcv30 : h.cur_vars.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hok.cur_vars_le hmv30
  have hcv_vlen : 2 * h.cur_vars.toNat ≤ vals.length :=
    hok.vals_len.symm ▸ Nat.mul_le_mul_left 2 hok.cur_vars_le
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    lp_shl1 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hcv30 (by decide)) (by decide))
  have hVals : ∀ i < vals.length,
      ∃ v, loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some v := fun i hi =>
    ⟨vals[i]'hi, lp_ld_l hm fun h1 => lp_ld_l h1 fun h2 => lp_ld_l h2 fun h3 =>
      lp_ld_l h3 fun h4 => lp_ld_l h4 fun h5 => lp_ld_r h5 fun h6 =>
        lp_arr_ld_base (by decide) hi h6⟩
  have hFl : ∀ i < fl.length,
      ∃ v, loadVal m i32 (h.flags + BitVec.ofNat 64 (i32.bytes * i)) = some v := fun i hi =>
    ⟨fl[i]'hi, lp_ld_l hm fun h1 => lp_ld_l h1 fun h2 => lp_ld_l h2 fun h3 =>
      lp_ld_l h3 fun h4 => lp_ld_r h4 fun h5 => lp_arr_ld_base (by decide) hi h5⟩
  have hAr : ∀ i < ar.length,
      ∃ v, loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some v := fun i hi =>
    ⟨ar[i]'hi, lp_ld_l hm fun h1 => lp_ld_l h1 fun h2 => lp_ld_l h2 fun h3 =>
      lp_ld_r h3 fun h4 => lp_arr_ld_base (by decide) hi h4⟩
  have hWvec : ∀ i < wvec.length,
      ∃ v, loadVal m i32 (h.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) = some v := fun i hi =>
    ⟨wvec[i]'hi, lp_ld_l hm fun h1 => lp_ld_l h1 fun h2 =>
      lp_ld_r h2 fun h3 => lp_arr_ld_base (by decide) hi h3⟩
  have hWstk : ∀ i < wstk.length,
      ∃ v, loadVal m i32 (h.watch_stk + BitVec.ofNat 64 (i32.bytes * i)) = some v := fun i hi =>
    ⟨wstk[i]'hi, lp_ld_l hm fun h1 => lp_ld_r h1 fun h2 => lp_arr_ld_base (by decide) hi h2⟩
  show wp Γ Q X (@kissat_lucky_polar_body Val Cont (hp, ())) m
  dsimp only [kissat_lucky_polar_body]
  refine lp_ld_hdr (by decide) h.slice_cur_vars hm <| lp_shl1_step <|
    lp_ld_hdr (by decide) h.slice_values hm <| lp_ld_hdr (by decide) h.slice_flags hm <|
    lp_ld_hdr (by decide) h.slice_arena hm <| lp_ld_hdr (by decide) h.slice_watch_vec hm <|
    lp_ld_hdr (by decide) h.slice_watch_stk hm ?_
  refine lp_join_ro (fun ⟨_, _, _, ⟨⟩⟩ => ?_) fun _ hArenaDone => ?_
  · refine lp_loop_ro (ts := [.bool, .bool, i64]) (fun x => h.cur_vars.toNat - x.2.2.1.toNat)
      (fun _ hL => lp_jmp_done hL) fun _ ⟨_, _, v, ⟨⟩⟩ hLoop => ?_
    dsimp only
    refine lp_join_ro (fun ⟨⟩ => ?_) fun _ hExit => ?_
    · refine lp_join_ro (fun ⟨⟩ => ?_) fun _ hRetElse =>
        lp_jnz_not2 (head_wp_ret rfl (hQ 0#64 (Or.inl rfl))) (lp_jmp_done hRetElse)
      exact wp_join_group (ts := [i64]) (fun x m5 => m = m5 ∧ (x.1 = 1#64 ∨ x.1 = 2#64))
        (fun _ ⟨r, ⟨⟩⟩ _ ⟨rfl, hr⟩ => by
          rw [Blocks.get_here]; dsimp only; exact head_wp_ret rfl (hQ r (Or.inr hr)))
        fun _ hRet => head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hRet _ _ ⟨rfl, Or.inr rfl⟩))
          (fun _ => head_wp_jump rfl rfl (hRet _ _ ⟨rfl, Or.inl rfl⟩))
    · refine lp_jnz_ult (fun hv_lt => ?_) (fun _ => lp_jmp_done hExit)
      have hv30 : v.toNat < 2 ^ 30 := Nat.lt_trans hv_lt hcv30
      have hv_fl : v.toNat < fl.length :=
        hok.fl_len.symm ▸ Nat.lt_of_lt_of_le hv_lt hok.cur_vars_le
      have hv2_eq : (v <<< (1 : Nat)).toNat = 2 * v.toNat :=
        lp_shl1 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv30 (by decide)) (by decide))
      have hv2_vl : 2 * v.toNat < vals.length :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv_lt (by decide)) hcv_vlen
      have h4v_lt : 4 * v.toNat + 3 < wvec.length := by
        rw [hok.wvec_len]
        have h1 := Nat.mul_le_mul_left 4
          (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hv_lt hok.cur_vars_le))
        rw [Nat.mul_succ] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
      have hwi0 := polar_widx_0 hv30; have hwi1 := polar_widx_1 hv30
      have h4v_64 : 4 * v.toNat + 3 < 2 ^ 64 :=
        Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hv30 (by decide)) 3)
          (by decide)
      have hwi1_add1 : ((BitVec.setWidth 64 (BitVec.setWidth 32 ((v <<< (1 : Nat)) ||| 1#64)) <<<
          (1 : Nat)) + 1#64).toNat = 4 * v.toNat + 3 := by
        rw [lp_add64 (by rw [hwi1]; exact h4v_64), hwi1]; rfl
      have hwi0_add1 : ((BitVec.setWidth 64 (BitVec.setWidth 32 (v <<< (1 : Nat))) <<< (1 : Nat))
          + 1#64).toNat = 4 * v.toNat + 1 := by
        have hlt1 : 4 * v.toNat + 1 < 2 ^ 64 :=
          Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 3) _) h4v_64
        rw [lp_add64 (by rw [hwi0]; exact hlt1), hwi0]; rfl
      refine lp_join_ro (fun ⟨⟩ => ?_) fun _ hGuard =>
        lp_jnz_not2 (lp_jmp_done hExit) (lp_jmp_done hGuard)
      refine lp_join_ro (fun ⟨_, _, ⟨⟩⟩ => lp_add_imm <| head_wp_jump rfl rfl
          (hLoop _ _ (Nat.sub_lt_sub_left hv_lt (lp_add1_lt hv_lt)) rfl)) fun _ hNextV => ?_
      refine lp_ld_i32 hFl rfl hv_fl fun _ => lp_jnz_and_cmp0 ?_ (lp_jmp_done hNextV)
      refine lp_shl1_step <| lp_ld_i8 hVals hv2_eq hv2_vl fun _ =>
        lp_jnz_i8_cmp0 ?_ (lp_jmp_done hNextV)
      refine lp_shl1_step <| lp_or_imm <| lp_trunc32 <| lp_zext32 <| lp_shl1_step <|
        lp_ld_i32 hWvec hwi1 (Nat.lt_trans (Nat.lt_succ_self _) h4v_lt) fun _ =>
        lp_zext32 <| lp_zext32 <| lp_shl1_step <| lp_add_imm <|
        lp_ld_i32 hWvec hwi1_add1 h4v_lt fun _ => lp_zext32 ?_
      refine lp_join_ro (fun ⟨_, _, ⟨⟩⟩ => ?_) fun _ hW1Done =>
        polar_watch_range_wp Γ false hok hm hnlits hcv_vlen hVals hWstk hW1Done
      refine lp_shl1_step <| lp_trunc32 <| lp_zext32 <| lp_shl1_step <|
        lp_ld_i32 hWvec hwi0 (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 3)) h4v_lt)
          fun _ =>
        lp_zext32 <| lp_zext32 <| lp_shl1_step <| lp_add_imm <|
        lp_ld_i32 hWvec hwi0_add1 (Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 3) _) h4v_lt)
          fun _ => lp_zext32 ?_
      exact lp_join_ro (fun ⟨_, _, ⟨⟩⟩ => lp_jmp_done hNextV) fun _ hW2Done =>
        polar_watch_range_wp Γ true hok hm hnlits hcv_vlen hVals hWstk hW2Done
  · refine lp_loop_ro (ts := [.bool, .bool, i64]) (fun x => h.arena_len.toNat - x.2.2.1.toNat)
      (fun _ hL => lp_jmp_done hL) fun _ ⟨_, _, p, ⟨⟩⟩ hALoop => ?_
    dsimp only
    refine lp_ld_hdr (by decide) h.slice_arena_len hm <|
      lp_jnz_ult (fun hp_lt => ?_) (fun _ => lp_jmp_done hArenaDone)
    have hp30 : p.toNat < 2 ^ 30 := Nat.lt_trans hp_lt (Nat.lt_of_le_of_lt hok.arena_len_le har30)
    refine lp_join_ro (fun ⟨⟩ => ?_) fun _ hAGuard =>
      lp_jnz_not2 (lp_jmp_done hArenaDone) (lp_jmp_done hAGuard)
    refine lp_trunc32 <| head_wp_call rfl <| hNext _ m _ X ?_
    refine ⟨h, ar, array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆ R,
      hok.toArenaOk, lp_arena_mem hm, ?_⟩
    refine lp_zext32 <| lp_join_ro
      (fun ⟨_, _, ⟨⟩⟩ => lp_jnz_ule (fun _ => lp_jmp_done hArenaDone) fun hgt =>
        head_wp_jump rfl rfl (hALoop _ _ (Nat.sub_lt_sub_left hp_lt (Nat.lt_of_not_ge hgt)) rfl))
      fun _ hAfterCl => ?_
    refine lp_add_imm <| lp_ld_hdr (by decide) h.slice_arena_len hm <|
      lp_jnz_ule (fun hp3_le => ?_) (fun _ => lp_jmp_done hAfterCl)
    have hp3_eq : (p + 3#64).toNat = p.toNat + 3 :=
      lp_add64 (Nat.lt_trans (Nat.add_lt_add_right hp30 3) (by decide))
    change (p + 3#64).toNat ≤ _ at hp3_le; rw [hp3_eq] at hp3_le
    have hp2_eq : (p + 2#64).toNat = p.toNat + 2 :=
      lp_add64 (Nat.lt_trans (Nat.add_lt_add_right hp30 2) (by decide))
    have hp2_ar : p.toNat + 2 < ar.length :=
      hok.ar_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_trans hp3_le hok.arena_len_le)
    have hp_ar : p.toNat < ar.length :=
      Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp2_ar
    refine lp_ld_i32 hAr rfl hp_ar fun _ => lp_add_imm <| lp_ld_i32 hAr hp2_eq hp2_ar fun sz => ?_
    refine lp_join_ro (fun ⟨_, _, ⟨⟩⟩ => lp_jmp_done hAfterCl) fun _ hClDone => ?_
    refine lp_jnz_and_cmp0 ?_ (lp_jmp_done hClDone)
    refine lp_jnz_and_cmp0 ?_ (lp_jmp_done hClDone)
    refine head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun _ => ?_) (fun _ => lp_jmp_done hClDone)
    refine lp_add_imm <| lp_zext32 <| lp_add_var <| lp_ld_hdr (by decide) h.slice_arena_len hm <|
      lp_jnz_ule (fun hp3sz_le => ?_) (fun _ => lp_jmp_done hClDone)
    have hp3sz_eq : (p + 3#64 + sz.setWidth 64).toNat = p.toNat + 3 + sz.toNat := by
      rw [lp_add64, hp3_eq, lp_z64]
      rw [hp3_eq, lp_z64]
      exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right hp30 3) sz.isLt) (by decide)
    change (p + 3#64 + sz.setWidth 64).toNat ≤ _ at hp3sz_le; rw [hp3sz_eq] at hp3sz_le
    have hp3sz_ar : p.toNat + 3 + sz.toNat ≤ ar.length :=
      hok.ar_len.symm ▸ Nat.le_trans hp3sz_le hok.arena_len_le
    refine lp_join_ro (fun _ =>
        lp_join_ro (fun _ => lp_jmp_done hClDone) fun _ hS =>
          head_wp_jnz rfl (fun _ => lp_jmp_done hS) fun _ =>
            lp_join_ro (fun _ => lp_join_ro (fun _ => lp_jmp_done hS) fun _ hA =>
                head_wp_jnz rfl (fun _ => lp_jmp_done hA) (fun _ => lp_jmp_done hA))
              fun _ hB => head_wp_jnz rfl (fun _ => lp_jmp_done hB) (fun _ => lp_jmp_done hB))
      fun _ hLitDone => ?_
    refine lp_loop_ro (ts := [.bool, .bool, i32]) (fun x => sz.toNat - x.2.2.1.toNat)
      (fun _ hL => lp_jmp_done hL) fun _ ⟨_, _, k, ⟨⟩⟩ hKLoop => ?_
    dsimp only
    refine lp_jnz_ult (fun hk_lt => ?_) (fun _ => lp_jmp_done hLitDone)
    have hk_ar : p.toNat + 3 + k.toNat < ar.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hp3sz_ar
    have hp3k_eq : (p + 3#64 + k.setWidth 64).toNat = p.toNat + 3 + k.toNat := by
      rw [lp_add64, hp3_eq, lp_z64]
      rw [hp3_eq, lp_z64]
      exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right hp30 3) k.isLt) (by decide)
    refine lp_add_imm <| lp_zext32 <| lp_add_var <| lp_ld_i32 hAr hp3k_eq hk_ar fun _ => ?_
    have hk1 : (k + 1#32).toNat = k.toNat + 1 :=
      lp_add32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt) sz.isLt)
    refine lp_join_ro (fun ⟨_, _, _, ⟨⟩⟩ => lp_add_imm <| head_wp_jump rfl rfl
        (hKLoop _ _ (hk1 ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _)) rfl)) fun _ hKNext => ?_
    refine lp_zext32 <| lp_jnz_ult (fun hld_lt => ?_) (fun _ => lp_jmp_done hKNext)
    rw [lp_z64, hnlits] at hld_lt
    refine lp_zext32 <| lp_ld_i8 hVals (lp_z64 _) (Nat.lt_of_lt_of_le hld_lt hcv_vlen) fun _ => ?_
    refine lp_jnz_i8_cmp0 (lp_jmp_done hLitDone) ?_
    refine lp_join_ro (fun ⟨_, _, ⟨⟩⟩ => lp_jmp_done hKNext) fun _ hKGe => ?_
    refine lp_jnz_i8_cmp0 ?_ (lp_jmp_done hKGe)
    exact lp_join_ro (fun ⟨_, _, ⟨⟩⟩ => lp_jmp_done hKGe) fun _ hKPar =>
      lp_jnz_and_cmp0 (lp_jmp_done hKPar) (lp_jmp_done hKPar)

end LeanQbe.T.Examples.Kissat.Proofs.Lucky
