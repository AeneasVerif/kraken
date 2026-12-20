/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivLoops
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas

/-!
# Derivation Source & Output Loop Helpers (`Vibesat.Proofs.XorGaussWasm.DerivSrcs`)

WP lemmas for the output-clearing loop (`vg_deriv_out_loop_wp`) and source-aggregation loop
(`vg_deriv_srcs_loop_wp`, splitting base vs. prior-step cases) of `vg_check_deriv_steps`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T FC.Head
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 1. Pure Nat, BitVec, Memory & Head-Step Micro-Kit -/

local macro "mkOp" c:term:arg args:term:arg : term =>
  `({ sig := _, code := $c, args := $args })

private theorem lt32_lt64 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 := Nat.lt_trans h (by decide)

private theorem add_mul_step {a k b c : Nat} (h : b < c) : a + k * b + k ≤ a + k * c := by
  rw [Nat.add_assoc, ← Nat.mul_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left k h) a

private theorem add_lt_of_add_le {a b c d : Nat} (hb : b < c) (hle : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb a) hle

private theorem add_add_le {a b c d e : Nat} (hbc : b + c ≤ d) (hd : a + d ≤ e) :
    a + b + c ≤ e := by
  rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hbc a) hd

private theorem bv8_zext32_xor (a b : BitVec 8) :
    (a.setWidth 32 ^^^ b.setWidth 32) = (a ^^^ b).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (a ^^^ b).isLt (by decide)), BitVec.toNat_xor]

public theorem rdU16At_ofNat16_setWidth (wmem : List UInt8) (off : Nat) :
    (BitVec.ofNat 16 (rdU16At wmem off).toNat).setWidth 32 = rdU16At wmem off := by
  have h16 := rdU16At_lt16 wmem off
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16,
    Nat.mod_eq_of_lt (Nat.lt_trans h16 (by decide))]

private theorem bv64_zext32_eq (x : BitVec 32) : x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt32_lt64 x.isLt)]

private theorem bv64_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv32_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv64_ofNat_add_zext_mul (off k : Nat) (x : BitVec 32) :
    BitVec.ofNat 64 off + x.setWidth 64 * BitVec.ofNat 64 k =
      BitVec.ofNat 64 (off + k * x.toNat) := by
  rw [bv64_zext32_eq, ← BitVec.ofNat_mul, Nat.mul_comm x.toNat k, ← BitVec.ofNat_add]

private theorem bv64_zext32_shl1 (v : BitVec 32) :
    v.setWidth 64 <<< (1 : Nat) = BitVec.ofNat 64 (2 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt32_lt64 v.isLt), Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]

private theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hb := Nat.lt_of_le_of_lt hle ha
  have hle' : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, bv64_ofNat_toNat_lt hb, bv64_ofNat_toNat_lt ha]; exact hle
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle', bv64_ofNat_toNat_lt ha, bv64_ofNat_toNat_lt hb,
    bv64_ofNat_toNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]

private theorem bv8_eq_of_setWidth32_eq {x : BitVec 8} {n : Nat} (hn : n < 256)
    (h : x.setWidth 32 = BitVec.ofNat 32 n) : x = BitVec.ofNat 8 n := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))] at ht
  exact BitVec.eq_of_toNat_eq (ht.trans (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]))

private theorem bool_xor_clear_step {a b c d : Bool}
    (h : (a != b) = d) : ((a != c) != (b != c)) = d := by
  cases a <;> cases b <;> cases c <;> exact h

private theorem sep_rot_mid {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm (p := A) (q := B), sep_assoc] at h; exact h

private theorem sep_swap_12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm (p := A) (q := B), sep_assoc] at h; exact h

private theorem carve_mark_vals_fwd {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {mrk : List (BitVec 8)} {W1 W2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrk) ⋆ W1 ⋆ W2) m) :
    (array (t := i8) h.mark mrk ⋆
      (array (t := i8) h.values vs.values ⋆ (DerivMarkValsRestMem hp h ext vs ⋆ (W1 ⋆ W2)))) m := by
  rw [sep_assoc, searchPrepMem_carve_mark_vals, sep_assoc, sep_assoc] at hm; exact hm

private theorem carve_mark_vals_bwd {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {mrk : List (BitVec 8)} {W1 W2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) h.mark mrk ⋆
      (array (t := i8) h.values vs.values ⋆ (DerivMarkValsRestMem hp h ext vs ⋆ (W1 ⋆ W2)))) m) :
    (SearchPrepMem hp h ext (vs.set .mark mrk) ⋆ W1 ⋆ W2) m := by
  rw [sep_assoc, searchPrepMem_carve_mark_vals, sep_assoc, sep_assoc]; exact hm

private theorem loadVal_wasm_bits {n : Nat} {P R : Mem 64 → Prop} {memBase : BitVec 64}
    {wmem : List UInt8} {off : Nat} {m : Mem 64}
    (hb : (Ty.bits n).bytes ≤ 2 ^ 64)
    (hoff : off + (Ty.bits n).bytes ≤ wmem.length) (hfit : wmem.length ≤ 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m (.bits n) (memBase + BitVec.ofNat 64 off) =
      some (BitVec.ofInt n (Int.ofBytes ((wmem.drop off).take (Ty.bits n).bytes))) := by
  have hm' := sep_rot_mid hm
  rw [wasmMemBytes, bytes_slice memBase wmem off (Ty.bits n).bytes hoff hfit, sep_assoc] at hm'
  have hlen : ((wmem.drop off).take (Ty.bits n).bytes).length = (Ty.bits n).bytes :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff)
  have hli := Mem.loadInt_sep _ (memBase + BitVec.ofNat 64 off) (Ty.bits n).bytes _ m hm' hlen hb
  change Option.bind (m.loadInt _ _) _ = _; rw [hli]; rfl

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem wp_load_wasm_i8 {P R : Mem 64 → Prop} {memBase addr : BitVec 64}
    {wmem : List UInt8} {off : Nat} {k : BitVec 8 → Expr Val Cont rs}
    (ha : addr = memBase + BitVec.ofNat 64 off) (hoff : off + 1 ≤ wmem.length)
    (hfit : wmem.length ≤ 2 ^ 64) (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 8 (rdU8 wmem off).toNat)) m) :
    wp Γ Q X (.load i8 (.var addr) k) m :=
  head_wp_load ha ((loadVal_wasm_bits (n := 8) (by decide) hoff hfit hm).trans
    (congrArg some (int_ofBytes_take1_drop_eq_rdU8 hoff))) hk

private theorem wp_load_wasm_i16 {P R : Mem 64 → Prop} {memBase addr : BitVec 64}
    {wmem : List UInt8} {off : Nat} {k : BitVec 16 → Expr Val Cont rs}
    (ha : addr = memBase + BitVec.ofNat 64 off) (hoff : off + 2 ≤ wmem.length)
    (hfit : wmem.length ≤ 2 ^ 64) (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 16 (rdU16At wmem off).toNat)) m) :
    wp Γ Q X (.load i16 (.var addr) k) m :=
  head_wp_load ha ((loadVal_wasm_bits (n := 16) (by decide) hoff hfit hm).trans
    (congrArg some (int_ofBytes_take2_drop_eq_rdU16At hoff))) hk

private theorem wp_load_wasm_i32 {P R : Mem 64 → Prop} {memBase addr : BitVec 64}
    {wmem : List UInt8} {off : Nat} {k : BitVec 32 → Expr Val Cont rs}
    (ha : addr = memBase + BitVec.ofNat 64 off) (hoff : off + 4 ≤ wmem.length)
    (hfit : wmem.length ≤ 2 ^ 64) (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At wmem off)) m) :
    wp Γ Q X (.load i32 (.var addr) k) m :=
  head_wp_load ha ((loadVal_wasm_bits (n := 32) (by decide) hoff hfit hm).trans
    (congrArg some (int_ofBytes_take4_drop_eq_rdU32At hoff))) hk

private theorem ds_load_i8 {base addr : BitVec 64} {xs : List (BitVec 8)} {i : Nat}
    {R : Mem 64 → Prop} {k : BitVec 8 → Expr Val Cont rs}
    (heq : addr = base + BitVec.ofNat 64 i) (hi : i < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (.load i8 (.var addr) k) m :=
  wp_load_array (t := i8) (by decide)
    (by change addr = base + BitVec.ofNat 64 (1 * i); rw [Nat.one_mul]; exact heq) hi hm hk

private theorem ds_store_i8 {base addr : BitVec 64} {xs : List (BitVec 8)} {i : Nat}
    {v : BitVec 8} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (heq : addr = base + BitVec.ofNat 64 i) (hi : i < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i8) base (xs.set i v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) (.var v) (.var addr) k) m :=
  wp_store_array (t := i8) (by decide)
    (by change addr = base + BitVec.ofNat 64 (1 * i); rw [Nat.one_mul]; exact heq) hi hm hk

private theorem ds_jnz_ult {n : Nat} {a b : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X e₁ m) (hf : b.toNat ≤ a.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (mkOp (.cmp .ult (.bits n) .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.fst) e₁ e₂) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem ds_jnz_uge {n : Nat} {a b : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.toNat ≤ a.toNat → wp Γ Q X e₁ m) (hf : a.toNat < b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (mkOp (.cmp .uge (.bits n) .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.fst) e₁ e₂) m :=
  head_wp_cmp_uge (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem ds_zext_jnz_uge {x : BitVec 32} {lim : Nat} {e₁ e₂ : Expr Val Cont rs}
    (hlim : lim < 2 ^ 64)
    (ht : lim ≤ x.toNat → wp Γ Q X e₁ m) (hf : x.toNat < lim → wp Γ Q X e₂ m) :
    wp Γ Q X
      (.let_ (mkOp (.zext 32 64) (.var x, ())) fun p1 =>
       .let_ (mkOp (.cmp .uge i64 .bool rfl) (.var p1.fst, .var (BitVec.ofNat 64 lim), ()))
         fun p2 => .jnz (.var p2.fst) e₁ e₂) m :=
  head_wp_zext (va := x) rfl (by decide) <| ds_jnz_uge
    (fun h => ht (by rw [bv64_zext32_eq, bv64_ofNat_toNat_lt (lt32_lt64 x.isLt),
      bv64_ofNat_toNat_lt hlim] at h; exact h))
    (fun h => hf (by rw [bv64_zext32_eq, bv64_ofNat_toNat_lt (lt32_lt64 x.isLt),
      bv64_ofNat_toNat_lt hlim] at h; exact h))

private theorem ds_zext_jnz_ult {x : BitVec 32} {lim : Nat} {e₁ e₂ : Expr Val Cont rs}
    (hlim : lim < 2 ^ 64)
    (ht : x.toNat < lim → wp Γ Q X e₁ m) (hf : lim ≤ x.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X
      (.let_ (mkOp (.zext 32 64) (.var x, ())) fun p1 =>
       .let_ (mkOp (.cmp .ult i64 .bool rfl) (.var p1.fst, .var (BitVec.ofNat 64 lim), ()))
         fun p2 => .jnz (.var p2.fst) e₁ e₂) m :=
  head_wp_zext (va := x) rfl (by decide) <| ds_jnz_ult
    (fun h => ht (by rw [bv64_zext32_eq, bv64_ofNat_toNat_lt (lt32_lt64 x.isLt),
      bv64_ofNat_toNat_lt hlim] at h; exact h))
    (fun h => hf (by rw [bv64_zext32_eq, bv64_ofNat_toNat_lt (lt32_lt64 x.isLt),
      bv64_ofNat_toNat_lt hlim] at h; exact h))

private theorem ds_zext {n w : Nat} {va : BitVec n} {k : K1 rs (.bits w)}
    (hle : n ≤ w) (h : wp Γ Q X (k (va.setWidth w, ())) m) :
    wp Γ Q X (.let_ (mkOp (.zext n w) (.var va, ())) k) m := head_wp_zext (va := va) rfl hle h

private theorem ds_add_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va + vb, ())) m) :
    wp Γ Q X (.let_ (mkOp (.add (.bits n)) (.var va, .var vb, ())) k) m :=
  head_wp_add (va := va) (vb := vb) rfl rfl h

private theorem ds_add_vi {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va + vb, ())) m) :
    wp Γ Q X (.let_ (mkOp (.add (.bits n)) (.var va, .imm vb, ())) k) m :=
  head_wp_add (va := va) (vb := vb) rfl rfl h

private theorem ds_add_ofNat {a c : Nat} {k : K1 rs i64}
    (h : wp Γ Q X (k (BitVec.ofNat 64 (a + c), ())) m) :
    wp Γ Q X (.let_ (mkOp (.add i64) (.var (BitVec.ofNat 64 a), .imm (BitVec.ofNat 64 c), ()))
      k) m :=
  ds_add_vi (by rw [← BitVec.ofNat_add]; exact h)

private theorem ds_zext_mul_add {base k : Nat} {x : BitVec 32} {cont : K1 rs i64}
    (h : wp Γ Q X (cont (BitVec.ofNat 64 (base + k * x.toNat), ())) m) :
    wp Γ Q X
      (.let_ (mkOp (.zext 32 64) (.var x, ())) fun p1 =>
       .let_ (mkOp (.mul i64) (.var p1.fst, .imm (BitVec.ofNat 64 k), ())) fun p2 =>
       .let_ (mkOp (.add i64) (.var (BitVec.ofNat 64 base), .var p2.fst, ())) cont) m :=
  ds_zext (by decide) <| head_wp_mul (va := x.setWidth 64) (vb := BitVec.ofNat 64 k) rfl rfl <|
  ds_add_vv <| by rw [bv64_ofNat_add_zext_mul]; exact h

private theorem ds_rd32_idx {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase : BitVec 64} {base idx : Nat} {x : BitVec 32} {wmem : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec) (hx : x.toNat = idx)
    (hfit : base + 4 * idx + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At wmem (base + 4 * idx), ())) m) :
    wp Γ Q X
      (.let_ (mkOp (.zext 32 64) (.var x, ())) fun p1 =>
       .let_ (mkOp (.mul i64) (.var p1.fst, .imm 4#64, ())) fun p2 =>
       .let_ (mkOp (.add i64) (.var (BitVec.ofNat 64 base), .var p2.fst, ())) fun p3 =>
       .call (as := [i64, i64]) (bs := [i32]) "vg_rd32" (.var memBase, .var p3.fst, ()) k) m := by
  have hlt64 : base + 4 * idx < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hfit) hw64
  refine ds_zext_mul_add ?_; rw [hx]
  refine prep_vg_rd32 hRd32 (by rw [bv64_ofNat_toNat_lt hlt64]; exact hfit) hw64 hm ?_
  rw [bv64_ofNat_toNat_lt hlt64]; exact hk

private theorem ds_rd8_off {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase : BitVec 64} {a c : Nat} {wmem : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec) (hfit : a + c + 1 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 wmem (a + c)).toNat, ())) m) :
    wp Γ Q X
      (.let_ (mkOp (.add i64) (.var (BitVec.ofNat 64 a), .imm (BitVec.ofNat 64 c), ())) fun p =>
       .call (as := [i64, i64]) (bs := [i32]) "vg_rd8" (.var memBase, .var p.fst, ()) k) m := by
  have hlt64 : a + c < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 1) hfit) hw64
  refine ds_add_ofNat <| prep_vg_rd8 hRd8 (by rw [bv64_ofNat_toNat_lt hlt64]; exact hfit) hw64 hm ?_
  rw [bv64_ofNat_toNat_lt hlt64]; exact hk

private theorem ds_xor_par {p8 : BitVec 8} (rhs8 : BitVec 8) {b : UInt8} {k : K1 rs i32}
    (hb : BitVec.ofNat 32 b.toNat = rhs8.setWidth 32)
    (h : wp Γ Q X (k ((p8 ^^^ rhs8).setWidth 32, ())) m) :
    wp Γ Q X (.let_ (mkOp (.xor i32)
      (.var (p8.setWidth 32), .var (BitVec.ofNat 32 b.toNat), ())) k) m :=
  head_wp_xor (va := p8.setWidth 32) (vb := BitVec.ofNat 32 b.toNat) rfl rfl
    (by rw [hb, bv8_zext32_xor]; exact h)

private theorem ds_chk_u8_eq1 {b : BitVec 8} {JsFail : Cont []} {eOk : Expr Val Cont rs}
    (hFail : JsFail () m) (hOk : b = 1#8 → wp Γ Q X eOk m) :
    wp Γ Q X
      (.let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p1 =>
       .let_ (mkOp (.zext 8 32) (.var b, ())) fun p2 =>
       .let_ (mkOp (.zext 8 32) (.var p1.fst, ())) fun p3 =>
       .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p2.fst, .var p3.fst, ())) fun p4 =>
       .jnz (.var p4.fst) (.jump JsFail ()) eOk) m :=
  head_wp_trunc_lit (by decide) (by decide : (1#32 : BitVec 32).setWidth 8 = 1#8) <|
  ds_zext (by decide) <|
  head_wp_zext_lit (by decide) (by decide : (1#8 : BitVec 8).setWidth 32 = 1#32) <|
  head_wp_cmp_ne (va := b.setWidth 32) (vb := 1#32) rfl rfl <| head_wp_jnz rfl
    (fun _ => hFail) (fun h => hOk (bv8_eq_of_setWidth32_eq (by decide) (bne_eq_false_iff_eq.mp h)))

private theorem ds_ord_guard {idx32 cur prev : BitVec 32} {JsFail JsOk : Cont []}
    (hFail : JsFail () m) (hOk : (0 < idx32.toNat → prev.toNat < cur.toNat) → JsOk () m) :
    wp Γ Q X
      (.let_ (mkOp (.cmp .ugt i32 .bool rfl) (.var idx32, .imm 0#32, ())) fun p =>
       .jnz (.var p.fst)
         (.let_ (mkOp (.cmp .ule i32 .bool rfl) (.var cur, .var prev, ())) fun p =>
          .jnz (.var p.fst) (.jump JsFail ()) (.jump JsOk ()))
         (.jump JsOk ())) m :=
  head_wp_cmp_ugt (va := idx32) (vb := 0#32) rfl rfl <| head_wp_jnz rfl
    (fun _ => head_wp_cmp_ule (va := cur) (vb := prev) rfl rfl <| head_wp_jnz rfl
      (fun _ => hFail) (fun h => hOk fun _ => Nat.lt_of_not_le (of_decide_eq_false h)))
    (fun h => hOk fun hp => absurd hp (Nat.not_lt.mpr (Nat.le_of_not_lt (of_decide_eq_false h))))

end HeadComb

/-! ## 2. Output-Clearing Loop (`vg_deriv_out_loop_wp`) -/

@[expose] public noncomputable def vgDerivOutLoopExpr (memBase tqAddr mrkPtr tcnt ovBase : Val i64)
    (outK : Val i32) (pVals curVars : Val i64) (afterLoop : Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .group (fun Js_2 =>
    .cons (fun (p_79 : Tup Val [i32, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl) (.var p_79.snd.fst, .var outK, ())) fun p_80 =>
      .jnz (.var p_80.fst)
        (.let_ (mkOp (.zext 32 64) (.var p_79.snd.fst, ())) fun p_81 =>
         .let_ (mkOp (.mul i64) (.var p_81.fst, .imm 4#64, ())) fun p_82 =>
         .let_ (mkOp (.add i64) (.var ovBase, .var p_82.fst, ())) fun p_83 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
           (.var memBase, .var p_83.fst, ()) fun p =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var mrkPtr, .var tqAddr, .var tcnt, ()) fun (_ : Tup Val []) =>
               .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_84 =>
         .let_ (mkOp (.cmp .uge i64 .bool rfl) (.var p_84.fst, .var curVars, ())) fun p_85 =>
         .jnz (.var p_85.fst) (.jump Js.fst ())
           (.group (fun _Js_3 =>
              .cons (fun (_ : Tup Val []) =>
                .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_86 =>
                .let_ (mkOp (.sext 32 64) (.imm 1#32, ())) fun p_87 =>
                .let_ (mkOp (.shl i64) (.var p_86.fst, .var p_87.fst, ())) fun p_88 =>
                .let_ (mkOp (.add i64) (.var pVals, .var p_88.fst, ())) fun p_89 =>
                .load i8 (.var p_89.fst) fun ld =>
                .let_ (mkOp (.trunc 32 8) (.imm 0#32, ())) fun p_90 =>
                .let_ (mkOp (.sext 8 32) (.var ld, ())) fun p_91 =>
                .let_ (mkOp (.sext 8 32) (.var p_90.fst, ())) fun p_92 =>
                .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p_91.fst, .var p_92.fst, ())) fun p_93 =>
                .jnz (.var p_93.fst) (.jump Js.fst ())
                  (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_94 =>
                   .let_ (mkOp (.add i64) (.var mrkPtr, .var p_94.fst, ())) fun p_95 =>
                   .load i8 (.var p_95.fst) fun ld =>
                   .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_96 =>
                   .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_97 =>
                   .let_ (mkOp (.zext 8 32) (.var p_96.fst, ())) fun p_98 =>
                   .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p_97.fst, .var p_98.fst, ()))
                     fun p_99 =>
                   .jnz (.var p_99.fst) (.jump Js.fst ())
                     (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_100 =>
                      .let_ (mkOp (.add i64) (.var mrkPtr, .var p_100.fst, ())) fun p_101 =>
                      .let_ (mkOp (.trunc 32 8) (.imm 0#32, ())) fun p_102 =>
                      .store (t := i8) (.var p_102.fst) (.var p_101.fst)
                        (.let_ (mkOp (.add i32) (.var p_79.snd.fst, .imm 1#32, ())) fun p_103 =>
                         .jump Js_2.fst (.var p.fst, .var p_103.fst, ()))))) .nil)
            fun Js_3 =>
            .let_ (mkOp (.cmp .ugt i32 .bool rfl) (.var p_79.snd.fst, .imm 0#32, ())) fun p_86 =>
            .jnz (.var p_86.fst)
              (.let_ (mkOp (.cmp .ule i32 .bool rfl) (.var p.fst, .var p_79.fst, ())) fun p =>
               .jnz (.var p.fst) (.jump Js.fst ()) (.jump Js_3.fst ()))
              (.jump Js_3.fst ())))
        afterLoop) .nil) fun Js_2 => .jump Js_2.fst (.imm 0#32, .imm 0#32, ())

public theorem vg_deriv_out_loop_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tcnt ovOff : Nat}
    {outK : BitVec 32} {rhs : BitVec 8}
    {mrkInit : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen : wmem.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (htqEnd : tqOff + 4 * tcnt ≤ wmem0.length)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hovEnd : ovOff + 4 * outK.toNat ≤ wmem0.length)
    (_hrhs : rhs.toNat ≤ 1)
    (hmrkLen : mrkInit.length = h.max_vars.toNat)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkInit[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkInit[v]? = vs.mark[v]?)
    (hxorInit : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      xorMrkSum mrkInit α h.cur_vars.toNat = (rhs == 1#8))
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkInit) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (mrkEnd : List (BitVec 8)) (mAfter : Mem 64),
      let ovs := (List.range outK.toNat).map fun oi => (rdU32At wmem (ovOff + 4 * oi)).toNat
      List.Pairwise (fun a b => a < b) ovs →
      (∀ v ∈ ovs, v < h.cur_vars.toNat) →
      mrkEnd.length = h.max_vars.toNat →
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkEnd[v]? = vs.mark[v]?) →
      (∀ α, CNF.Sat α (cnfOfClauses F_cur) →
        (xorMrkSum mrkEnd α h.cur_vars.toNat != xorEvalVars α ovs) = (rhs == 1#8)) →
      (SearchPrepMem hp h ext (vs.set .mark mrkEnd) ⋆ wasmMemBytes memBase wmem ⋆ R) mAfter →
      wp Γ Q X afterLoop mAfter) :
    wp Γ Q X
      (vgDerivOutLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) h.mark
        (BitVec.ofNat 64 tcnt) (BitVec.ofNat 64 ovOff) outK
        h.values (BitVec.ofNat 64 h.cur_vars.toNat) afterLoop) m := by
  have hcm := hx.bounds.dense.cur_vars_le
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat :=
    hx.lens .values preprocessArrs_has_values
  let ovs : List Nat := (List.range outK.toNat).map fun oi => (rdU32At wmem (ovOff + 4 * oi)).toNat
  have hovs_len : ovs.length = outK.toNat := by
    dsimp only [ovs]; rw [List.length_map, List.length_range]
  let Inv : BitVec 32 × Nat × List (BitVec 8) → Mem 64 → Prop := fun (prev, oi, mrkCur) m' =>
    oi ≤ outK.toNat ∧
    (0 < oi → prev.toNat = (rdU32At wmem (ovOff + 4 * (oi - 1))).toNat) ∧
    List.Pairwise (fun a b => a < b) (ovs.take oi) ∧
    (∀ v ∈ ovs.take oi, v < h.cur_vars.toNat) ∧ mrkCur.length = h.max_vars.toNat ∧
    (∀ v < h.cur_vars.toNat,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8) ∧
    (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?) ∧
    (∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      (xorMrkSum mrkCur α h.cur_vars.toNat != xorEvalVars α (ovs.take oi)) = (rhs == 1#8)) ∧
    (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m'
  unfold vgDerivOutLoopExpr
  refine wp_while_record_mem (fun st => (st.1, BitVec.ofNat 32 st.2.1, ()))
    (fun st => outK.toNat - st.2.1) Inv ?_ ?_
  · intro J hJ
    exact head_wp_jump rfl rfl (hJ (0#32, 0, mrkInit) m
      ⟨Nat.zero_le _, fun h0 => absurd h0 (Nat.not_lt_zero _), List.Pairwise.nil,
        fun _ h0 => absurd h0 List.not_mem_nil, hmrkLen, hmrkZeroOut, hmrkTail,
        fun α hα => by rw [List.take_zero, xorEvalVars_nil, Bool.bne_false]; exact hxorInit α hα,
        hm⟩)
  · rintro J ⟨prev, oi, mrkCur⟩ m'
      ⟨hoiLe, hprevEq, hpairC, hovLtC, hmrkLenC, hmrkZeroC, hmrkTailC, hxorC, hm'_fold⟩ ih
    dsimp only
    have hoi_bv : (BitVec.ofNat 32 oi).toNat = oi :=
      bv32_ofNat_toNat_lt (Nat.lt_of_le_of_lt hoiLe outK.isLt)
    refine ds_jnz_ult (fun hlt => ?_) (fun hge => ?_)
    · have hoi_lt : oi < outK.toNat := hoi_bv ▸ hlt
      let v32 := rdU32At wmem (ovOff + 4 * oi)
      refine ds_rd32_idx hRd32 hoi_bv (hwlen.symm ▸ Nat.le_trans (add_mul_step hoi_lt) hovEnd)
        (lt32_lt64 (hwlen ▸ hwlt)) hm'_fold <|
        wp_join_group (fun _ mFail => mFail = m')
          (fun _ _ _ hmEq => hmEq ▸ vg_clear_marks_deriv_step hClr hx hwlen hpres
            (hwlen ▸ hwlt) (hwlen ▸ htqEnd) hmrkLenC hmrkZeroC hmrkTailC htqLt hm'_fold hFail)
          fun Js hJs => ds_zext_jnz_uge h.cur_vars.isLt (fun _ => hJs () m' rfl) fun hv_lt_cv => ?_
      have hv_lt_mv : v32.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hv_lt_cv hcm
      have hv2_lt : 2 * v32.toNat < vs.values.length :=
        hvals_len.symm ▸ Nat.mul_lt_mul_of_pos_left hv_lt_mv (by decide)
      have hv_lt_mrk : v32.toNat < mrkCur.length := hmrkLenC.symm ▸ hv_lt_mv
      refine wp_join_group (fun _ mOk => (0 < oi → prev.toNat < v32.toNat) ∧ mOk = m')
        (fun _ _ mOk ⟨hinc, hmEq⟩ => ?_)
        (fun Js_3 hJs_3 => ds_ord_guard (hJs () m' rfl) fun hinc =>
          hJs_3 () m' ⟨fun hpos => hinc (hoi_bv.symm ▸ hpos), rfl⟩)
      subst mOk
      have hmCarved := carve_mark_vals_fwd hm'_fold
      refine ds_zext (by decide) <| head_wp_sext (va := 1#32) rfl (by decide) <|
        head_wp_shl_imm (va := v32.setWidth 64) rfl
          (by decide : (BitVec.signExtend 64 1#32).toNat % 64 = 1) <|
        ds_add_vv <| ds_load_i8 (by rw [bv64_zext32_shl1]) hv2_lt (sep_swap_12 hmCarved) <|
        head_wp_trunc_lit (by decide) (by decide : (0#32 : BitVec 32).setWidth 8 = 0#8) <|
        head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
        head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun _ => hJs () m' rfl) fun _ =>
        ds_zext (by decide) <| ds_add_vv <|
        ds_load_i8 (by rw [bv64_zext32_eq]) hv_lt_mrk hmCarved <|
        ds_chk_u8_eq1 (hJs () m' rfl) fun hmrk1 =>
        ds_zext (by decide) <| ds_add_vv <|
        head_wp_trunc_lit (by decide) (by decide : (0#32 : BitVec 32).setWidth 8 = 0#8) <|
        ds_store_i8 (by rw [bv64_zext32_eq]) hv_lt_mrk hmCarved fun mNext hmNext =>
        ds_add_vi <|
        head_wp_jump rfl (by
          change (v32, BitVec.ofNat 32 oi + 1#32, ()) = (v32, BitVec.ofNat 32 (oi + 1), ())
          rw [← BitVec.ofNat_add]) <|
        ih (v32, oi + 1, mrkCur.set v32.toNat 0#8) mNext
          (Nat.sub_lt_sub_left hoi_lt (Nat.lt_succ_self oi)) ?_
      have htake_len : (ovs.take oi).length = oi := List.length_take_of_le (hovs_len.symm ▸ hoiLe)
      have hovs_succ : ovs.take (oi + 1) = ovs.take oi ++ [v32.toNat] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (hovs_len.symm ▸ hoi_lt),
          Option.toList_some]
        dsimp only [ovs, v32]; rw [List.getElem_map, List.getElem_range]
      have hpair' : List.Pairwise (fun a b => a < b) (ovs.take (oi + 1)) := by
        rw [hovs_succ, List.pairwise_append]
        refine ⟨hpairC, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
        have hk' : k < oi := htake_len ▸ hk
        have hpos : 0 < oi := Nat.lt_of_le_of_lt (Nat.zero_le k) hk'
        rw [List.getElem_take]
        refine Nat.lt_of_le_of_lt ?_ (hinc hpos)
        rw [hprevEq hpos]
        rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk') with hlt' | rfl
        · have hrel := List.pairwise_iff_getElem.mp hpairC k (oi - 1) hk
            (htake_len.symm ▸ Nat.sub_lt hpos (by decide)) hlt'
          rw [List.getElem_take, List.getElem_take] at hrel
          dsimp only [ovs] at hrel ⊢
          rw [List.getElem_map, List.getElem_range] at hrel ⊢
          rw [List.getElem_map, List.getElem_range] at hrel
          exact Nat.le_of_lt hrel
        · dsimp only [ovs]; rw [List.getElem_map, List.getElem_range]; exact Nat.le_refl _
      refine ⟨hoi_lt, fun _ => rfl, hpair', ?_, List.length_set.trans hmrkLenC, ?_, ?_, ?_,
        carve_mark_vals_bwd hmNext⟩
      · rw [hovs_succ]; intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hovLtC v h1
        · rw [List.mem_singleton.mp h2]; exact hv_lt_cv
      · intro v hv hnot
        by_cases hveq : v = v32.toNat
        · subst hveq; rw [List.getElem?_set_self hv_lt_mrk]; rfl
        · rw [List.getElem?_set_ne (Ne.symm hveq)]; exact hmrkZeroC v hv hnot
      · intro v hv1 hv2
        rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv_lt_cv hv1))]
        exact hmrkTailC v hv1 hv2
      · intro α hα
        have hclear := xorMrkSum_clear1 mrkCur α hv_lt_cv
          (by rw [List.getElem?_eq_getElem hv_lt_mrk, Option.getD_some]; exact hmrk1)
        rw [hovs_succ, xorEvalVars_append, xorEvalVars_singleton, hclear]
        exact bool_xor_clear_step (hxorC α hα)
    · have hoi_eq : oi = outK.toNat := Nat.le_antisymm hoiLe (hoi_bv ▸ hge)
      subst hoi_eq
      have htake : ovs.take outK.toNat = ovs := List.take_of_length_le (Nat.le_of_eq hovs_len)
      rw [htake] at hpairC hovLtC hxorC
      exact hAfter mrkCur m' hpairC hovLtC hmrkLenC hmrkZeroC hmrkTailC hxorC hm'_fold

/-! ## 3. Source-Aggregation Loop (`vg_deriv_srcs_loop_wp`) -/

@[expose] public noncomputable def vgDerivSrcsLoopExpr
    (memBase baseOff roAddr soAddr tqAddr tqCap pMark nb stepCur : Val i64)
    (nSrcs outId : Val i32)
    (afterLoop : Val i32 → Val i64 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .group (fun Js_1 =>
    .cons (fun (p_72 : Tup Val [i32, i64, i32, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl)
          (.var p_72.snd.snd.snd.fst, .var nSrcs, ())) fun p_73 =>
      .jnz (.var p_73.fst)
        (.let_ (mkOp (.add i64) (.var stepCur, .imm 12#64, ())) fun p_74 =>
         .let_ (mkOp (.zext 32 64) (.var p_72.snd.snd.snd.fst, ())) fun p_75 =>
         .let_ (mkOp (.mul i64) (.var p_75.fst, .imm 4#64, ())) fun p_76 =>
         .let_ (mkOp (.add i64) (.var p_74.fst, .var p_76.fst, ())) fun p_77 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
           (.var memBase, .var p_77.fst, ()) fun p_78 =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var pMark, .var tqAddr, .var p_72.snd.fst, ())
               fun (_ : Tup Val []) => .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.cmp .uge i32 .bool rfl)
             (.var p_78.fst, .var outId, ())) fun p_79 =>
         .jnz (.var p_79.fst) (.jump Js.fst ())
           (.group (fun _Js_2 =>
              .cons (fun (_ : Tup Val []) =>
                .let_ (mkOp (.zext 32 64) (.var p_78.fst, ())) fun p_80 =>
                .let_ (mkOp (.add i64) (.var roAddr, .var p_80.fst, ())) fun p_82 =>
                .load i8 (.var p_82.fst) fun ld =>
                .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_83 =>
                .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_84 =>
                .let_ (mkOp (.zext 8 32) (.var p_83.fst, ())) fun p_85 =>
                .let_ (mkOp (.cmp .ne i32 .bool rfl)
                    (.var p_84.fst, .var p_85.fst, ())) fun p_86 =>
                .jnz (.var p_86.fst) (.jump Js.fst ())
                  (.group (fun _Js =>
                     .cons (fun (p : Tup Val [i32, i64]) =>
                       .let_ (mkOp (.add i32)
                           (.var p_72.snd.snd.snd.fst, .imm 1#32, ())) fun p_87 =>
                       .jump Js_1.fst
                         (.var p.fst, .var p.snd.fst, .var p_78.fst, .var p_87.fst, ()))
                     .nil) fun Js =>
                   .let_ (mkOp (.zext 32 64) (.var p_78.fst, ())) fun p_87 =>
                   .let_ (mkOp (.cmp .ult i64 .bool rfl)
                       (.var p_87.fst, .var nb, ())) fun p_88 =>
                   .jnz (.var p_88.fst)
                     (.let_ (mkOp (.zext 32 64) (.var p_78.fst, ())) fun p_89 =>
                      .let_ (mkOp (.mul i64) (.var p_89.fst, .imm 32#64, ())) fun p_90 =>
                      .let_ (mkOp (.add i64) (.var baseOff, .var p_90.fst, ())) fun p_91 =>
                      .let_ (mkOp (.add i64) (.var p_91.fst, .imm 1#64, ())) fun p_92 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_92.fst, ()) fun p_93 =>
                      .let_ (mkOp (.add i64) (.var p_91.fst, .imm 2#64, ())) fun p_94 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_94.fst, ()) fun p_95 =>
                      .let_ (mkOp (.xor i32)
                          (.var p_72.fst, .var p_95.fst, ())) fun p_96 =>
                      vgDerivBaseToggleLoopExpr memBase tqAddr pMark tqCap p_91.fst p_93.fst
                        (fun p_tcnt => .jump Js.fst (.var p_96.fst, .var p_tcnt, ()))
                        p_72.snd.fst)
                     (.let_ (mkOp (.zext 32 64) (.var p_78.fst, ())) fun p_89 =>
                      .let_ (mkOp (.sub i64) (.var p_89.fst, .var nb, ())) fun p_90 =>
                      .let_ (mkOp (.mul i64) (.var p_90.fst, .imm 4#64, ())) fun p_91 =>
                      .let_ (mkOp (.add i64) (.var soAddr, .var p_91.fst, ())) fun p_92 =>
                      .load i32 (.var p_92.fst) fun ld =>
                      .let_ (mkOp (.zext 32 64) (.var ld, ())) fun p_93 =>
                      .let_ (mkOp (.add i64) (.var memBase, .var p_93.fst, ())) fun p_94 =>
                      .let_ (mkOp (.add i64) (.var p_94.fst, .imm 4#64, ())) fun p_95 =>
                      .load i16 (.var p_95.fst) fun ld =>
                      .let_ (mkOp (.zext 16 32) (.var ld, ())) fun p_96 =>
                      .let_ (mkOp (.add i64) (.var p_93.fst, .imm 6#64, ())) fun p_97 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_97.fst, ()) fun p_98 =>
                      .let_ (mkOp (.add i64) (.var p_93.fst, .imm 7#64, ())) fun p_99 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_99.fst, ()) fun p_100 =>
                      .let_ (mkOp (.xor i32)
                          (.var p_72.fst, .var p_100.fst, ())) fun p_101 =>
                      .let_ (mkOp (.add i64) (.var p_93.fst, .imm 12#64, ())) fun p_102 =>
                      .let_ (mkOp (.zext 32 64) (.var p_96.fst, ())) fun p_103 =>
                      .let_ (mkOp (.mul i64) (.var p_103.fst, .imm 4#64, ())) fun p_104 =>
                      .let_ (mkOp (.add i64) (.var p_102.fst, .var p_104.fst, ())) fun p_105 =>
                      vgDerivToggleLoopExpr false memBase tqAddr pMark tqCap p_105.fst p_98.fst
                        (fun p_tcnt => .jump Js.fst (.var p_101.fst, .var p_tcnt, ()))
                        p_72.snd.fst))) .nil) fun Js_2 =>
            .let_ (mkOp (.cmp .ugt i32 .bool rfl)
                (.var p_72.snd.snd.snd.fst, .imm 0#32, ())) fun p =>
            .jnz (.var p.fst)
              (.let_ (mkOp (.cmp .ule i32 .bool rfl)
                  (.var p_78.fst, .var p_72.snd.snd.fst, ())) fun p =>
               .jnz (.var p.fst) (.jump Js.fst ()) (.jump Js_2.fst ()))
              (.jump Js_2.fst ())))
        (afterLoop p_72.fst p_72.snd.fst)) .nil)
    fun Js_1 => .jump Js_1.fst (.imm 0#32, .imm 0#64, .imm 0#32, .imm 0#32, ())

private def SrcsInv (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) (wmem0 wmemInit : List UInt8)
    (memBase : BitVec 64) (roOff tqOff tqCap nb : Nat) (R : Mem 64 → Prop)
    (parity8 : BitVec 8) (tcnt : Nat) (mrkCur : List (BitVec 8))
    (wmemCur : List UInt8) (m : Mem 64) : Prop :=
  parity8.toNat ≤ 1 ∧ tcnt ≤ tqCap ∧ wmemCur.length = wmem0.length ∧
  (∀ i < tqOff, wmemCur[i]? = wmemInit[i]?) ∧ (∀ i < roOff + nb, wmemCur[i]? = wmem0[i]?) ∧
  (∀ j < tcnt, (rdU32At wmemCur (tqOff + 4 * j)).toNat < h.cur_vars.toNat) ∧
  mrkCur.length = h.max_vars.toNat ∧
  (∀ v < h.cur_vars.toNat, mrkCur[v]?.getD 0#8 = 0#8 ∨ mrkCur[v]?.getD 0#8 = 1#8) ∧
  (∀ v < h.cur_vars.toNat,
    (∀ j < tcnt, (rdU32At wmemCur (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8) ∧
  (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?) ∧
  (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
    xorMrkSum mrkCur α h.cur_vars.toNat = (parity8 == 1#8)) ∧
  (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmemCur ⋆ R) m

public theorem vg_deriv_srcs_loop_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmemInit : List UInt8}
    {memBase : BitVec 64} {baseOff roOff soOff outEnd tqOff tqCap nb st scOff nSrcs : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Val i32 → Val i64 → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen : wmemInit.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmemInit[i]? = wmem0[i]?)
    (hPool : XorRowPoolInv wmemInit baseOff roOff soOff outEnd h.cur_vars.toNat nb st F_cur)
    (hBaseRow : ∀ b < nb, (rdU8 wmem0 (roOff + b)).toNat = 1 →
      1 ≤ baseRecK wmem0 baseOff b ∧ baseRecK wmem0 baseOff b ≤ 5 ∧
      (baseRecRhs wmem0 baseOff b).toNat ≤ 1 ∧
      (∀ v ∈ baseRecVars wmem0 baseOff b, v < h.cur_vars.toNat) ∧
      XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem0 baseOff b)
        (baseRecRhs wmem0 baseOff b == 1#8))
    (hBaseOut : baseOff + 32 * nb ≤ outEnd)
    (houtRo : outEnd ≤ roOff)
    (hroSo : roOff + nb + st ≤ soOff)
    (hsoTq : soOff + 4 * st ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (hscSrcs : scOff + 12 + 4 * nSrcs ≤ outEnd)
    (hnSrcsLt : nSrcs < 2 ^ 16)
    (hOutId : nb + st < 2 ^ 32)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hAfter : ∀ (parity8 : BitVec 8) (tcnt : Nat) (mrkEnd : List (BitVec 8))
      (wmemEnd : List UInt8) (mEnd : Mem 64),
      parity8.toNat ≤ 1 →
      (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
        xorMrkSum mrkEnd α h.cur_vars.toNat = (parity8 == 1#8)) →
      wmemEnd.length = wmem0.length →
      tcnt ≤ tqCap →
      (∀ i < tqOff, wmemEnd[i]? = wmemInit[i]?) →
      (∀ i < roOff + nb, wmemEnd[i]? = wmem0[i]?) →
      (∀ j < tcnt, (rdU32At wmemEnd (tqOff + 4 * j)).toNat < h.cur_vars.toNat) →
      mrkEnd.length = h.max_vars.toNat →
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcnt, (rdU32At wmemEnd (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkEnd[v]? = vs.mark[v]?) →
      (SearchPrepMem hp h ext (vs.set .mark mrkEnd) ⋆ wasmMemBytes memBase wmemEnd ⋆ R) mEnd →
      wp Γ Q X (afterLoop (parity8.setWidth 32) (BitVec.ofNat 64 tcnt)) mEnd) :
    wp Γ Q X
      (vgDerivSrcsLoopExpr memBase (BitVec.ofNat 64 baseOff) (memBase + BitVec.ofNat 64 roOff)
        (memBase + BitVec.ofNat 64 soOff) (memBase + BitVec.ofNat 64 tqOff)
        (BitVec.ofNat 64 tqCap) h.mark (BitVec.ofNat 64 nb) (BitVec.ofNat 64 scOff)
        (BitVec.ofNat 32 nSrcs) (BitVec.ofNat 32 (nb + st)) afterLoop) m := by
  have hmrk0_len : vs.mark.length = h.max_vars.toNat := hx.lens .mark preprocessArrs_has_mark
  have hmrk0_zero : ∀ v < h.cur_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 := fun v hv =>
    hx.inv.marks_clear.1 v (Nat.lt_of_lt_of_le hv hx.bounds.dense.cur_vars_le)
  have hso_le_tq : soOff ≤ tqOff := Nat.le_trans (Nat.le_add_right _ _) hsoTq
  have hro_le_tq : roOff + nb ≤ tqOff :=
    Nat.le_trans (Nat.le_add_right _ st) (Nat.le_trans hroSo hso_le_tq)
  have htq_le_w0 : tqOff ≤ wmem0.length := Nat.le_trans (Nat.le_add_right _ _) htqFit
  have hout_le_w0 : outEnd ≤ wmem0.length :=
    Nat.le_trans houtRo (Nat.le_trans (Nat.le_add_right _ nb) (Nat.le_trans hro_le_tq htq_le_w0))
  have hnSrcs_lt32 : nSrcs < 2 ^ 32 := Nat.lt_trans hnSrcsLt (by decide)
  have hnSrcs_bv : (BitVec.ofNat 32 nSrcs).toNat = nSrcs := bv32_ofNat_toNat_lt hnSrcs_lt32
  have hnb_lt64 : nb < 2 ^ 64 := lt32_lt64 (Nat.lt_of_le_of_lt (Nat.le_add_right nb st) hOutId)
  let Inv : Nat × BitVec 8 × Nat × BitVec 32 × List (BitVec 8) × List UInt8 → Mem 64 → Prop :=
    fun (si, parity8, tcnt, _, mrkCur, wmemCur) m' =>
      si ≤ nSrcs ∧ SrcsInv F_cur hp h ext vs wmem0 wmemInit memBase roOff tqOff tqCap nb R
        parity8 tcnt mrkCur wmemCur m'
  unfold vgDerivSrcsLoopExpr
  refine wp_while_record_mem
    (fun (si, parity8, tcnt, prevSrc, _, _) =>
      (parity8.setWidth 32, BitVec.ofNat 64 tcnt, prevSrc, BitVec.ofNat 32 si, ()))
    (fun (si, _, _, _, _, _) => nSrcs - si) Inv ?_ ?_
  · intro J hJ
    have hvs_eq : vs.set .mark vs.mark = vs := by cases vs; rfl
    exact head_wp_jump rfl rfl (hJ (0, 0#8, 0, 0#32, vs.mark, wmemInit) m
      ⟨Nat.zero_le _, by decide, Nat.zero_le _, hwlen, fun _ _ => rfl, hpres0,
        fun _ hj => absurd hj (Nat.not_lt_zero _), hmrk0_len,
        fun v hv => Or.inl (hmrk0_zero v hv), fun v hv _ => hmrk0_zero v hv,
        fun _ _ _ => rfl, fun α _ => by rw [xorMrkSum_zero α hmrk0_zero]; rfl,
        by rw [hvs_eq]; exact hm⟩)
  · rintro J ⟨si, parity8, tcnt, prevSrc, mrkCur, wmemCur⟩ m' ⟨hsiLe, hSt⟩ ih
    dsimp only
    rcases hSt with ⟨hpar8, htcntLe, hwCurLen, hwPresTq, hwPres0, htqLt, hmrkLen, hmrkDom,
      hmrkZeroOut, hmrkTail, hxorCur, hm'_fold⟩
    have hsi_bv : (BitVec.ofNat 32 si).toNat = si :=
      bv32_ofNat_toNat_lt (Nat.lt_of_le_of_lt hsiLe hnSrcs_lt32)
    have hwCur_lt32 : wmemCur.length < 2 ^ 32 := hwCurLen ▸ hwlt
    have hwCur_lt64 : wmemCur.length < 2 ^ 64 := lt32_lt64 hwCur_lt32
    refine ds_jnz_ult (fun hlt => ?_) (fun hge => ?_)
    · have hsi_lt : si < nSrcs := hsi_bv ▸ hnSrcs_bv ▸ hlt
      let srcBv := rdU32At wmemCur (scOff + 12 + 4 * si); let src := srcBv.toNat
      have htq_w : tqOff + 4 * tcnt ≤ wmemCur.length := hwCurLen.symm ▸
        Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 htcntLe) tqOff) htqFit
      refine ds_add_ofNat <|
        ds_rd32_idx hRd32 hsi_bv
          (hwCurLen.symm ▸ Nat.le_trans (add_mul_step hsi_lt) (Nat.le_trans hscSrcs hout_le_w0))
          hwCur_lt64 hm'_fold <|
        wp_join_group (fun _ m_ => m_ = m')
          (fun _ _ _ hm_ => hm_ ▸ vg_clear_marks_deriv_step hClr hx hwCurLen hwPres0 hwCur_lt32
            htq_w hmrkLen hmrkZeroOut hmrkTail htqLt hm'_fold hFail)
          fun JsFail hJsFail => ds_jnz_uge (fun _ => hJsFail () m' rfl) fun hsrc_lt_bv => ?_
      have hsrc_lt_out : src < nb + st := (bv32_ofNat_toNat_lt hOutId) ▸ hsrc_lt_bv
      refine wp_join_group (fun _ m_ => m_ = m') (fun _ _ m_ hmEq => ?_)
        (fun JsOrd hJsOrd => ds_ord_guard (hJsFail () m' rfl) fun _ => hJsOrd () m' rfl)
      subst m_
      have hro_in : roOff + src + 1 ≤ wmemCur.length := by
        rw [hwCurLen, Nat.add_assoc]
        exact Nat.le_trans (Nat.add_le_add_left hsrc_lt_out roOff)
          (by rw [← Nat.add_assoc]; exact Nat.le_trans hroSo (Nat.le_trans hso_le_tq htq_le_w0))
      refine ds_zext (by decide) <| ds_add_vv <|
        wp_load_wasm_i8 (by rw [BitVec.add_assoc, bv64_zext32_eq, ← BitVec.ofNat_add])
          hro_in (Nat.le_of_lt hwCur_lt64) hm'_fold <|
        ds_chk_u8_eq1 (hJsFail () m' rfl) fun hro8 =>
        wp_join_state
          (fun st : BitVec 8 × Nat × List (BitVec 8) × List UInt8 =>
            (st.1.setWidth 32, BitVec.ofNat 64 st.2.1, ()))
          (fun st mNext => SrcsInv F_cur hp h ext vs wmem0 wmemInit memBase roOff tqOff tqCap nb R
            st.1 st.2.1 st.2.2.1 st.2.2.2 mNext)
          (fun _ st mNext hInvN =>
            ds_add_vi <|
            head_wp_jump rfl (by
              change (st.1.setWidth 32, BitVec.ofNat 64 st.2.1, srcBv, BitVec.ofNat 32 si + 1#32,
                ()) = (st.1.setWidth 32, BitVec.ofNat 64 st.2.1, srcBv, BitVec.ofNat 32 (si + 1),
                ())
              rw [← BitVec.ofNat_add]) <|
            ih (si + 1, st.1, st.2.1, srcBv, st.2.2.1, st.2.2.2) mNext
              (Nat.sub_lt_sub_left hsi_lt (Nat.lt_succ_self si)) ⟨hsi_lt, hInvN⟩)
          fun JsNext hJsNext =>
        ds_zext_jnz_ult hnb_lt64 (fun hsrc_lt_nb => ?_) (fun hnb_le_src => ?_)
      · have hro_eq1_0 : (rdU8 wmem0 (roOff + src)).toNat = 1 := by
          have ht := congrArg BitVec.toNat hro8
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt (rdU8 _ _))] at ht
          rw [← rdU8_congr (hwPres0 (roOff + src) (Nat.add_lt_add_left hsrc_lt_nb roOff))]; exact ht
        rcases hBaseRow src hsrc_lt_nb hro_eq1_0 with ⟨_, hkLe5, hrhsLe, hvsLt, hvsSnd⟩
        let rowOff := baseOff + 32 * src
        have hrow_fit : rowOff + 32 ≤ roOff :=
          Nat.le_trans (add_mul_step hsrc_lt_nb) (Nat.le_trans hBaseOut houtRo)
        have hrow_le_roNb : rowOff + 32 ≤ roOff + nb :=
          Nat.le_trans hrow_fit (Nat.le_add_right roOff nb)
        have hrow_le_tq : rowOff + 32 ≤ tqOff := Nat.le_trans hrow_le_roNb hro_le_tq
        have hrow_le_w0 : rowOff + 32 ≤ wmem0.length := Nat.le_trans hrow_le_tq htq_le_w0
        have hrow_le_w : rowOff + 32 ≤ wmemCur.length := hwCurLen.symm ▸ hrow_le_w0
        have hk_rd_eq : rdU8 wmemCur (rowOff + 1) = rdU8 wmem0 (rowOff + 1) :=
          rdU8_congr (hwPres0 _ (add_lt_of_add_le (by decide : 1 < 32) hrow_le_roNb))
        have hrhs_rd_eq : rdU8 wmemCur (rowOff + 2) = rdU8 wmem0 (rowOff + 2) :=
          rdU8_congr (hwPres0 _ (add_lt_of_add_le (by decide : 2 < 32) hrow_le_roNb))
        have hk_eq : (rdU8 wmemCur (rowOff + 1)).toNat = baseRecK wmem0 baseOff src := by
          dsimp only [baseRecK]; rw [hk_rd_eq]
        have hk_le32 : rowOff + 12 + 4 * baseRecK wmem0 baseOff src ≤ rowOff + 32 := by
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hkLe5) 12) rowOff
        have hvs_rd_eq : ∀ t < baseRecK wmem0 baseOff src,
            rdU32At wmemCur (rowOff + 12 + 4 * t) = rdU32At wmem0 (rowOff + 12 + 4 * t) :=
          fun t ht => rdU32At_congr fun q hq => hwPres0 _ (add_lt_of_add_le hq
            (Nat.le_trans (add_mul_step ht) (Nat.le_trans hk_le32 hrow_le_roNb)))
        have hvs_eq_0 : baseRecVars wmemCur baseOff src = baseRecVars wmem0 baseOff src := by
          dsimp only [baseRecVars, baseRecK]; rw [hk_rd_eq]
          exact List.map_congr_left fun t ht =>
            congrArg BitVec.toNat (hvs_rd_eq t (List.mem_range.mp ht))
        have hk_nat : (BitVec.ofNat 32 (rdU8 wmemCur (rowOff + 1)).toNat).toNat =
            baseRecK wmem0 baseOff src := (bv32_ofNat_u8_toNat _).trans hk_eq
        have htog := xorVarsSound_of_mrkToggle hrhsLe hvsSnd hvsLt mrkCur parity8 hpar8
          (hmrkLen.symm ▸ hx.bounds.dense.cur_vars_le) hmrkDom hxorCur
        refine ds_zext_mul_add <|
          ds_rd8_off hRd8 (add_add_le (by decide : 1 + 1 ≤ 32) hrow_le_w) hwCur_lt64 hm'_fold <|
          ds_rd8_off hRd8 (add_add_le (by decide : 2 + 1 ≤ 32) hrow_le_w) hwCur_lt64 hm'_fold <|
          ds_xor_par (baseRecRhs wmem0 baseOff src) (by
            rw [show baseRecRhs wmem0 baseOff src = baseRecRhs wmemCur baseOff src by
              dsimp only [baseRecRhs]; rw [hrhs_rd_eq]]
            exact bv32_ofNat_u8 _ (UInt8.toNat_lt _)) <|
          vg_deriv_base_toggle_loop_wp hRd32 hClr hx hwCurLen hwlt hwPres0 hro_le_tq htqFit htcntLe
            (by rw [hk_nat]; exact Nat.le_trans hk_le32 hrow_le_w0)
            (by rw [hk_nat]; exact Nat.le_trans hk_le32 hrow_le_tq)
            (fun t ht => by
              rw [hk_nat] at ht; rw [hvs_rd_eq t ht]
              exact hvsLt _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))
            hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt hm'_fold hFail ?_
        intro wmemEnd mEnd; dsimp only
        intro hwEndLen htcntEndLe hwPresInit hwPres0' htqLtEnd hmrkEndLen hmrkEndZero
          hmrkEndTail hmEnd
        have hsrcVars_eq : List.map (fun t => (rdU32At wmemCur (rowOff + 12 + 4 * t)).toNat)
            (List.range (BitVec.ofNat 32 (rdU8 wmemCur (rowOff + 1)).toNat).toNat) =
            baseRecVars wmem0 baseOff src := by
          rw [hk_nat, ← hvs_eq_0]; dsimp only [baseRecVars]; rw [← hk_eq]
        rw [hsrcVars_eq] at hmEnd hmrkEndLen hmrkEndZero hmrkEndTail
        exact hJsNext (parity8 ^^^ baseRecRhs wmem0 baseOff src,
          tcnt + (BitVec.ofNat 32 (rdU8 wmemCur (rowOff + 1)).toNat).toNat, _, wmemEnd) mEnd
          ⟨htog.2.1, htcntEndLe, hwEndLen,
            fun i hi => (hwPresInit i (Nat.lt_of_lt_of_le hi (Nat.le_add_right tqOff _))).trans
              (hwPresTq i hi),
            hwPres0', htqLtEnd, hmrkEndLen, htog.2.2.1, hmrkEndZero, hmrkEndTail, htog.2.2.2, hmEnd⟩
      · have hPoolCur : XorRowPoolInv wmemCur baseOff roOff soOff outEnd
            h.cur_vars.toNat nb st F_cur :=
          xorRowPoolInv_congr hPool hBaseOut houtRo
            (fun i hi => hwPresTq i (Nat.lt_of_lt_of_le hi (Nat.le_trans hroSo hso_le_tq)))
            (fun s' hs' k hk => hwPresTq _ (add_lt_of_add_le hk
              (Nat.le_trans (add_mul_step hs') hsoTq)))
        have hDeriv := (hPoolCur.2 (src - nb) (Nat.sub_lt_left_of_lt_add hnb_le_src hsrc_lt_out)).2
        dsimp only [DerivStepSound] at hDeriv
        rcases hDeriv with ⟨_, _, _, hrhsLe, hscEnd, _, hovsLt, hovsSnd⟩
        let sIdx := src - nb; let sc := (rdU32At wmemCur (soOff + 4 * sIdx)).toNat
        let nSrcs_s := (rdU16At wmemCur (sc + 4)).toNat
        let outK_s := derivStepOutK wmemCur sc; let rhs_s := derivStepRhs wmemCur sc
        have hso_fit : soOff + 4 * sIdx + 4 ≤ wmemCur.length := hwCurLen.symm ▸
          Nat.le_trans (add_mul_step (Nat.sub_lt_left_of_lt_add hnb_le_src hsrc_lt_out))
            (Nat.le_trans hsoTq htq_le_w0)
        have hsc_le_tq : sc + 12 + 4 * (nSrcs_s + outK_s) ≤ tqOff :=
          Nat.le_trans hscEnd (Nat.le_trans houtRo (Nat.le_trans (Nat.le_add_right roOff nb)
            hro_le_tq))
        have hsc_le_w0 : sc + 12 + 4 * (nSrcs_s + outK_s) ≤ wmem0.length :=
          Nat.le_trans hsc_le_tq htq_le_w0
        have hsc_12 : sc + 12 ≤ wmemCur.length :=
          Nat.le_trans (Nat.le_add_right (sc + 12) _) (hwCurLen.symm ▸ hsc_le_w0)
        have hso_addr_eq : (memBase + BitVec.ofNat 64 soOff) +
            (srcBv.setWidth 64 - BitVec.ofNat 64 nb) * 4#64 =
            memBase + BitVec.ofNat 64 (soOff + 4 * sIdx) := by
          rw [BitVec.add_assoc, bv64_zext32_eq, bv64_sub_ofNat hnb_le_src (lt32_lt64 srcBv.isLt),
            ← BitVec.ofNat_mul, Nat.mul_comm sIdx 4, ← BitVec.ofNat_add]
        have hsc_bv64 : (rdU32At wmemCur (soOff + 4 * sIdx)).setWidth 64 = BitVec.ofNat 64 sc :=
          bv64_zext32_eq _
        have houtK_nat : (BitVec.ofNat 32 (rdU8 wmemCur (sc + 6)).toNat).toNat = outK_s :=
          bv32_ofNat_u8_toNat _
        have hdist : sc + 12 + 4 * nSrcs_s + 4 * outK_s = sc + 12 + 4 * (nSrcs_s + outK_s) := by
          rw [Nat.add_assoc, ← Nat.mul_add]
        have htog := xorVarsSound_of_mrkToggle hrhsLe hovsSnd hovsLt mrkCur parity8 hpar8
          (hmrkLen.symm ▸ hx.bounds.dense.cur_vars_le) hmrkDom hxorCur
        refine ds_zext (by decide) <|
          head_wp_sub (va := srcBv.setWidth 64) (vb := BitVec.ofNat 64 nb) rfl rfl <|
          head_wp_mul (va := srcBv.setWidth 64 - BitVec.ofNat 64 nb) (vb := 4#64) rfl rfl <|
          ds_add_vv <|
          wp_load_wasm_i32 hso_addr_eq hso_fit (Nat.le_of_lt hwCur_lt64) hm'_fold <|
          ds_zext (by decide) <| ds_add_vv <| ds_add_vi <|
          wp_load_wasm_i16 (by rw [hsc_bv64, BitVec.add_assoc, ← BitVec.ofNat_add])
            (add_add_le (by decide : 4 + 2 ≤ 12) hsc_12) (Nat.le_of_lt hwCur_lt64) hm'_fold <|
          ds_zext (by decide) <| ?_
        rw [rdU16At_ofNat16_setWidth, hsc_bv64]
        refine ds_rd8_off hRd8 (add_add_le (by decide : 6 + 1 ≤ 12) hsc_12) hwCur_lt64 hm'_fold <|
          ds_rd8_off hRd8 (add_add_le (by decide : 7 + 1 ≤ 12) hsc_12) hwCur_lt64 hm'_fold <|
          ds_xor_par rhs_s (bv32_ofNat_u8 _ (UInt8.toNat_lt _)) <|
          ds_add_ofNat <| ds_zext_mul_add <|
          vg_deriv_toggle_loop_wp hRd32 hClr false (srcVarsOff := sc + 12 + 4 * nSrcs_s)
            hx hwCurLen hwlt hwPres0 hro_le_tq htqFit htcntLe
            (by rw [houtK_nat, hdist]; exact hsc_le_w0) (by rw [houtK_nat, hdist]; exact hsc_le_tq)
            (fun t ht => by
              rw [houtK_nat] at ht
              exact hovsLt _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))
            hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt hm'_fold hFail ?_
        intro wmemEnd mEnd; dsimp only
        intro hwEndLen htcntEndLe hwPresInit hwPres0' htqLtEnd hmrkEndLen hmrkEndZero
          hmrkEndTail hmEnd
        have hovs_eq : List.map (fun t => (rdU32At wmemCur (sc + 12 + 4 * nSrcs_s + 4 * t)).toNat)
            (List.range (BitVec.ofNat 32 (rdU8 wmemCur (sc + 6)).toNat).toNat) =
            derivStepOutVars wmemCur sc := by rw [houtK_nat]; rfl
        rw [hovs_eq] at hmEnd hmrkEndLen hmrkEndZero hmrkEndTail
        exact hJsNext (parity8 ^^^ rhs_s,
          tcnt + (BitVec.ofNat 32 (rdU8 wmemCur (sc + 6)).toNat).toNat, _, wmemEnd) mEnd
          ⟨htog.2.1, htcntEndLe, hwEndLen,
            fun i hi => (hwPresInit i (Nat.lt_of_lt_of_le hi (Nat.le_add_right tqOff _))).trans
              (hwPresTq i hi),
            hwPres0', htqLtEnd, hmrkEndLen, htog.2.2.1, hmrkEndZero, hmrkEndTail, htog.2.2.2, hmEnd⟩
    · have hsi_eq : si = nSrcs := Nat.le_antisymm hsiLe (hsi_bv ▸ hnSrcs_bv ▸ hge)
      subst hsi_eq
      exact hAfter parity8 tcnt mrkCur wmemCur m' hpar8 hxorCur hwCurLen htcntLe hwPresTq
        hwPres0 htqLt hmrkLen hmrkZeroOut hmrkTail hm'_fold

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
