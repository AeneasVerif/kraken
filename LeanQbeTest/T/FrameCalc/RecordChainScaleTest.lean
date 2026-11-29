module

import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget

/-!
# Large-Record Store-Chain & Projection-Reduction Regression Tests

Covers the three FrameCalc large-record fixes under `set_option framecalc.check true`:
1. Proof-producing depth-1 `FC.reduceRecordProjChainProof?` + `flattenSetterChainProof?` + zero
   wasted projection reduction on stores (no `Nat.ble` `maxRecDepth` crash on `h + 768#64` or
   `1#64 <<< 28#64`, and O(N) store/struct-equality scaling).
2. `Int.toBytes k z` → `Int.toBytes k (BitVec.toInt v)` normalization for concrete `Int` literals
   (`0#64`, `1#64`, `-1#64`, `1024#64`) in `storeHeap` repack (eliminating `2^N` AST blowup).
3. O(1) `CheckedLCtx` caching in `FC.checkPf` so `framecalc.check true` scales linearly on deep
   `storeHeap` / `fsteps_nogrp` store chains (`PlainHdr`, 93 slots, `N = 64`).
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

namespace FCRecordChainScaleTest

/-! ## 0. Records: `Big10` (10 slots, 80B) and `PlainHdr` (93 slots, 768B) -/

c0_decl_and_record_bytes! big10_chain_mod "
typedef struct {
  u64 x0; u64 x1; u64 x2; u64 x3; u64 x4;
  u64 x5; u64 x6; u64 x7; u64 x8; u64 x9;
} Big10;

u64 big10_two_stores_add768(u64 h_addr) {
  Big10 *h = (Big10 *)h_addr;
  h->x0 = h_addr + 768ULL;
  h->x1 = 1ULL;
  return h->x0 + h->x1 + h->x2;
}

u64 big10_load_after_add768_shl28(u64 h_addr) {
  Big10 *h = (Big10 *)h_addr;
  h->x0 = h_addr + 768ULL;
  h->x3 = 1ULL << 28;
  return h->x0 + h->x1 + h->x3 + h->x9;
}
"

fc_budget 25000 in
c0_decl_and_record_bytes! plainhdr_chain_mod "
typedef struct {
  u64 mv; u64 nc; u64 cur; u64 val;
} KissatDimacs;

typedef struct {
  KissatDimacs d;
  u64 x01; u64 x02; u64 x03; u64 x04; u64 x05; u64 x06; u64 x07; u64 x08;
  u64 x09; u64 x10; u64 x11; u64 x12; u64 x13; u64 x14; u64 x15; u64 x16;
  u64 x17; u64 x18; u64 x19; u64 x20; u64 x21; u64 x22; u64 x23; u64 x24;
  u64 x25; u64 x26; u64 x27; u64 x28; u64 x29; u64 x30; u64 x31; u64 x32;
  u64 x33; u64 x34; u64 x35; u64 x36; u64 x37; u64 x38; u64 x39; u64 x40;
  u64 x41; u64 x42; u64 x43; u64 x44; u64 x45; u64 x46; u64 x47; u64 x48;
  u64 x49; u64 x50; u64 x51; u64 x52; u64 x53; u64 x54; u64 x55; u64 x56;
  u64 x57; u64 x58; u64 x59; u64 x60; u64 x61; u64 x62; u64 x63; u64 x64;
  u64 x65; u64 x66; u64 x67; u64 x68; u64 x69; u64 x70; u64 x71; u64 x72;
  u64 x73; u64 x74; u64 x75; u64 x76; u64 x77; u64 x78; u64 x79; u64 x80;
  u64 x81; u64 x82; u64 x83; u64 x84; u64 x85; u64 x86; u64 x87; u64 x88;
  u64 x89; u64 x90; u64 x91; u64 x92;
} PlainHdr;

u64 plainhdr_load_after_add768_shl28(u64 h_addr) {
  PlainHdr *h = (PlainHdr *)h_addr;
  h->x01 = h_addr + 768ULL;
  h->x02 = 1ULL << 28;
  h->x50 = h_addr + 1024ULL;
  return h->x01 + h->x02 + h->x03 + h->x50 + h->x92 + h->d.mv;
}

u64 plainhdr_nested_d_add768(u64 h_addr) {
  PlainHdr *h = (PlainHdr *)h_addr;
  h->d.mv = h_addr + 768ULL;
  h->x01 = 1ULL << 28;
  h->d.val = 99ULL;
  return h->d.mv + h->d.nc + h->d.val + h->x02;
}
"

example : Big10.sizeof = 80 := rfl
example : KissatDimacs.sizeof = 32 := rfl
example : PlainHdr.sizeof = 768 := rfl

/-! ## 1. 2-store `Big10` with `h + 768#64` and `1#64` (`storeHeap` & `fsteps`) -/

fc_budget 800 in
theorem big10_2_stores_add768_storeHeap (h : BitVec 64) (s : Big10)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At h) ⋆ R) m) :
    ∃ s' : Big10,
      (Eq (s'.At h) ⋆ R)
        (Mem.storeInt (Mem.storeInt m (h + 0#64) 8 (h + 768#64).toInt)
          (h + 8#64) 8 (1#64).toInt) := by
  framecalc

fc_budget 1200 in
theorem big10_2_stores_add768_exact_storeHeap (h : BitVec 64) (s : Big10)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At h) ⋆ R) m) :
    (Eq ({ s with x0 := h + 768#64, x1 := 1#64 }.At h) ⋆ R)
      (Mem.storeInt (Mem.storeInt m (h + 0#64) 8 (h + 768#64).toInt)
        (h + 8#64) 8 (1#64).toInt) := by
  framecalc

fc_budget 1500 in
theorem big10_2_stores_add768_fsteps (Γ : Env) (X : XPost) (h : BitVec 64) (s : Big10)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At h) ⋆ R) m) :
    Func.wp Γ big10_two_stores_add768_body (h, ()) m
      (fun res m' =>
        res.1 = (h + 768#64) + 1#64 + s.x2 ∧
        (Eq ({ s with x0 := h + 768#64, x1 := 1#64 }.At h) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 2. Load-after-store projection reduction on `Big10` and `PlainHdr` -/

fc_budget 2000 in
theorem big10_load_after_add768_store (Γ : Env) (X : XPost) (h : BitVec 64) (s : Big10)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At h) ⋆ R) m) :
    Func.wp Γ big10_load_after_add768_shl28_body (h, ()) m
      (fun res m' =>
        res.1 = (h + 768#64) + s.x1 + (1#64 <<< 28#64) + s.x9 ∧
        (Eq ({ s with x0 := h + 768#64, x3 := 1#64 <<< 28#64 }.At h) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 4500 in
theorem plainhdr_load_after_add768_and_shl28 (Γ : Env) (X : XPost) (h : BitVec 64)
    (s : PlainHdr) (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At h) ⋆ R) m) :
    Func.wp Γ plainhdr_load_after_add768_shl28_body (h, ()) m
      (fun res m' =>
        res.1 = (h + 768#64) + (1#64 <<< 28#64) + s.x03 + (h + 1024#64) + s.x92 + s.d.mv ∧
        (Eq ({ s with
          x01 := h + 768#64, x02 := 1#64 <<< 28#64, x50 := h + 1024#64 }.At h) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 3. Concrete field target `framecalc` (`solverProve?` & `proveArgEq?`) -/

fc_budget 600 in
theorem big10_solver_proj_unmodified_add768 (a h : BitVec 64) (s : Big10)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 a (Big10.set_x0 s (h + 768#64)).x1 ⋆ R) m) :
    (cell64 a s.x1 ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem big10_solver_proj_updated_add768 (a h : BitVec 64) (s : Big10)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 a (Big10.set_x1 (Big10.set_x0 s (h + 768#64)) 1#64).x0 ⋆ R) m) :
    (cell64 a (768#64 + h) ⋆ R) m := by
  framecalc

fc_budget 600 in
theorem big10_ctor_proj_add768 (a h : BitVec 64) (s : Big10)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 a ({ s with x0 := h + 768#64 } : Big10).x1 ⋆ R) m) :
    (cell64 a s.x1 ⋆ R) m := by
  framecalc

fc_budget 1200 in
theorem big10_slice_field_target_after_add768 (h : BitVec 64) (s : Big10)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq ((Big10.set_x0 s (h + 768#64)).At h) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (cell64 (h + 8#64) s.x1 ⋆ F) m := by
  framecalc

/-! ## 4. Nested struct (`KissatDimacs` inside `PlainHdr`) with `h + 768#64` -/

fc_budget 800 in
theorem plainhdr_nested_set_d_mv_add768_proj (a h : BitVec 64) (s : PlainHdr)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 a
      (PlainHdr.set_x01 (PlainHdr.set_d_mv s (h + 768#64)) (1#64 <<< 28#64)).d.val ⋆ R) m) :
    (cell64 a s.d.val ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem plainhdr_nested_set_d_mv_add768_read_mv (a h : BitVec 64) (s : PlainHdr)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 a
      (PlainHdr.set_d_val (PlainHdr.set_d_mv s (h + 768#64)) 42#64).d.mv ⋆ R) m) :
    (cell64 a (h + 768#64) ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem plainhdr_nested_set_d_whole_add768 (a h : BitVec 64) (s : PlainHdr)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 a
      (PlainHdr.set_x01 (PlainHdr.set_d s { s.d with mv := h + 768#64 }) 1#64).d.nc ⋆ R) m) :
    (cell64 a s.d.nc ⋆ R) m := by
  framecalc

fc_budget 4000 in
theorem plainhdr_nested_d_add768_c0 (Γ : Env) (X : XPost) (h : BitVec 64) (s : PlainHdr)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At h) ⋆ R) m) :
    Func.wp Γ plainhdr_nested_d_add768_body (h, ()) m
      (fun res m' =>
        res.1 = (h + 768#64) + s.d.nc + 99#64 + s.x02 ∧
        (Eq ({ s with
          d := { s.d with mv := h + 768#64, val := 99#64 },
          x01 := 1#64 <<< 28#64 }.At h) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 5. `storeHeap` concrete literal stores (`0#64`, `1#64`, `-1#64`, `1024#64`) -/

local syntax "store_lit_chain(" term ", " term ", " num ")" : term
macro_rules
  | `(store_lit_chain($h, $m, $n)) => do
    let k := n.getNat
    let mut acc := m
    for i in [:k] do
      let off := Lean.Syntax.mkNumLit (toString (32 + 8 * i))
      match i % 4 with
      | 0 => acc ← `(Mem.storeInt $acc ($h + BitVec.ofNat 64 $off) 8 (0#64).toInt)
      | 1 => acc ← `(Mem.storeInt $acc ($h + BitVec.ofNat 64 $off) 8 (1#64).toInt)
      | 2 => acc ← `(Mem.storeInt $acc ($h + BitVec.ofNat 64 $off) 8 (-1#64).toInt)
      | _ => acc ← `(Mem.storeInt $acc ($h + BitVec.ofNat 64 $off) 8 (1024#64).toInt)
    return acc

fc_budget 2500 in
theorem plainhdr_storeHeap_lit_exact_4 (h : BitVec 64) (s : PlainHdr)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At h) ⋆ R) m) :
    (Eq ({ s with x01 := 0#64, x02 := 1#64, x03 := -1#64, x04 := 1024#64 }.At h) ⋆ R)
      (store_lit_chain(h, m, 4)) := by
  framecalc

fc_budget 4500 in
theorem plainhdr_storeHeap_lit_16 (h : BitVec 64) (s : PlainHdr)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At h) ⋆ R) m) :
    ∃ s' : PlainHdr, (Eq (s'.At h) ⋆ R) (store_lit_chain(h, m, 16)) := by
  framecalc

fc_budget 8500 in
theorem plainhdr_storeHeap_lit_32 (h : BitVec 64) (s : PlainHdr)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At h) ⋆ R) m) :
    ∃ s' : PlainHdr, (Eq (s'.At h) ⋆ R) (store_lit_chain(h, m, 32)) := by
  framecalc

/-! ## 6. `PlainHdr` (93 slots) `N = 64` sequential `fsteps_nogrp` stores + loads -/

local syntax "c0_plainhdr_stores_64_and_loads(" term ")" : term
macro_rules
  | `(c0_plainhdr_stores_64_and_loads($h)) => do
    let mut acc ← `(
      Expr.let_ (op2 (.add i64) (Arg.var $h) (Arg.imm (t := i64) 32#64)) fun (p0, ()) =>
      Expr.load i64 (Arg.var p0) fun r0 =>
      Expr.let_ (op2 (.add i64) (Arg.var $h) (Arg.imm (t := i64) 40#64)) fun (p1, ()) =>
      Expr.load i64 (Arg.var p1) fun r1 =>
      Expr.let_ (op2 (.add i64) (Arg.var $h) (Arg.imm (t := i64) 760#64)) fun (p2, ()) =>
      Expr.load i64 (Arg.var p2) fun r2 =>
      Expr.let_ (op2 (.add i64) (Arg.var r0) (Arg.var r1)) fun (s01, ()) =>
      Expr.let_ (op2 (.add i64) (Arg.var s01) (Arg.var r2)) fun (s012, ()) =>
      Expr.ret (Arg.var s012, ()))
    for idx in [:64] do
      let i := 63 - idx
      let off := Lean.Syntax.mkNumLit (toString (32 + 8 * i))
      if i == 0 then
        acc ← `(Expr.let_ (op2 (.add i64) (Arg.var $h) (Arg.imm (t := i64) (BitVec.ofNat 64 $off)))
          fun (p, ()) => Expr.store (Arg.var (t := i64) ($h + 768#64)) (Arg.var p) $acc)
      else if i == 1 then
        acc ← `(Expr.let_ (op2 (.add i64) (Arg.var $h) (Arg.imm (t := i64) (BitVec.ofNat 64 $off)))
          fun (p, ()) => Expr.store (Arg.var (t := i64) (1#64 <<< 28#64)) (Arg.var p) $acc)
      else if i % 8 == 0 then
        let delta := Lean.Syntax.mkNumLit (toString (768 + 8 * i))
        acc ← `(Expr.let_ (op2 (.add i64) (Arg.var $h) (Arg.imm (t := i64) (BitVec.ofNat 64 $off)))
          fun (p, ()) => Expr.store (Arg.var (t := i64) ($h + BitVec.ofNat 64 $delta))
            (Arg.var p) $acc)
      else
        let v := Lean.Syntax.mkNumLit (toString (i + 1))
        acc ← `(Expr.let_ (op2 (.add i64) (Arg.var $h) (Arg.imm (t := i64) (BitVec.ofNat 64 $off)))
          fun (p, ()) => Expr.store (Arg.imm (t := i64) (BitVec.ofNat 64 $v)) (Arg.var p) $acc)
    return acc

set_option maxRecDepth 2000 in
abbrev plainhdrStores64Prog (h : Val i64) : Expr Val Cont [i64] :=
  c0_plainhdr_stores_64_and_loads(h)

fc_budget 15000 in
theorem plainhdr_64_fsteps_nogrp_check_true (Γ : Env) (X : XPost) (h : BitVec 64)
    (s : PlainHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (s.At h) ⋆ R) m) :
    wp (rs := [i64]) Γ (fun res m' =>
        res.1 = (h + 768#64) + (1#64 <<< 28#64) + s.x92 ∧
        ∃ s' : PlainHdr, (Eq (s'.At h) ⋆ R) m')
      X (plainhdrStores64Prog h) m := by
  sym =>
  fsteps_nogrp
  framecalc

/-! ## 7. Axiom audit (`<= std3`, silent unless violated) -/

run_meta do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let thms : Array Lean.Name := #[
    ``LeanQbe.T.FC.int_toBytes_eq_bv_toInt,
    ``LeanQbe.T.FC.int_toBytes_1_eq_bv_toInt,
    ``LeanQbe.T.FC.int_toBytes_2_eq_bv_toInt,
    ``LeanQbe.T.FC.int_toBytes_4_eq_bv_toInt,
    ``LeanQbe.T.FC.int_toBytes_8_eq_bv_toInt,
    ``LeanQbe.T.FC.int_toBytes_1_ofNat_eq,
    ``LeanQbe.T.FC.int_toBytes_2_ofNat_eq,
    ``LeanQbe.T.FC.int_toBytes_4_ofNat_eq,
    ``LeanQbe.T.FC.int_toBytes_8_ofNat_eq,
    ``LeanQbe.T.FC.int_toBytes_1_intOfNat_eq,
    ``LeanQbe.T.FC.int_toBytes_2_intOfNat_eq,
    ``LeanQbe.T.FC.int_toBytes_4_intOfNat_eq,
    ``LeanQbe.T.FC.int_toBytes_8_intOfNat_eq,
    ``big10_2_stores_add768_storeHeap,
    ``big10_2_stores_add768_exact_storeHeap,
    ``big10_2_stores_add768_fsteps,
    ``big10_load_after_add768_store,
    ``plainhdr_load_after_add768_and_shl28,
    ``big10_solver_proj_unmodified_add768,
    ``big10_solver_proj_updated_add768,
    ``big10_ctor_proj_add768,
    ``big10_slice_field_target_after_add768,
    ``plainhdr_nested_set_d_mv_add768_proj,
    ``plainhdr_nested_set_d_mv_add768_read_mv,
    ``plainhdr_nested_set_d_whole_add768,
    ``plainhdr_nested_d_add768_c0,
    ``plainhdr_storeHeap_lit_exact_4,
    ``plainhdr_storeHeap_lit_16,
    ``plainhdr_storeHeap_lit_32,
    ``plainhdr_64_fsteps_nogrp_check_true
  ]
  for n in thms do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "unexpected axiom {ax} in {n}"

end FCRecordChainScaleTest
