module

import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbeTest.T.FrameCalc.Budget

/-!
# Ergonomics Tests: Scaled `BitVec 32 → 64` Indexing & `fcall` Callee Auto-Framing

Covers:
1. Goal-level & C0 `fsteps` scaled `BitVec 32 → 64` array indexing (`* 4`, `* 8`, `<<< 2`, `<<< 3`,
   commuted `4 * idx`, `zeroExtend 64`, nested `off + j`, E-graph pointer aliasing, and
   `(p + setWidth 64 idx * s - q).toNat / s = idx.toNat`).
2. `fcall` inside `sym =>` and standalone `by`: `Γ.Has` auto-resolution, explicit `fcall h`,
   `fcall using hm`, `vals (Arg.var ...)` / `Arg.imm` normalization, tail calls, read-only specs,
   branching (`ite`) specs, pure preconditions, and whole-substruct `&h->d` auto-repack.
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

namespace FCErgoScaleFcallTest

/-! ## 1. Goal-level scaled `BitVec 32 → 64` indexing & E-graph pointer aliasing -/

theorem pure_sub_div4_mul (p q : BitVec 64) (idx : BitVec 32)
    (hpq : p = q) (_hwrap : p.toNat + 4 * idx.toNat < 2 ^ 64) :
    (p + BitVec.setWidth 64 idx * 4#64 - q).toNat / 4 = idx.toNat := by
  framecalc

theorem pure_sub_div4_shl (p q : BitVec 64) (idx : BitVec 32)
    (hpq : p = q) (_hwrap : p.toNat + 4 * idx.toNat < 2 ^ 64) :
    (p + (BitVec.setWidth 64 idx <<< 2#64) - q).toNat / 4 = idx.toNat := by
  framecalc

theorem pure_sub_div8_mul (p q : BitVec 64) (idx : BitVec 32)
    (hpq : p = q) (_hwrap : p.toNat + 8 * idx.toNat < 2 ^ 64) :
    (p + BitVec.setWidth 64 idx * 8#64 - q).toNat / 8 = idx.toNat := by
  framecalc

theorem pure_sub_div8_shl (p q : BitVec 64) (idx : BitVec 32)
    (hpq : p = q) (_hwrap : p.toNat + 8 * idx.toNat < 2 ^ 64) :
    (p + (BitVec.setWidth 64 idx <<< 3#64) - q).toNat / 8 = idx.toNat := by
  framecalc

theorem pure_sub_div4_add (p q : BitVec 64) (off j : BitVec 32)
    (hpq : p = q) (hno : off.toNat + j.toNat < 2 ^ 32)
    (_hwrap : p.toNat + 4 * (off.toNat + j.toNat) < 2 ^ 64) :
    (p + BitVec.setWidth 64 (off + j) * 4#64 - q).toNat / 4 = off.toNat + j.toNat := by
  framecalc

theorem arr32_focus_mul4_alias (m : Mem 64) (p q : BitVec 64) (i : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop)
    (hpq : p = q) (hi : i.toNat < xs.length) (_hfit : 4 * xs.length < 2 ^ 64)
    (_hwrap : q.toNat + 4 * xs.length ≤ 2 ^ 64)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    ∃ F, (cell (t := i32) (p + BitVec.setWidth 64 i * 4#64) xs[i.toNat] ⋆ F) m := by
  framecalc

theorem arr32_focus_comm_mul4 (m : Mem 64) (p q : BitVec 64) (i : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop)
    (hpq : p = q) (hi : i.toNat < xs.length) (_hfit : 4 * xs.length < 2 ^ 64)
    (_hwrap : q.toNat + 4 * xs.length ≤ 2 ^ 64)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    ∃ F, (cell (t := i32) (p + 4#64 * BitVec.zeroExtend 64 i) xs[i.toNat] ⋆ F) m := by
  framecalc

theorem arr32_focus_shl2_alias (m : Mem 64) (p q : BitVec 64) (i : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop)
    (hpq : p = q) (hi : i.toNat < xs.length) (_hfit : 4 * xs.length < 2 ^ 64)
    (_hwrap : q.toNat + 4 * xs.length ≤ 2 ^ 64)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    ∃ F, (cell (t := i32) (p + (BitVec.setWidth 64 i <<< 2#64)) xs[i.toNat] ⋆ F) m := by
  framecalc

theorem arr32_focus_add_shl2 (m : Mem 64) (p q : BitVec 64) (off j : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop)
    (hpq : p = q) (hno : off.toNat + j.toNat < 2 ^ 32)
    (hi : off.toNat + j.toNat < xs.length) (_hfit : 4 * xs.length < 2 ^ 64)
    (_hwrap : q.toNat + 4 * xs.length ≤ 2 ^ 64)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    ∃ F, (cell (t := i32) (p + (BitVec.setWidth 64 (off + j) <<< 2))
      xs[off.toNat + j.toNat] ⋆ F) m := by
  framecalc

theorem arr32_focus_shifted_alias (m : Mem 64) (p q : BitVec 64) (i : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop)
    (hpq : p = q + 16#64) (hi : 4 + i.toNat < xs.length) (_hfit : 4 * xs.length < 2 ^ 64)
    (_hwrap : q.toNat + 4 * xs.length ≤ 2 ^ 64)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    ∃ F, (cell (t := i32) (p + BitVec.setWidth 64 i * 4#64) xs[4 + i.toNat] ⋆ F) m := by
  framecalc

theorem arr64_focus_mul8_shl3 (m : Mem 64) (p q : BitVec 64) (i j : BitVec 32)
    (ys : List (BitVec 64)) (R : Mem 64 → Prop)
    (hpq : p = q) (hi : i.toNat < ys.length) (hj : j.toNat < ys.length)
    (_hfit : 8 * ys.length < 2 ^ 64) (_hwrap : q.toNat + 8 * ys.length ≤ 2 ^ 64)
    (hm : (array64 q ys ⋆ R) m) :
    (∃ F, (cell64 (p + (BitVec.setWidth 64 i <<< 3#64)) ys[i.toNat] ⋆ F) m) ∧
      (∃ F, (cell64 (p + BitVec.setWidth 64 j * 8#64) ys[j.toNat] ⋆ F) m) := by
  constructor <;> framecalc

/-! ## 2. C0 programs with scaled `u32 → u64` indexing -/

c0_decl! scaled_arr_mod "
u32 c0_u32_scale_rw(u64 p_addr, u32 off, u32 j, u32 i, u32 v) {
  u32 *a = (u32 *)p_addr;
  u32 cur = a[off + j];
  u32 nv = cur + v;
  a[i] = nv;
  return nv;
}

u32 c0_u32_shl2_rw(u64 p_addr, u32 off, u32 j, u32 i) {
  u32 *pa = (u32 *)(p_addr + ((u64)i << 2));
  u32 cur = *pa;
  u32 nv = cur + 1u;
  u32 *pb = (u32 *)(p_addr + ((u64)(off + j) << 2));
  *pb = nv;
  return nv;
}

u64 c0_u64_scale_rw(u64 p_addr, u32 off, u32 j, u32 i, u64 v) {
  u64 *a = (u64 *)p_addr;
  u64 cur = a[off + j];
  u64 nv = cur + v;
  a[i] = nv;
  return nv;
}

u64 c0_u64_shl3_rw(u64 p_addr, u32 i, u64 v) {
  u64 *pa = (u64 *)(p_addr + ((u64)i << 3));
  u64 cur = *pa;
  u64 nv = cur + v;
  *pa = nv;
  return nv;
}
"

fc_budget 3500 in
theorem c0_u32_scale_rw_safe (Γ : Env) (X : XPost) (p q : BitVec 64)
    (off j i v : BitVec 32) (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hno : off.toNat + j.toNat < 2 ^ 32)
    (hoj : off.toNat + j.toNat < xs.length) (hi : i.toNat < xs.length)
    (_hfit : 4 * xs.length < 2 ^ 64) (_hwrap : q.toNat + 4 * xs.length ≤ 2 ^ 64)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    Func.wp Γ c0_u32_scale_rw_body (p, off, j, i, v, ()) m
      (fun res m' =>
        let val := xs[off.toNat + j.toNat] + v
        res.1 = val ∧ (array (t := i32) q (xs.set i.toNat val) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 3500 in
theorem c0_u32_shl2_rw_safe (Γ : Env) (X : XPost) (p q : BitVec 64)
    (off j i : BitVec 32) (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hno : off.toNat + j.toNat < 2 ^ 32)
    (hoj : off.toNat + j.toNat < xs.length) (hi : i.toNat < xs.length)
    (_hfit : 4 * xs.length < 2 ^ 64) (_hwrap : q.toNat + 4 * xs.length ≤ 2 ^ 64)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    Func.wp Γ c0_u32_shl2_rw_body (p, off, j, i, ()) m
      (fun res m' =>
        let val := xs[i.toNat] + 1#32
        res.1 = val ∧
          (array (t := i32) q (xs.set (off.toNat + j.toNat) val) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 3500 in
theorem c0_u64_scale_rw_safe (Γ : Env) (X : XPost) (p q : BitVec 64)
    (off j i : BitVec 32) (v : BitVec 64) (ys : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hno : off.toNat + j.toNat < 2 ^ 32)
    (hoj : off.toNat + j.toNat < ys.length) (hi : i.toNat < ys.length)
    (_hfit : 8 * ys.length < 2 ^ 64) (_hwrap : q.toNat + 8 * ys.length ≤ 2 ^ 64)
    (hm : (array64 q ys ⋆ R) m) :
    Func.wp Γ c0_u64_scale_rw_body (p, off, j, i, v, ()) m
      (fun res m' =>
        let val := ys[off.toNat + j.toNat] + v
        res.1 = val ∧ (array64 q (ys.set i.toNat val) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 2000 in
theorem c0_u64_shl3_rw_safe (Γ : Env) (X : XPost) (p q : BitVec 64)
    (i : BitVec 32) (v : BitVec 64) (ys : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hi : i.toNat < ys.length)
    (_hfit : 8 * ys.length < 2 ^ 64) (_hwrap : q.toNat + 8 * ys.length ≤ 2 ^ 64)
    (hm : (array64 q ys ⋆ R) m) :
    Func.wp Γ c0_u64_shl3_rw_body (p, i, v, ()) m
      (fun res m' =>
        let val := ys[i.toNat] + v
        res.1 = val ∧ (array64 q (ys.set i.toNat val) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 3. `fcall` ergonomic callee auto-framing tests -/

fc_budget 48000 in
c0_header_record_bytes! [FullHdr] "kissat_internal.h"

c0_decl! fcall_test_mod "
#include \"kissat_internal.h\"

void swap_cells(u64 *a, u64 *b) {
  u64 t = *b;
  *b = *a;
  *a = t;
}

void swap_twice(u64 *a, u64 *b) {
  swap_cells(a, b);
  swap_cells(a, b);
}

u32 check_idx(u32 idx, u32 cap) {
  return idx < cap ? 1u : 0u;
}

u32 read_checked(u64 p_addr, u32 idx, u32 cap) {
  u32 ok = check_idx(idx, cap);
  if (ok == 0u) return 0u;
  u32 *a = (u32 *)p_addr;
  return a[idx];
}

void dimacs_bump(u64 d_addr, u64 dv) {
  KissatDimacs *d = (KissatDimacs *)d_addr;
  d->mv = d->mv + dv;
  d->val = d->val + 1ULL;
}

u64 kissat_call_dimacs_bump_5(u64 h_addr) {
  FullHdr *h = (FullHdr *)h_addr;
  dimacs_bump(h_addr, 5ULL);
  return h->d.mv + h->d.val + h->fuel;
}

u64 kissat_call_dimacs_tail(u64 d_addr, u64 dv) {
  dimacs_bump(d_addr, dv);
  return dv;
}
"

def SwapFrameSpec : Spec [i64, i64] [] := fun (pa, pb, ()) m Q _ =>
  ∃ (va vb : BitVec 64) (R : Mem 64 → Prop), (cell64 pa va ⋆ cell64 pb vb ⋆ R) m ∧
    ∀ (va' vb' : BitVec 64) (m' : Mem 64), (cell64 pa va' ⋆ cell64 pb vb' ⋆ R) m' → Q () m'

def CheckIdxSpec : Spec [i32, i32] [i32] := fun xs m Q _ =>
  xs.1.toNat ≤ 2 ^ 31 ∧
  ∀ m', m' = m →
    Q (if xs.1 < xs.2.1 then 1#32 else 0#32, ()) m'

def dimacsBumpSpec : Spec [i64, i64] [] := fun xs m Q _ =>
  ∃ (d : KissatDimacs) (R : Mem 64 → Prop),
    (bytes xs.1 (KissatDimacs.toBytes d) ⋆ R) m ∧
    ∀ m',
      (bytes xs.1 (KissatDimacs.toBytes
        { d with mv := d.mv + xs.2.1, val := d.val + 1#64 }) ⋆ R) m' →
      Q () m'

fc_budget 1200 in
theorem fcall_swap_twice_auto (Γ : Env) (X : XPost)
    (hSwap : Γ.Has "swap_cells" SwapFrameSpec)
    (pa pb va vb : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (cell64 pa va ⋆ cell64 pb vb ⋆ R) m) :
    Func.wp Γ swap_twice_body (pa, pb, ()) m
      (fun _ m' => ∃ va' vb' : BitVec 64, (cell64 pa va' ⋆ cell64 pb vb' ⋆ R) m') X := by
  sym =>
  fsteps
  fcall
  fcall
  fsteps
  framecalc

fc_budget 1200 in
theorem fcall_explicit_and_using (Γ : Env) (X : XPost)
    (hSwap : Γ.Has "swap_cells" SwapFrameSpec)
    (hSwapExtra : Γ.Has "swap_cells" SwapFrameSpec)
    (pa pb va vb : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (cell64 pa va ⋆ cell64 pb vb ⋆ R) m) :
    Func.wp Γ swap_twice_body (pa, pb, ()) m
      (fun _ m' => ∃ va' vb' : BitVec 64, (cell64 pa va' ⋆ cell64 pb vb' ⋆ R) m') X := by
  sym =>
  fsteps
  fcall hSwap using hm
  fcall hSwapExtra
  fsteps
  framecalc

fc_budget 1200 in
theorem fcall_standalone_tactic (Γ : Env) (X : XPost)
    (hSwap : Γ.Has "swap_cells" SwapFrameSpec)
    (pa pb pa' va vb : BitVec 64) (R : Mem 64 → Prop)
    (hpa : pa' = pa)
    (m : Mem 64) (hm : (cell64 pa va ⋆ cell64 pb vb ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' => ∃ va' vb' : BitVec 64, (cell64 pa va' ⋆ cell64 pb vb' ⋆ R) m') X
      (Expr.call (as := [i64, i64]) (bs := []) "swap_cells"
        (Arg.var pa', Arg.var pb, ()) fun _ => Expr.ret (rs := []) ()) m := by
  have _ := hpa
  fcall
  sym => fsteps; framecalc

def OptIteSpec (ok : Bool) : Spec [i64, i64] [] := fun xs m Q _ =>
  ∃ (d : KissatDimacs) (R : Mem 64 → Prop),
    (bytes xs.1 (KissatDimacs.toBytes d) ⋆ R) m ∧
    if ok then
      ∀ m', (bytes xs.1 (KissatDimacs.toBytes
        { d with mv := d.mv + xs.2.1, val := d.val + 1#64 }) ⋆ R) m' → Q () m'
    else
      ∀ m', (bytes xs.1 (KissatDimacs.toBytes d) ⋆ R) m' → Q () m'

fc_budget 2000 in
theorem fcall_ite_branch_resolved (Γ : Env) (X : XPost) (ok : Bool) (hok : ok = true)
    (hBump : Γ.Has "dimacs_bump" (OptIteSpec ok))
    (dAddr dv : BitVec 64) (d : KissatDimacs) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes dAddr (KissatDimacs.toBytes d) ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' =>
        (bytes dAddr (KissatDimacs.toBytes
          { d with mv := d.mv + dv, val := d.val + 1#64 }) ⋆ R) m') X
      (Expr.call (as := [i64, i64]) (bs := []) "dimacs_bump"
        (Arg.var dAddr, Arg.var dv, ()) fun _ => Expr.ret (rs := []) ()) m := by
  have _ := hok
  sym =>
  fcall
  fsteps
  framecalc

fc_budget 3500 in
theorem fcall_readonly_pure_pre (Γ : Env) (X : XPost)
    (hChk : Γ.Has "check_idx" CheckIdxSpec)
    (p : BitVec 64) (idx : BitVec 32) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcap : BitVec.ofNat 32 xs.length = BitVec.ofNat 32 xs.length)
    (hibnd : idx.toNat ≤ 2 ^ 31) (hlen : xs.length < 2 ^ 32)
    (_hfit : 4 * xs.length < 2 ^ 64) (_hwrap : p.toNat + 4 * xs.length ≤ 2 ^ 64)
    (hm : (array (t := i32) p xs ⋆ R) m) :
    Func.wp Γ read_checked_body (p, idx, BitVec.ofNat 32 xs.length, ()) m
      (fun res m' =>
        res.1 = (if idx < BitVec.ofNat 32 xs.length then xs[idx.toNat]?.getD 0#32 else 0#32) ∧
        (array (t := i32) p xs ⋆ R) m') X := by
  have _ := hcap
  sym =>
  fsteps
  fcall
  fsteps
  · ftactic =>
      have hne := ‹(if idx < BitVec.ofNat 32 xs.length then 1#32 else 0#32) = 0#32›
      have hge : ¬ (idx < BitVec.ofNat 32 xs.length) := by
        intro hlt
        simp only [hlt, ↓reduceIte] at hne
        exact absurd hne (by decide)
      simp [hge]
      framecalc
  · ftactic =>
      have hne := ‹(if idx < BitVec.ofNat 32 xs.length then 1#32 else 0#32) ≠ 0#32›
      have hlt : idx < BitVec.ofNat 32 xs.length := by
        rcases Classical.em (idx < BitVec.ofNat 32 xs.length) with h | h
        · exact h
        · exact absurd (by simp [h]) hne
      have hnat : idx.toNat < xs.length := by
        simpa [BitVec.lt_def, Nat.mod_eq_of_lt hlen] using hlt
      sym =>
        fsteps
        ftactic =>
          simp [hlt, List.getElem?_eq_getElem hnat]
          framecalc

fc_budget 3000 in
theorem fcall_substruct_repack (Γ : Env) (X : XPost)
    (hBump : Γ.Has "dimacs_bump" dimacsBumpSpec)
    (h : BitVec 64) (s : FullHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) :
    Func.wp Γ kissat_call_dimacs_bump_5_body (h, ()) m
      (fun res m' =>
        let d' : KissatDimacs := { s.d with mv := s.d.mv + 5#64, val := s.d.val + 1#64 }
        res.1 = d'.mv + d'.val + s.fuel ∧
        (bytes h (FullHdr.toBytes { s with d := d' }) ⋆ R) m') X := by
  sym =>
  fsteps
  fcall
  fsteps
  framecalc

fc_budget 1500 in
theorem fcall_arg_var_and_post_frame (Γ : Env) (X : XPost)
    (hBump : Γ.Has "dimacs_bump" dimacsBumpSpec)
    (dAddr dv : BitVec 64) (d : KissatDimacs) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes dAddr (KissatDimacs.toBytes d) ⋆ R) m) :
    Func.wp Γ kissat_call_dimacs_tail_body (dAddr, dv, ()) m
      (fun res m' =>
        res.1 = dv ∧
        (bytes dAddr (KissatDimacs.toBytes
          { d with mv := d.mv + dv, val := d.val + 1#64 }) ⋆ R) m') X := by
  sym =>
  fsteps
  fcall
  fsteps
  framecalc

/-! ## 4. Axiom audit (standard axioms only, zero `sorryAx`) -/

#eval Lean.collectAxioms ``pure_sub_div4_mul
#eval Lean.collectAxioms ``pure_sub_div4_shl
#eval Lean.collectAxioms ``pure_sub_div8_mul
#eval Lean.collectAxioms ``pure_sub_div8_shl
#eval Lean.collectAxioms ``pure_sub_div4_add
#eval Lean.collectAxioms ``arr32_focus_mul4_alias
#eval Lean.collectAxioms ``arr32_focus_comm_mul4
#eval Lean.collectAxioms ``arr32_focus_shl2_alias
#eval Lean.collectAxioms ``arr32_focus_add_shl2
#eval Lean.collectAxioms ``arr32_focus_shifted_alias
#eval Lean.collectAxioms ``arr64_focus_mul8_shl3
#eval Lean.collectAxioms ``c0_u32_scale_rw_safe
#eval Lean.collectAxioms ``c0_u32_shl2_rw_safe
#eval Lean.collectAxioms ``c0_u64_scale_rw_safe
#eval Lean.collectAxioms ``c0_u64_shl3_rw_safe
#eval Lean.collectAxioms ``fcall_swap_twice_auto
#eval Lean.collectAxioms ``fcall_explicit_and_using
#eval Lean.collectAxioms ``fcall_standalone_tactic
#eval Lean.collectAxioms ``fcall_ite_branch_resolved
#eval Lean.collectAxioms ``fcall_readonly_pure_pre
#eval Lean.collectAxioms ``fcall_substruct_repack
#eval Lean.collectAxioms ``fcall_arg_var_and_post_frame

/-! ## 5. `framecalc.normIdx` (`u64` scaling, shifts, branch hyps, `AddrCanon` `>>>`) -/

c0_decl! norm_idx_mod "
u32 c0_u64_idx_rw(u64 p_addr, u64 k, u32 dv) {
  u32 *a = (u32 *)p_addr;
  u32 cur = a[k];
  u32 nv = cur + dv;
  a[k] = nv;
  return nv;
}

u64 c0_u64_idx64_rw(u64 p_addr, u64 k, u64 dv) {
  u64 *a = (u64 *)p_addr;
  u64 cur = a[k];
  u64 nv = cur + dv;
  a[k] = nv;
  return nv;
}

u64 c0_u64_shl3_idx_rw(u64 p_addr, u64 k, u64 dv) {
  u64 *pa = (u64 *)(p_addr + (k << 3));
  u64 cur = *pa;
  u64 nv = cur + dv;
  *pa = nv;
  return nv;
}

u32 c0_lit_shr1_rw(u64 p_addr, u32 lit, u32 cur_vars) {
  if ((lit >> 1) < cur_vars) {
    u32 *a = (u32 *)p_addr;
    u32 v = a[lit >> 1];
    a[lit >> 1] = v + 1u;
    return v;
  }
  return 0u;
}

u64 c0_heap_shl1_add1(u64 p, u64 hlen) {
  u64 c = (p << 1) + 1ULL;
  if (c < hlen) {
    return c;
  }
  return p;
}
"

section NormIdxFalseCompat

set_option framecalc.normIdx false

fc_budget 2500 in
theorem compat_normIdx_false_u64_mul4_legacy_spelling (Γ : Env) (X : XPost)
    (p : BitVec 64) (k : BitVec 64) (dv : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hk : (k * 4#64).toNat / 4 < xs.length)
    (hm4 : (k * 4#64).toNat % 4 = 0)
    (hm : (array (t := i32) p xs ⋆ R) m) :
    Func.wp Γ c0_u64_idx_rw_body (p, k, dv, ()) m
      (fun res m' =>
        let idx := (k * 4#64).toNat / 4
        let val := xs[idx] + dv
        res.1 = val ∧ (array (t := i32) p (xs.set idx val) ⋆ R) m') X := by
  have _ := hm4
  sym =>
  fsteps
  framecalc

fc_budget 2000 in
theorem compat_normIdx_false_branch_unnormalized (Γ : Env) (X : XPost)
    (p hlen : BitVec 64) (m : Mem 64)
    (hp : p.toNat < hlen.toNat) (hlen_lt : hlen.toNat < 2 ^ 30) :
    Func.wp Γ c0_heap_shl1_add1_body (p, hlen, ()) m
      (fun res m' =>
        m' = m ∧ ((2 * p.toNat + 1 < hlen.toNat ∧ res.1 = (p <<< 1) + 1#64) ∨
          (hlen.toNat ≤ 2 * p.toNat + 1 ∧ res.1 = p))) X := by
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hRaw :
          ((p <<< OfNat.ofNat (1 : Nat)).toNat + (1 : BitVec 64).toNat) % 2 ^ 64 <
            hlen.toNat := by
        assumption
      rw [show (p <<< OfNat.ofNat (1 : Nat)).toNat = (p <<< 1).toNat from rfl,
        bv64_shl1_nat_toNat, show (1 : BitVec 64).toNat = 1 from rfl] at hRaw
      refine ⟨rfl, Or.inl ⟨by omega, rfl⟩⟩
  · ftactic =>
      have hRaw :
          ¬((p <<< OfNat.ofNat (1 : Nat)).toNat + (1 : BitVec 64).toNat) % 2 ^ 64 <
            hlen.toNat := by
        assumption
      rw [show (p <<< OfNat.ofNat (1 : Nat)).toNat = (p <<< 1).toNat from rfl,
        bv64_shl1_nat_toNat, show (1 : BitVec 64).toNat = 1 from rfl] at hRaw
      refine ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩

end NormIdxFalseCompat

section NormIdxTrueTests

set_option framecalc.normIdx true

fc_budget 2500 in
theorem normIdx_u64_mul4_rw (Γ : Env) (X : XPost) (p q : BitVec 64)
    (k : BitVec 64) (dv : BitVec 32) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hk : k.toNat < xs.length) (_hfit : 4 * xs.length < 2 ^ 64)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    Func.wp Γ c0_u64_idx_rw_body (p, k, dv, ()) m
      (fun res m' =>
        let val := xs[k.toNat] + dv
        res.1 = val ∧ (array (t := i32) q (xs.set k.toNat val) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 2500 in
theorem normIdx_u64_mul8_rw (Γ : Env) (X : XPost) (p q : BitVec 64)
    (k : BitVec 64) (dv : BitVec 64) (ys : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hk : k.toNat < ys.length) (_hfit : 8 * ys.length < 2 ^ 64)
    (hm : (array64 q ys ⋆ R) m) :
    Func.wp Γ c0_u64_idx64_rw_body (p, k, dv, ()) m
      (fun res m' =>
        let val := ys[k.toNat] + dv
        res.1 = val ∧ (array64 q (ys.set k.toNat val) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 2500 in
theorem normIdx_u64_shl3_rw (Γ : Env) (X : XPost) (p q : BitVec 64)
    (k : BitVec 64) (dv : BitVec 64) (ys : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hk : k.toNat < ys.length) (_hfit : 8 * ys.length < 2 ^ 64)
    (hm : (array64 q ys ⋆ R) m) :
    Func.wp Γ c0_u64_shl3_idx_rw_body (p, k, dv, ()) m
      (fun res m' =>
        let val := ys[k.toNat] + dv
        res.1 = val ∧ (array64 q (ys.set k.toNat val) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 4500 in
theorem normIdx_shr1_branch_and_array (Γ : Env) (X : XPost) (p q : BitVec 64)
    (lit cur_vars : BitVec 32) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hcv : cur_vars.toNat ≤ xs.length)
    (_hfit : 4 * xs.length < 2 ^ 64)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    Func.wp Γ c0_lit_shr1_rw_body (p, lit, cur_vars, ()) m
      (fun res m' =>
        if hlt : lit.toNat / 2 < cur_vars.toNat then
          let idx := lit.toNat / 2
          let val := xs[idx]'(Nat.lt_of_lt_of_le hlt hcv)
          res.1 = val ∧
          (array (t := i32) q (xs.set idx (val + 1#32)) ⋆ R) m'
        else
          res.1 = 0#32 ∧ (array (t := i32) q xs ⋆ R) m') X := by
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hlt : lit.toNat / 2 < cur_vars.toNat := by assumption
      sym =>
        fsteps_nogrp
        ftactic =>
          simp only [hlt, ↓reduceDIte]
          framecalc
  · ftactic =>
      have hge : cur_vars.toNat ≤ lit.toNat / 2 := by assumption
      have hnot : ¬(lit.toNat / 2 < cur_vars.toNat) := by omega
      simp only [hnot, ↓reduceDIte]
      exact ⟨rfl, hm⟩

fc_budget 1200 in
theorem normIdx_shl1_add1_branch_hyps (Γ : Env) (X : XPost)
    (p hlen : BitVec 64) (m : Mem 64)
    (hp : p.toNat < hlen.toNat) (hlen_lt : hlen.toNat < 2 ^ 30) :
    Func.wp Γ c0_heap_shl1_add1_body (p, hlen, ()) m
      (fun res m' =>
        m' = m ∧ ((2 * p.toNat + 1 < hlen.toNat ∧ res.1 = (p <<< 1) + 1#64) ∨
          (hlen.toNat ≤ 2 * p.toNat + 1 ∧ res.1 = p))) X := by
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hlt : 2 * p.toNat + 1 < hlen.toNat := by assumption
      exact ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩
  · ftactic =>
      have hge : hlen.toNat ≤ 2 * p.toNat + 1 := by assumption
      exact ⟨rfl, Or.inr ⟨hge, rfl⟩⟩

theorem normIdx_u64_unbounded_guard_fallback (m : Mem 64) (p : BitVec 64) (k : BitVec 64)
    (xs : List (BitVec 32)) (hk : k.toNat < xs.length) (hm : array (t := i32) p xs m) :
    True := by
  fail_if_success
    have _bad : ∃ F, (cell (t := i32) (p + k * 4#64) xs[k.toNat] ⋆ F) m := by
      framecalc
  have _ := And.intro hk hm
  trivial

theorem hom_rules_smoke (x : BitVec 32) (k : BitVec 64) (p : BitVec 64)
    (hk : k.toNat < 2 ^ 61) (m : Mem 64)
    (h1 : cell (t := i32) (p + BitVec.setWidth 64 (x >>> 1#32) * 4#64) 0#32 m)
    (h2 : (x &&& 0x7FFFFFFF#32).toNat < 10)
    (h3 : (k * 8#64).toNat < 64) :
    cell (t := i32) (p + BitVec.ofNat 64 (4 * (x.toNat / 2))) 0#32 m ∧
    x.toNat % 2 ^ 31 < 10 ∧ 8 * k.toNat < 64 := by
  refine ⟨?_, ?_, ?_⟩
  · framecalc
  · grind (instances := 0)
  · grind (instances := 0)

end NormIdxTrueTests

section NormIdxAndCanonAddrTests

set_option framecalc.canonAddr true
set_option framecalc.normIdx true

fc_budget 900 in
theorem canonAddr_shr1_u32_focus (m : Mem 64) (p q : BitVec 64) (lit : BitVec 32)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop)
    (hpq : p = q) (hlt : lit.toNat / 2 < xs.length)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    ∃ F, (cell (t := i32) (p + BitVec.setWidth 64 (lit >>> 1#32) * 4#64)
      xs[lit.toNat / 2] ⋆ F) m := by
  framecalc

fc_budget 900 in
theorem canonAddr_bv64_shr1_and_shr0 (m : Mem 64) (p : BitVec 64) (k : BitVec 64)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop)
    (hk : k.toNat / 2 < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) :
    (∃ F, (cell (t := i32) (p + (k >>> 1#64) * 4#64) xs[k.toNat / 2] ⋆ F) m) ∧
    (∃ F, (cell (t := i32) (p + ((k >>> 0#64) >>> 1) * 4#64) xs[k.toNat / 2] ⋆ F) m) := by
  constructor <;> framecalc

fc_budget 600 in
theorem canonAddr_ring_shr1_variants (p : BitVec 64) (lit : BitVec 32) (m : Mem 64)
    (hm : cell (t := i32) (p + BitVec.setWidth 64 (lit >>> 1#32) * 4#64) 0#32 m) :
    cell (t := i32) (p + BitVec.setWidth 64 (lit >>> (1 : Nat)) * 4#64) 0#32 m := by
  framecalc

end NormIdxAndCanonAddrTests

#eval Lean.collectAxioms ``compat_normIdx_false_u64_mul4_legacy_spelling
#eval Lean.collectAxioms ``compat_normIdx_false_branch_unnormalized
#eval Lean.collectAxioms ``normIdx_u64_mul4_rw
#eval Lean.collectAxioms ``normIdx_u64_mul8_rw
#eval Lean.collectAxioms ``normIdx_u64_shl3_rw
#eval Lean.collectAxioms ``normIdx_shr1_branch_and_array
#eval Lean.collectAxioms ``normIdx_shl1_add1_branch_hyps
#eval Lean.collectAxioms ``normIdx_u64_unbounded_guard_fallback
#eval Lean.collectAxioms ``hom_rules_smoke
#eval Lean.collectAxioms ``canonAddr_shr1_u32_focus
#eval Lean.collectAxioms ``canonAddr_bv64_shr1_and_shr0
#eval Lean.collectAxioms ``canonAddr_ring_shr1_variants

section FcallV2Tests

def InnerPairMem (pa pb va vb : BitVec 64) : Mem 64 → Prop :=
  cell64 pa va ⋆ cell64 pb vb

def OuterPairMem (pa pb va vb : BitVec 64) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  InnerPairMem pa pb va vb ⋆ F

def SwapWrapSpec : Spec [i64, i64] [] := fun (pa, pb, ()) m Q _ =>
  ∃ (va vb : BitVec 64) (R : Mem 64 → Prop),
    OuterPairMem pa pb va vb R m ∧
    ∀ (va' vb' : BitVec 64) (m' : Mem 64),
      OuterPairMem pa pb va' vb' R m' → Q () m'

-- Compat: default `framecalc.fcall.v2 false` does NOT unfold `OuterPairMem`.
theorem fcall_v2_compat_false_needs_v2 (Γ : Env) (X : XPost)
    (hSwap : Γ.Has "swap_wrap" SwapWrapSpec)
    (pa pb va vb : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (cell64 pa va ⋆ cell64 pb vb ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' => ∃ va' vb' : BitVec 64, (cell64 pa va' ⋆ cell64 pb vb' ⋆ R) m') X
      (Expr.call (as := [i64, i64]) (bs := []) "swap_wrap"
        (Arg.var pa, Arg.var pb, ()) fun _ => Expr.ret (rs := []) ()) m := by
  fail_if_success fcall
  fcall!
  sym => fsteps; framecalc

set_option framecalc.fcall.v2 true in
fc_budget 1500 in
theorem fcall_v2_unfold_nested_mem (Γ : Env) (X : XPost)
    (hSwap : Γ.Has "swap_wrap" SwapWrapSpec)
    (pa pb va vb : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (cell64 pa va ⋆ cell64 pb vb ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' => ∃ va' vb' : BitVec 64, (cell64 pa va' ⋆ cell64 pb vb' ⋆ R) m') X
      (Expr.call (as := [i64, i64]) (bs := []) "swap_wrap"
        (Arg.var pa, Arg.var pb, ()) fun _ => Expr.ret (rs := []) ()) m := by
  sym =>
  fcall
  fsteps
  framecalc

opaque ExtraTagPred : BitVec 64 → BitVec 64 → Mem 64 → Prop

def ExtraFrameSpec : Spec [i64] [] := fun (hp, ()) m Q _ =>
  ∃ (v : BitVec 64) (F : BitVec 64 → BitVec 64 → Mem 64 → Prop) (R : Mem 64 → Prop),
    (cell64 hp v ⋆ F hp v ⋆ R) m ∧
    ∀ (h' : BitVec 64) (m' : Mem 64),
      (cell64 hp (v + 1#64) ⋆ F hp h' ⋆ R) m' → Q () m'

fc_budget 1500 in
theorem fcall_v2_extra_frame_matched (Γ : Env) (X : XPost)
    (hCall : Γ.Has "step_extra" ExtraFrameSpec)
    (hp v : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (cell64 hp v ⋆ ExtraTagPred hp v ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' => ∃ h', (cell64 hp (v + 1#64) ⋆ ExtraTagPred hp h' ⋆ R) m') X
      (Expr.call (as := [i64]) (bs := []) "step_extra"
        (Arg.var hp, ()) fun _ => Expr.ret (rs := []) ()) m := by
  sym =>
  fcall!
  fsteps
  framecalc

fc_budget 1500 in
theorem fcall_v2_extra_frame_default_emp (Γ : Env) (X : XPost)
    (hCall : Γ.Has "step_extra" ExtraFrameSpec)
    (hp v : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (cell64 hp v ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' => (cell64 hp (v + 1#64) ⋆ R) m') X
      (Expr.call (as := [i64]) (bs := []) "step_extra"
        (Arg.var hp, ()) fun _ => Expr.ret (rs := []) ()) m := by
  sym =>
  fcall!
  fsteps
  framecalc

def SubsetPureSpec (P : Nat → Prop) : Spec [i64, i64] [] := fun (hp, v, ()) m Q _ =>
  (∀ k ∈ [0, 1], P k) ∧
  ∃ (R : Mem 64 → Prop),
    (cell64 hp v ⋆ R) m ∧
    ∀ m', (cell64 hp (v + 1#64) ⋆ R) m' → Q () m'

fc_budget 1500 in
theorem fcall_v2_subset_pure_and_rank (Γ : Env) (X : XPost)
    (P : Nat → Prop) (hCall : Γ.Has "sub_pure" (SubsetPureSpec P))
    (hAll : ∀ k ∈ [0, 1, 2], P k)
    (hp v w : BitVec 64) (hwv : w = v) (Q R : Mem 64 → Prop) (m : Mem 64)
    (_hStale : (cell64 hp w ⋆ Q) m)
    (hm : (cell64 hp v ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' => (cell64 hp (v + 1#64) ⋆ R) m') X
      (Expr.call (as := [i64, i64]) (bs := []) "sub_pure"
        (Arg.var hp, Arg.var v, ()) fun _ => Expr.ret (rs := []) ()) m := by
  have _ := hAll
  have _ := hwv
  sym =>
  fcall!
  fsteps
  framecalc

def SimpleRankSpec : Spec [i64, i64] [] := fun (hp, v, ()) m Q _ =>
  ∃ (R : Mem 64 → Prop),
    (cell64 hp v ⋆ R) m ∧
    ∀ m', (cell64 hp (v + 1#64) ⋆ R) m' → Q () m'

-- Verify `_hStale` really causes ambiguity under v1 and is strictly beaten under `fcall!`.
fc_budget 1500 in
theorem fcall_v2_rank_beats_stale_hyp (Γ : Env) (X : XPost)
    (hCall : Γ.Has "simple_rank" SimpleRankSpec)
    (hp v w : BitVec 64) (hwv : w = v) (Q R : Mem 64 → Prop) (m : Mem 64)
    (_hStale : (cell64 hp w ⋆ Q) m)
    (hm : (cell64 hp v ⋆ R) m) :
    wp Γ (rs := [])
      (fun _ m' => (cell64 hp (v + 1#64) ⋆ R) m') X
      (Expr.call (as := [i64, i64]) (bs := []) "simple_rank"
        (Arg.var hp, Arg.var v, ()) fun _ => Expr.ret (rs := []) ()) m := by
  have _ := hwv
  fail_if_success fcall
  sym =>
  fcall!
  fsteps
  framecalc

#eval Lean.collectAxioms ``fcall_v2_compat_false_needs_v2
#eval Lean.collectAxioms ``fcall_v2_unfold_nested_mem
#eval Lean.collectAxioms ``fcall_v2_extra_frame_matched
#eval Lean.collectAxioms ``fcall_v2_extra_frame_default_emp
#eval Lean.collectAxioms ``fcall_v2_subset_pure_and_rank
#eval Lean.collectAxioms ``fcall_v2_rank_beats_stale_hyp

-- Regression: `let`-bound symbolic `Nat.mod` / `BitVec.toNat` expressions (`padNat` / `avail`)
-- must not trigger unbounded `withDefault` definitional equality in `discharge?`.
theorem framecalc_let_nat_mod_no_maxRecDepth
    (workPtr workLen : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (_hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hm : (region workPtr workLen.toNat ⋆ R) m) :
    let padNat := (8 - workPtr.toNat % 8) % 8
    padNat + 776 ≤ workLen.toNat →
    let workBase := workPtr + BitVec.ofNat 64 padNat
    let avail := workLen.toNat - padNat
    let padR := region workPtr padNat ⋆ R
    (region workBase 776 ⋆ region (workBase + 776#64) (avail - 776) ⋆ padR) m := by
  intro padNat hlen_ge workBase avail padR
  have _ : workLen.toNat ≤ 2 ^ 64 := by omega
  have _ : padNat + (776 + (avail - 776)) = workLen.toNat := by omega
  dsimp only [workBase, padR]
  framecalc using hm

#eval Lean.collectAxioms ``framecalc_let_nat_mod_no_maxRecDepth

end FcallV2Tests

end FCErgoScaleFcallTest
