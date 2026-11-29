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

end FCErgoScaleFcallTest
