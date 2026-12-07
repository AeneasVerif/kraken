/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Module
import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
import LeanQbe.T.Examples.Kissat.Src.Heap
import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
import LeanQbe.T.Examples.Kissat.Src.Arena
import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.HeaderElab
meta import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Proofs.Heap.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Arena.Basic
import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.TailrecLoop
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbeTest.T.FrameCalc.LetStepper
import LeanQbe.T.Native.Std3Guard

/-!
# Canonical Address Focusing (`framecalc.canonAddr true`) & C0 Mutation Suite

Tests PR-B of the `wnf`/`grind` address-equality plan (`set_option framecalc.canonAddr true`):
1. Canonical `focusIndex?` + `wnfExprOnSession` index normalization (`xs[cref.toNat + 2]`,
   `xs.set (cref.toNat + 2) v`), `Sym.Arith` `ringEq?` in `proveArgEq?`, `bytesSlice`,
   `bytesMerge`, negative-offset subtraction (`neg ≤ pos`), and E-graph base alignment.
2. Diagnostics (`misaligned offset (residue ...)`, normalized `index ... bounds`,
   `non-negative offset guard`, and blocked candidate not scanning other buckets).
3. 12 C0 mutation resilience tests (`M1`–`M5`, `M8`, and combined `All`) adapted from `93a4ae95`,
   verified with `framecalc.canonAddr true`, `framecalc.check true`, `<= std3`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace FCCanonAddrTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-! ## 1. Canonical Focusing, `wnf` Index Normalization, `ringEq?`, and `Bytes` -/

fc_budget 600 in
theorem canon_m5_i32_shift (a : BitVec 64) (i : BitVec 32) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hi : i.toNat < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (a + (i.zeroExtend 64 <<< 2)) v ⋆ F) m := by
  framecalc

fc_budget 700 in
theorem canon_wnf_idx_spelling (a : BitVec 64) (cref : BitVec 32) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hcr : cref.toNat + 2 < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ F, (cell (t := i32) (a + (cref.setWidth 64 + 2#64) * 4#64) xs[cref.toNat + 2] ⋆ F) m := by
  framecalc

fc_budget 1500 in
theorem canon_store_clean_list_set (m : Mem 64) (a : BitVec 64) (cref : BitVec 32)
    (xs : List (BitVec 32)) (v : BitVec 32) (R : Mem 64 → Prop)
    (hcr : cref.toNat + 2 < xs.length) (hm : (array (t := i32) a xs ⋆ R) m) :
    let m1 := m.storeInt (a + ((cref.setWidth 64 + 2#64) <<< 2)) 4 v.toInt
    ∃ xs' : List (BitVec 32),
      xs' = xs.set (cref.toNat + 2) v ∧ (array (t := i32) a xs' ⋆ R) m1 := by
  lstep
  refine ⟨_, ?_, by assumption⟩
  exact ‹_ = xs.set (cref.toNat + 2) v›

fc_budget 900 in
theorem canon_sub_offset_focus (a : BitVec 64) (i : BitVec 32) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hi1 : 1 ≤ i.toNat) (hi2 : i.toNat - 1 < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) ((a + (i.zeroExtend 64 <<< 2)) - 4#64) v ⋆ F) m := by
  framecalc

fc_budget 600 in
theorem canon_ring_eq_match (p : BitVec 64) (i : BitVec 32) (v : BitVec 32) (m : Mem 64)
    (hm : cell (t := i32) (p + (i.zeroExtend 64 <<< 2) + 8#64) v m) :
    cell (t := i32) (p + BitVec.ofNat 64 (4 * i.toNat + 8)) v m := by
  framecalc

fc_budget 850 in
theorem canon_slice_i32 (a : BitVec 64) (i : BitVec 32) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hi : i.toNat + 3 ≤ xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ (sub : List (BitVec 32)) (F : Mem 64 → Prop),
      (array (t := i32) (a + (i.zeroExtend 64 <<< 2)) sub ⋆ F) m ∧ sub.length = 3 := by
  framecalc

fc_budget 1000 in
theorem canon_bytes_slice_shift (a : BitVec 64) (i : BitVec 32) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hi : 4 * i.toNat + 4 ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) (hm : (bytes a bs ⋆ R) m) :
    ∃ (sub : List UInt8) (F : Mem 64 → Prop),
      (bytes (a + (i.zeroExtend 64 <<< 2)) sub ⋆ F) m ∧ sub.length = 4 := by
  framecalc

fc_budget 8000 in
theorem canon_bytes_merge_shift (a : BitVec 64) (i : BitVec 32) (bs1 bs2 : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h1 : bs1.length = 8) (h2 : bs2.length = 8)
    (hi : 4 * i.toNat < 8) (hiEnd : 8 ≤ 4 * i.toNat + 6)
    (hm : (bytes a bs1 ⋆ bytes (a + 8#64) bs2 ⋆ R) m) :
    ∃ (sub : List UInt8) (F : Mem 64 → Prop),
      (bytes (a + (i.zeroExtend 64 <<< 2)) sub ⋆ F) m ∧ sub.length = 6 := by
  framecalc

fc_budget 600 in
theorem canon_alias_base_via_fact (a b : BitVec 64) (xs ys : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hab : b = a + 8#64) (hxs : 3 < xs.length)
    (hm : (array (t := i32) a xs ⋆ array (t := i32) b ys ⋆ R) m) :
    ∃ F, (cell (t := i32) (b + 4#64) xs[3] ⋆ F) m := by
  framecalc

/-! ## 2. Diagnostics & Blocked-Candidate Isolation -/

/-- misaligned offset (residue 2 mod 4) -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (i : BitVec 32) (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : i.toNat + 2 < xs.length) (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ v F, (cell (t := i32) (a + (i.zeroExtend 64 <<< 2) + 2#64) v ⋆ F) m := by
  framecalc

/-- 2 * i.toNat + 1 < xs.length (index 2 * i.toNat + 1 bounds) -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (i : BitVec 32) (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ v F, (cell (t := i32) (a + ((i.setWidth 64 <<< 1) + 1#64) * 4#64) v ⋆ F) m := by
  framecalc

/-- non-negative offset guard -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (i : BitVec 32) (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ v F, (cell (t := i32) ((a + (i.zeroExtend 64 <<< 2)) - 4#64) v ⋆ F) m := by
  framecalc


#assert_std3 canon_m5_i32_shift
#assert_std3 canon_wnf_idx_spelling
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``canon_store_clean_list_set, ``canon_sub_offset_focus, ``canon_ring_eq_match,
  ``canon_slice_i32, ``canon_bytes_slice_shift, ``canon_bytes_merge_shift,
  ``canon_alias_base_via_fact]

end FCCanonAddrTest

meta section

namespace FCCanonAddrBench

open Lean Meta Elab Command Term

private def sepL (atoms : Array Expr) : MetaM Expr :=
  let rest := atoms.extract 1 atoms.size
  rest.foldlM (fun acc a => mkAppM ``Std.ExtHashMap.sep #[acc, a]) atoms[0]!

private partial def withBvPtrs {α} (bvTy : Expr) (pfx : String) (n i : Nat)
    (acc : Array Expr) (k : Array Expr → TermElabM α) : TermElabM α := do
  if i ≥ n then k acc
  else
    withLocalDeclD (Name.mkSimple s!"{pfx}{i}") bvTy fun x =>
      withBvPtrs bvTy pfx n (i + 1) (acc.push x) k

private partial def withListHyps {α} (listTy : Expr) (pfx : String) (n i : Nat)
    (acc : Array Expr) (k : Array Expr → TermElabM α) : TermElabM α := do
  if i ≥ n then k acc
  else
    withLocalDeclD (Name.mkSimple s!"{pfx}{i}") listTy fun x =>
      withListHyps listTy pfx n (i + 1) (acc.push x) k

private def mkBv64Lit (n : Nat) : MetaM Expr :=
  mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit n]

private def runBlockedN40 : TermElabM (Nat × FC.AddrStats) := do
  let memTy := mkApp (mkConst ``Mem) (mkRawNatLit 64)
  let bv64 := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let bv32 := mkApp (mkConst ``BitVec) (mkRawNatLit 32)
  let list32 := mkApp (mkConst ``List [Level.zero]) bv32
  let i32Ty := mkApp (mkConst ``LeanQbe.T.Ty.bits) (mkNatLit 32)
  withLocalDeclD `m memTy fun m =>
  withBvPtrs bv64 "b" 10 0 #[] fun bs =>
  withListHyps list32 "xs" 10 0 #[] fun xss =>
  withLocalDeclD `k (mkConst ``Nat) fun kIdx => do
    -- Link all base pointers into one `comps` component to verify blocked `bs[0]` does NOT scan
    -- other buckets (`bs[1]..bs[9]`) when `framecalc.canonAddr = true`.
    let mut eqTypes : Array Expr := #[]
    for i in [1:10] do
      eqTypes := eqTypes.push (← mkAppM ``Ne #[bs[0]!, bs[i]!])
    let rec withNeqs (idx : Nat) (k : TermElabM (Nat × FC.AddrStats)) :
        TermElabM (Nat × FC.AddrStats) := do
      if h : idx < eqTypes.size then
        withLocalDeclD (Name.mkSimple s!"hne{idx}") eqTypes[idx] fun _ => withNeqs (idx + 1) k
      else k
    withNeqs 0 do
      let mut srcAtoms : Array Expr := #[]
      for i in [:10] do
        let arr ← mkAppOptM ``LeanQbe.T.array #[some i32Ty, some bs[i]!, some xss[i]!]
        srcAtoms := srcAtoms.push arr
      let hTy := mkApp (← sepL srcAtoms) m
      let offN ← mkAppM ``HMul.hMul #[mkNatLit 4, kIdx]
      let tgtAddr ← mkAppM ``HAdd.hAdd #[bs[0]!, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, offN]]
      let tgtTy ← withLocalDeclD `v bv32 fun v => do
        let atom ← mkAppOptM ``LeanQbe.T.cell #[some i32Ty, some tgtAddr, some v]
        let F ← mkArrow memTy (mkSort .zero)
        withLocalDeclD `F F fun fVar => do
          let sepF ← mkAppM ``Std.ExtHashMap.sep #[atom, fVar]
          let exF ← mkAppM ``Exists #[← mkLambdaFVars #[fVar] (mkApp sepF m)]
          mkAppM ``Exists #[← mkLambdaFVars #[v] exF]
      withLocalDeclD `hm hTy fun _ => do
        withOptions (fun opts => FC.framecalc.canonAddr.set opts true) do
          FC.resetAddrStats
          let g ← mkFreshExprSyntheticOpaqueMVar tgtTy
          let hb0 ← IO.getNumHeartbeats
          let ok ← try
            let res ← FC.frameMeta [g.mvarId!] { check := false }
            pure res.isEmpty
          catch _ =>
            pure false
          let hb := ((← IO.getNumHeartbeats) - hb0) / 1000
          let stats ← FC.getAddrStats
          if ok then throwError "blocked N=40 test unexpectedly succeeded"
          return (hb, stats)

#eval show CommandElabM Unit from Command.liftTermElabM do
  let (hb, st) ← runBlockedN40
  logInfo m!"canonAddr blocked same-comp (10 arrays): {hb} kHB, procs={st.procs}, \
    solver={st.totalSolverCalls}"
  if st.procs > 2 then
    throwError "blocked candidate scanned other buckets: procs={st.procs} \
      solver={st.totalSolverCalls} arr={st.solverArray} bytes={st.solverBytes}"
  if st.totalSolverCalls > 2 then
    throwError "blocked candidate called solver {st.totalSolverCalls} > 2 times"

end FCCanonAddrBench

end

/-! ## 3. C0 Mutation Resilience Suite (`M1`–`M5` + `M8` + Combined, `canonAddr true`) -/

namespace FCCanonAddrMutations

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Src.Heap
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Src.Arena
open LeanQbe.T.Examples.Kissat.Proofs.Heap
open LeanQbe.T.Examples.Kissat.Proofs.Arena

section

kissat_c0! mut_suite "
#include \"kissat_internal.h\"

/* === kissat_bubble_down mutations === */

void bd_m1(FullHdr *h, u32 v) {
  u64 nvars = h->cur_vars;
  if (nvars <= (u64)v) { return; }
  u32 *hp = (u32 *)h->heap;
  u32 *ps = (u32 *)h->pos;
  u64 *sc = (u64 *)h->score;
  u32 p = ps[v];
  u64 hlen = h->heap_len;
  if (hlen <= (u64)p || nvars < hlen || v != hp[p]) { return; }
  u64 vsc = sc[v];
  while (true) {
    u64 cp = ((u64)p << 1) + 1ULL;
    if (hlen <= cp) { break; }
    u32 cv = hp[cp];
    if (nvars <= (u64)cv) { break; }
    u64 csc = sc[cv];
    u64 sp = cp + 1ULL;
    if (hlen > sp) {
      u32 sv = hp[sp];
      if (nvars > (u64)sv) {
        u64 ssc = sc[sv];
        if (csc < ssc) { cp = sp; cv = sv; csc = ssc; }
      }
    }
    if (vsc >= csc) { break; }
    hp[p] = cv;
    ps[cv] = p;
    p = (u32)cp;
  }
  hp[p] = v;
  ps[v] = p;
}

void bd_m2(FullHdr *h, u32 v) {
  u64 nvars = h->cur_vars;
  if ((u64)v >= nvars) { return; }
  u32 *hp = (u32 *)h->heap;
  u32 *ps = (u32 *)h->pos;
  u64 *sc = (u64 *)h->score;
  u32 p = ps[v];
  u64 hlen = h->heap_len;
  if ((u64)p >= hlen || !(hlen <= nvars) || hp[p] != v) { return; }
  u64 vsc = sc[v];
  while (true) {
    u64 cp = ((u64)p << 1) + 1ULL;
    if (!(cp < hlen)) { break; }
    u32 cv = hp[cp];
    if (!((u64)cv < nvars)) { break; }
    u64 csc = sc[cv];
    u64 sp = cp + 1ULL;
    if (!(sp >= hlen)) {
      u32 sv = hp[sp];
      if (!((u64)sv >= nvars)) {
        u64 ssc = sc[sv];
        if (!(ssc <= csc)) { cp = sp; cv = sv; csc = ssc; }
      }
    }
    if (!(csc > vsc)) { break; }
    hp[p] = cv;
    ps[cv] = p;
    p = (u32)cp;
  }
  hp[p] = v;
  ps[v] = p;
}

void bd_m3(FullHdr *h, u32 v) {
  u64 nvars = h->cur_vars;
  u64 v_wide = (u64)v;
  bool bad_v = v_wide >= nvars;
  if (bad_v) { return; }
  u32 *hp = (u32 *)h->heap;
  u32 *ps = (u32 *)h->pos;
  u64 *sc = (u64 *)h->score;
  u32 p = ps[v];
  u64 hlen = h->heap_len;
  u64 p_wide = (u64)p;
  if (p_wide >= hlen || hlen > nvars || hp[p_wide] != v) { return; }
  u64 vsc = sc[v_wide];
  while (true) {
    u64 two_p = (u64)p << 1;
    u64 cp = two_p + 1ULL;
    if (cp >= hlen) { break; }
    u32 cv = hp[cp];
    u64 cv_wide = (u64)cv;
    if (cv_wide >= nvars) { break; }
    u64 csc = sc[cv_wide];
    u64 sp = cp + 1ULL;
    if (sp < hlen) {
      u32 sv = hp[sp];
      u64 sv_wide = (u64)sv;
      if (sv_wide < nvars) {
        u64 ssc = sc[sv_wide];
        bool better = ssc > csc;
        if (better) { cp = sp; cv = sv; csc = ssc; }
      }
    }
    if (csc <= vsc) { break; }
    hp[p] = cv;
    ps[cv_wide] = p;
    p = (u32)cp;
  }
  hp[p] = v;
  ps[v_wide] = p;
}

void bd_m4(FullHdr *h, u32 v) {
  u64 nvars = h->cur_vars;
  u64 v64 = (u64)v;
  if (v64 >= nvars) { return; }
  u32 *hp = (u32 *)h->heap;
  u32 *ps = (u32 *)h->pos;
  u64 *sc = (u64 *)h->score;
  u32 p = ps[v64];
  u64 hlen = h->heap_len;
  u64 p0_64 = (u64)p;
  if (p0_64 >= hlen || hlen > nvars || hp[p0_64] != v) { return; }
  u64 vsc = sc[v64];
  while (true) {
    u64 p64 = (u64)p;
    u64 cp = (p64 << 1) + 1ULL;
    if (cp >= hlen) { break; }
    u32 cv = hp[cp];
    u64 cv64 = (u64)cv;
    if (cv64 >= nvars) { break; }
    u64 csc = sc[cv64];
    u64 sp = cp + 1ULL;
    if (sp < hlen) {
      u32 sv = hp[sp];
      u64 sv64 = (u64)sv;
      if (sv64 < nvars) {
        u64 ssc = sc[sv64];
        if (ssc > csc) { cp = sp; cv = sv; csc = ssc; }
      }
    }
    if (csc <= vsc) { break; }
    hp[p64] = cv;
    ps[(u64)cv] = p;
    p = (u32)cp;
  }
  hp[(u64)p] = v;
  ps[v64] = p;
}

void bd_m5(FullHdr *h, u32 v) {
  u64 nvars = h->cur_vars;
  if ((u64)v >= nvars) { return; }
  u32 *hp = (u32 *)h->heap;
  u32 *ps = (u32 *)h->pos;
  u64 *sc = (u64 *)h->score;
  u32 p = *(ps + (u64)v);
  u64 hlen = h->heap_len;
  if ((u64)p >= hlen || hlen > nvars || *(u32 *)((u8 *)hp + ((u64)p << 2)) != v) { return; }
  u64 vsc = *(u64 *)((u8 *)sc + ((u64)v << 3));
  while (true) {
    u64 cp = ((u64)p * 2ULL) + 1ULL;
    if (cp >= hlen) { break; }
    u32 cv = *(hp + cp);
    if ((u64)cv >= nvars) { break; }
    u64 csc = *(sc + (u64)cv);
    u64 sp = cp + 1ULL;
    if (sp < hlen) {
      u32 sv = *(u32 *)((u8 *)hp + (sp << 2));
      if ((u64)sv < nvars) {
        u64 ssc = *(u64 *)((u8 *)sc + ((u64)sv << 3));
        if (ssc > csc) { cp = sp; cv = sv; csc = ssc; }
      }
    }
    if (csc <= vsc) { break; }
    *(u32 *)((u8 *)hp + ((u64)p << 2)) = cv;
    *(ps + (u64)cv) = p;
    p = (u32)cp;
  }
  *(hp + (u64)p) = v;
  *(u32 *)((u8 *)ps + ((u64)v << 2)) = p;
}

void bd_all(FullHdr *h, u32 v) {
  u64 nvars = h->cur_vars;
  u64 v64 = (u64)v;
  if (!(v64 < nvars)) { return; }
  u64 hlen = h->heap_len;
  u32 *ps = (u32 *)h->pos;
  u32 *hp = (u32 *)h->heap;
  u64 *sc = (u64 *)h->score;
  u32 p = *(u32 *)((u8 *)ps + (v64 << 2));
  if (hlen <= (u64)p || !(hlen <= nvars) || v != *(hp + (u64)p)) { return; }
  u64 vsc = *(u64 *)((u8 *)sc + (v64 << 3));
  while (true) {
    u64 two_p = (u64)p * 2ULL;
    u64 cp = two_p + 1ULL;
    if (!(cp < hlen)) { break; }
    u32 cv = *(u32 *)((u8 *)hp + (cp << 2));
    u64 cv64 = (u64)cv;
    if (nvars <= cv64) { break; }
    u64 csc = *(sc + cv64);
    u64 sp = 1ULL + cp;
    if (!(hlen <= sp)) {
      u32 sv = *(hp + sp);
      u64 sv64 = (u64)sv;
      if (!(sv64 >= nvars)) {
        u64 ssc = *(u64 *)((u8 *)sc + (sv64 << 3));
        if (csc < ssc) { cp = sp; cv = sv; csc = ssc; }
      }
    }
    if (vsc >= csc) { break; }
    *(hp + (u64)p) = cv;
    *(u32 *)((u8 *)ps + ((u64)cv << 2)) = p;
    p = (u32)cp;
  }
  *(u32 *)((u8 *)hp + ((u64)p << 2)) = v;
  *(ps + v64) = p;
}

/* === kissat_arena_next mutations === */

u32 an_m1(FullHdr *h, u32 cref) {
  u32 *ar = (u32 *)h->arena;
  u64 alen = h->arena_len;
  if (alen < (u64)cref + 3ULL) { return (u32)alen; }
  u32 hdr = ar[cref];
  u32 sz = ar[(u64)cref + 2ULL];
  u64 p = (u64)cref + 3ULL + (u64)sz;
  if (alen < p) { return (u32)alen; }
  if (0u != (hdr & PH_SHRK)) {
    while (alen > p && 0xFFFFFFFFu != ar[p]) { p = p + 1ULL; }
    if (alen > p) { p = p + 1ULL; }
  }
  return (u32)p;
}

u32 an_m2(FullHdr *h, u32 cref) {
  u32 *ar = (u32 *)h->arena;
  u64 alen = h->arena_len;
  if (!((u64)cref + 3ULL <= alen)) { return (u32)alen; }
  u32 hdr = ar[cref];
  u32 sz = ar[(u64)cref + 2ULL];
  u64 p = (u64)cref + 3ULL + (u64)sz;
  if (!(p <= alen)) { return (u32)alen; }
  if ((hdr & PH_SHRK) != 0u) {
    while (!(p >= alen) && ar[p] != 0xFFFFFFFFu) { p = p + 1ULL; }
    if (!(p >= alen)) { p = p + 1ULL; }
  }
  return (u32)p;
}

u32 an_m3(FullHdr *h, u32 cref) {
  u32 *ar = (u32 *)h->arena;
  u64 alen = h->arena_len;
  u64 c3 = (u64)cref + 3ULL;
  if (c3 > alen) { return (u32)alen; }
  u32 hdr = ar[cref];
  u64 c2 = (u64)cref + 2ULL;
  u32 sz = ar[c2];
  u64 p = c3 + (u64)sz;
  if (p > alen) { return (u32)alen; }
  u32 shrk_bit = hdr & PH_SHRK;
  if (shrk_bit != 0u) {
    while (p < alen && ar[p] != 0xFFFFFFFFu) {
      u64 next_p = p + 1ULL;
      p = next_p;
    }
    if (p < alen) { p = p + 1ULL; }
  }
  return (u32)p;
}

u32 an_m4(FullHdr *h, u32 cref) {
  u32 *ar = (u32 *)h->arena;
  u64 alen = h->arena_len;
  u64 cref64 = (u64)cref;
  if (cref64 + 3ULL > alen) { return (u32)alen; }
  u32 hdr = ar[cref64];
  u32 sz = ar[cref64 + 2ULL];
  u64 p = cref64 + 3ULL + (u64)sz;
  if (p > alen) { return (u32)alen; }
  if ((hdr & PH_SHRK) != 0u) {
    while (p < alen && ar[p] != 0xFFFFFFFFu) { p = p + 1ULL; }
    if (p < alen) { p = p + 1ULL; }
  }
  return (u32)p;
}

u32 an_m5(FullHdr *h, u32 cref) {
  u32 *ar = (u32 *)h->arena;
  u64 alen = h->arena_len;
  if ((u64)cref + 3ULL > alen) { return (u32)alen; }
  u32 hdr = *(u32 *)((u8 *)ar + ((u64)cref << 2));
  u32 sz = *(u32 *)((u8 *)ar + (((u64)cref + 2ULL) << 2));
  u64 p = (u64)cref + 3ULL + (u64)sz;
  if (p > alen) { return (u32)alen; }
  if ((hdr & PH_SHRK) != 0u) {
    while (p < alen && *(ar + p) != 0xFFFFFFFFu) { p = p + 1ULL; }
    if (p < alen) { p = p + 1ULL; }
  }
  return (u32)p;
}

u32 an_all(FullHdr *h, u32 cref) {
  u64 alen = h->arena_len;
  u32 *ar = (u32 *)h->arena;
  u64 cref64 = (u64)cref;
  u64 end_hdr = 3ULL + cref64;
  if (!(end_hdr <= alen)) { return (u32)alen; }
  u32 sz = *(u32 *)((u8 *)ar + ((2ULL + cref64) << 2));
  u32 hdr = *(ar + cref64);
  u64 p = (u64)sz + end_hdr;
  if (alen < p) { return (u32)alen; }
  if (0u != (hdr & PH_SHRK)) {
    while (!(p >= alen) && 0xFFFFFFFFu != *(u32 *)((u8 *)ar + (p << 2))) {
      u64 nxt = 1ULL + p;
      p = nxt;
    }
    if (!(alen <= p)) { p = 1ULL + p; }
  }
  return (u32)p;
}
"

end

private theorem bv64_setWidth32_shl1_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< (1 : BitVec 64)).toNat = 2 * x.toNat := by
  have hx := x.isLt
  rw [LeanQbe.T.FC.Wnf.toNat_shiftLeft_bv, BitVec.toNat_setWidth,
    show ((1 : BitVec 64)).toNat = 1 from rfl, Nat.pow_one]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_setWidth32_shl1_nat_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  have hx := x.isLt
  rw [LeanQbe.T.FC.Wnf.toNat_shiftLeft_nat, BitVec.toNat_setWidth, Nat.pow_one]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_setWidth32_mul2_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x * (2 : BitVec 64)).toNat = 2 * x.toNat := by bv_omega

private theorem two_pow_one_ofNat : (2 : Nat) ^ (OfNat.ofNat 1 : Nat) = 2 := rfl

local macro "close_inv2" i:ident m':ident h:ident : tactic => `(tactic| (
  apply $h (_, _, _) $m'
  wnf at *
  have hi32 := ($i).isLt
  refine ⟨?_, ?_, ?_, rfl⟩ <;> (
    try simp only [two_pow_one_ofNat, bv64_setWidth32_shl1_toNat,
      bv64_setWidth32_shl1_nat_toNat, bv64_setWidth32_mul2_toNat,
      BitVec.toNat_add, BitVec.toNat_ofNat] at *
    bv_omega)))

local macro "prove_bd_canon" : tactic => `(tactic| (
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨h, hp, ps, sc, R, ⟨hcv_lt, hhp_len, hps_len, hsc_len⟩, hm, hQ⟩
  sym =>
    fsteps_nogrp
    all_goals try (ftactic => exact hQ hp ps m rfl rfl hm)
    all_goals try (ftactic =>
      change wp _ _ _ _ _
      wnf at *
      have hp0_lt : ps[v.toNat].toNat < h.heap_len.toNat := by omega
      have hhl_le : h.heap_len.toNat ≤ h.cur_vars.toNat := by omega
      sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hQ hp ps m rfl rfl hm))
    all_goals (ftactic =>
        wnf at *
        have hv_lt : v.toNat < h.cur_vars.toNat := by omega
        have hp0_lt : ps[v.toNat].toNat < h.heap_len.toNat := by omega
        have hhl_le : h.heap_len.toNat ≤ h.cur_vars.toNat := by omega
        let Inv : (BitVec 32 × List (BitVec 32) × List (BitVec 32)) → Mem 64 → Prop :=
          fun (i, hp', ps') m' =>
            i.toNat < h.heap_len.toNat ∧ hp'.length = hp.length ∧ ps'.length = ps.length ∧
            (HeapMem p h hp' ps' sc ⋆ R) m'
        refine wp_while_break_state
          (fun st => (st.1, ())) Inv
          (fun st => (st.1, ())) (fun st => h.heap_len.toNat - st.1.toNat) Inv
          ?_ ?_ ?_
        · rintro B ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩
          dsimp only; rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps
            all_goals (ftactic =>
              exact hQ (hp'.set i.toNat v) (ps'.set v.toNat i) _
                (by rw [List.length_set, hhp']) (by rw [List.length_set, hps']) (by framecalc))
        · rintro B L ⟨i, hp', ps'⟩ m' hB hL ⟨hi_lt, hhp', hps', hm'⟩
          dsimp only; rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            all_goals try (ftactic => exact hB ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩)
            all_goals (ftactic =>
                let Inv2 : (BitVec 64 × BitVec 32 × BitVec 64) → Mem 64 → Prop :=
                  fun (cp', cv', csc') m2 =>
                    i.toNat < cp'.toNat ∧ cp'.toNat < h.heap_len.toNat ∧
                    cv'.toNat < h.cur_vars.toNat ∧ m2 = m'
                refine wp_join_state (ts := [i64, i32, i64])
                  (fun (cp', cv', csc') => (cp', cv', csc', ())) Inv2 ?_ ?_
                · rintro J ⟨cp', cv', csc'⟩ m2 ⟨hgt, hlt, hcv_lt', hm2⟩
                  rw [hm2]; dsimp only; rw [Blocks.get_here]; dsimp only
                  have hcp32 : (cp'.setWidth 32).toNat = cp'.toNat :=
                    bv64_setWidth32_toNat_of_lt (by omega)
                  sym =>
                    fsteps_nogrp
                    all_goals try (ftactic => exact hB ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩)
                    all_goals (ftactic =>
                        first
                        | exact hL (cp'.setWidth 32, hp'.set i.toNat cv', ps'.set cv'.toNat i) _
                            (Nat.sub_lt_sub_left hi_lt (hcp32 ▸ hgt))
                            ⟨hcp32 ▸ hlt, by rw [List.length_set, hhp'],
                              by rw [List.length_set, hps'], by framecalc⟩
                        | exact hL (cp'.setWidth 32, hp'.set i.toNat cv',
                              ps'.set (hp'[2 * i.toNat + 1]?.getD 0#32).toNat i) _
                            (Nat.sub_lt_sub_left hi_lt (hcp32 ▸ hgt))
                            ⟨hcp32 ▸ hlt, by rw [List.length_set, hhp'],
                              by rw [List.length_set, hps'], by
                                wnf at *
                                try simp only [two_pow_one_ofNat] at *
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                framecalc⟩)
                · intro J hJ
                  have hi32 := i.isLt
                  have hcp_gt : i.toNat < 2 * i.toNat + 1 := by omega
                  wnf at *
                  have hcp_lt : 2 * i.toNat + 1 < h.heap_len.toNat := by omega
                  have hcv_lt0 : hp'[2 * i.toNat + 1].toNat < h.cur_vars.toNat := by omega
                  sym =>
                    fsteps_nogrp
                    all_goals try (ftactic =>
                      refine wp_join_state (ts := [i64, i32, i64])
                        (fun (cp', cv', csc') => (cp', cv', csc', ())) Inv2
                        (fun _ st m2 hst => by rw [Blocks.get_here]; exact hJ st m2 hst) ?_
                      intro J1 hJ1
                      sym =>
                        fsteps_nogrp
                        all_goals try (ftactic =>
                          refine wp_join_state (ts := [i64, i32, i64])
                            (fun (cp', cv', csc') => (cp', cv', csc', ())) Inv2
                            (fun _ st m2 hst => by rw [Blocks.get_here]; exact hJ1 st m2 hst) ?_
                          intro J2 hJ2
                          sym =>
                            fsteps_nogrp
                            all_goals (ftactic => close_inv2 i m' hJ2))
                        all_goals (ftactic => close_inv2 i m' hJ1))
                    all_goals (ftactic => close_inv2 i m' hJ))
        · intro B L _ hL
          exact hL ⟨ps[v.toNat], hp, ps⟩ m ⟨hp0_lt, rfl, rfl, hm⟩)))

local macro "close_an_loop_goal" Q:ident h:ident ar:ident t:ident hQ:ident hskip_eq:ident
    mL:ident : tactic => `(tactic| (
  first
  | (change _ < _
     wnf at *; omega)
  | (change _ ≤ _ ∧ _
     wnf at *
     have ht_lt : ($t).toNat < ($h).arena_len.toNat := by omega
     have hstep := @arenaSkipShrk_step $ar ($h).arena_len.toNat ($t).toNat ht_lt (by omega)
     have hne : ($ar)[($t).toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
       rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
       intro heq
       first
       | exact ‹($ar)[($t).toNat] ≠ 4294967295#32› heq
       | exact ‹¬(($ar)[($t).toNat] = 4294967295#32)› heq
       | exact ‹¬(4294967295#32 = ($ar)[($t).toNat])› heq.symm
     rw [ite_eq_left hne] at hstep
     refine ⟨by omega, by omega, ?_, rfl⟩
     have hsk := $hskip_eq
     first
     | exact Eq.trans hsk hstep
     | (rw [Nat.add_comm ($t).toNat 1] at hstep; exact Eq.trans hsk hstep))
  | (change $Q (BitVec.setWidth 32 (_ + _), ()) _
     wnf at *
     have ht_lt : ($t).toNat < ($h).arena_len.toNat := by omega
     have hstep := @arenaSkipShrk_step $ar ($h).arena_len.toNat ($t).toNat ht_lt (by omega)
     have heq : ($ar)[($t).toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
       rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
       first | assumption | (symm; assumption)
     rw [ite_eq_right (by simpa using heq)] at hstep
     have hQ1 := $hQ
     have hsk := $hskip_eq
     rw [hsk, hstep] at hQ1
     refine Eq.mp (congrArg (fun x : BitVec 32 => $Q (x, ()) $mL) ?_) hQ1
     apply BitVec.eq_of_toNat_eq; bv_omega)
  | (change $Q (BitVec.setWidth 32 _, ()) _
     wnf at *
     have hfl0 : ($h).arena_len.toNat - ($t).toNat = 0 := by omega
     have hQ1 := $hQ
     have hsk := $hskip_eq
     rw [hsk, hfl0, arenaSkipShrk, Nat.min_eq_right (by omega)] at hQ1
     refine Eq.mp (congrArg (fun x : BitVec 32 => $Q (x, ()) $mL) ?_) hQ1
     apply BitVec.eq_of_toNat_eq
     rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; congr 1; omega)))

local macro "prove_an_canon" : tactic => `(tactic| (
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨h, ar, R, ⟨hle, hcap, hcap_lt⟩, hm, hQ⟩
  sym =>
    fsteps
    all_goals try (ftactic =>
      change Q (BitVec.setWidth 32 h.arena_len, ()) m
      wnf at *
      have hnxt : arenaNextOff ar h.arena_len.toNat cref.toNat = h.arena_len.toNat := by
        unfold arenaNextOff
        first
        | rw [ite_eq_left (by omega)]
        | (have hcr2 : cref.toNat + 2 < ar.length := by omega
           rw [ite_eq_right (by omega),
             ite_eq_left (by rw [List.getElem?_eq_getElem hcr2, Option.getD_some]; omega)])
      rw [hnxt] at hQ
      simpa [BitVec.setWidth_eq, BitVec.ofNat_toNat] using hQ)
    all_goals try (ftactic =>
      change Q (BitVec.setWidth 32 (_ + _), ()) m
      wnf at *
      have hcr2 : cref.toNat + 2 < ar.length := by omega
      have hcr0 : cref.toNat < ar.length := by omega
      have hshrk : (ar[cref.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
        rw [List.getElem?_eq_getElem hcr0, Option.getD_some]
        first | assumption | (symm; assumption)
      have hnxt : arenaNextOff ar h.arena_len.toNat cref.toNat =
          cref.toNat + 3 + ar[cref.toNat + 2].toNat := by
        unfold arenaNextOff
        rw [ite_eq_right (by omega),
          ite_eq_right (by rw [List.getElem?_eq_getElem hcr2, Option.getD_some]; omega),
          ite_eq_right (by simpa using hshrk)]
        rw [List.getElem?_eq_getElem hcr2, Option.getD_some]
      rw [hnxt] at hQ
      refine Eq.mp (congrArg (fun x : BitVec 32 => Q (x, ()) m) ?_) hQ
      apply BitVec.eq_of_toNat_eq; wnf; omega)
    all_goals (ftactic =>
        change wp _ _ _ (Expr.group _ _) _
        wnf at *
        have hcr2 : cref.toNat + 2 < ar.length := by omega
        have hsz_eq : (ar[cref.toNat + 2]?.getD 0#32).toNat = ar[cref.toNat + 2].toNat := by
          rw [List.getElem?_eq_getElem hcr2, Option.getD_some]
        have hshrk : (ar[cref.toNat]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          intro heq
          first
          | exact ‹ar[cref.toNat] &&& 8388608 ≠ 0› heq
          | exact ‹¬(ar[cref.toNat] &&& 8388608 = 0)› heq
          | exact ‹¬(0 = ar[cref.toNat] &&& 8388608)› heq.symm
        let p0 := cref.toNat + 3 + ar[cref.toNat + 2].toNat
        have hnxt0 := arenaNextOff_ge_skip (alen := h.arena_len.toNat) (by omega) p0
          (by simp [p0, hsz_eq]) (by omega) hshrk
        refine wp_loop_inv (ts := [i64])
          (fun (t, ()) mL =>
            p0 ≤ t.toNat ∧ t.toNat ≤ h.arena_len.toNat ∧
            arenaNextOff ar h.arena_len.toNat cref.toNat =
              arenaSkipShrk ar h.arena_len.toNat t.toNat (h.arena_len.toNat - t.toNat) ∧
            mL = m)
          (fun (t, ()) _ => h.arena_len.toNat - t.toNat) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              wnf at *
              refine ⟨by omega, by omega, ?_, rfl⟩
              exact hnxt0.trans (congr
                (congrArg (arenaSkipShrk ar h.arena_len.toNat) (by omega)) (by omega))
        · intro J (t, ()) mL ⟨hp0_le, ht_le, hskip_eq, hm_eq⟩ ih
          subst hm_eq; rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps
            all_goals try (ftactic =>
              change wp _ _ _ (Expr.load _ _ _) _
              wnf at *
              sym =>
                fsteps
                all_goals (ftactic => close_an_loop_goal Q h ar t hQ hskip_eq mL))
            all_goals (ftactic => close_an_loop_goal Q h ar t hQ hskip_eq mL))))

theorem bd_m1_wp (Γ : Env) :
    ∀ xs m Q X, bubbleDownSpec xs m Q X → Func.wp Γ bd_m1_body xs m Q X := by
  prove_bd_canon

theorem bd_m2_wp (Γ : Env) :
    ∀ xs m Q X, bubbleDownSpec xs m Q X → Func.wp Γ bd_m2_body xs m Q X := by
  prove_bd_canon

theorem bd_m3_wp (Γ : Env) :
    ∀ xs m Q X, bubbleDownSpec xs m Q X → Func.wp Γ bd_m3_body xs m Q X := by
  prove_bd_canon

theorem bd_m4_wp (Γ : Env) :
    ∀ xs m Q X, bubbleDownSpec xs m Q X → Func.wp Γ bd_m4_body xs m Q X := by
  prove_bd_canon

theorem bd_m5_wp (Γ : Env) :
    ∀ xs m Q X, bubbleDownSpec xs m Q X → Func.wp Γ bd_m5_body xs m Q X := by
  prove_bd_canon

theorem bd_all_wp (Γ : Env) :
    ∀ xs m Q X, bubbleDownSpec xs m Q X → Func.wp Γ bd_all_body xs m Q X := by
  prove_bd_canon

theorem an_m1_wp (Γ : Env) :
    ∀ a m Q X, arenaNextSpec a m Q X → Func.wp Γ an_m1_body a m Q X := by
  prove_an_canon

theorem an_m2_wp (Γ : Env) :
    ∀ a m Q X, arenaNextSpec a m Q X → Func.wp Γ an_m2_body a m Q X := by
  prove_an_canon

theorem an_m3_wp (Γ : Env) :
    ∀ a m Q X, arenaNextSpec a m Q X → Func.wp Γ an_m3_body a m Q X := by
  prove_an_canon

theorem an_m4_wp (Γ : Env) :
    ∀ a m Q X, arenaNextSpec a m Q X → Func.wp Γ an_m4_body a m Q X := by
  prove_an_canon

theorem an_m5_wp (Γ : Env) :
    ∀ a m Q X, arenaNextSpec a m Q X → Func.wp Γ an_m5_body a m Q X := by
  prove_an_canon

theorem an_all_wp (Γ : Env) :
    ∀ a m Q X, arenaNextSpec a m Q X → Func.wp Γ an_all_body a m Q X := by
  prove_an_canon


#assert_std3 bv64_setWidth32_shl1_toNat
#assert_std3 bv64_setWidth32_shl1_nat_toNat
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``bv64_setWidth32_mul2_toNat, ``two_pow_one_ofNat, ``bd_m1_wp, ``bd_m2_wp, ``bd_m3_wp,
  ``bd_m4_wp, ``bd_m5_wp, ``bd_all_wp, ``an_m1_wp, ``an_m2_wp, ``an_m3_wp, ``an_m4_wp,
  ``an_m5_wp, ``an_all_wp]

end FCCanonAddrMutations
