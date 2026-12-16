/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Switch
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Arisca.Src.Header
import Lean.Elab.Command
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Readiness R2 (`P0-02`) Stress & Verification Suite (`C0RecordBytesSwitchScaleTest`)

End-to-end verification of:
1. `c0_record_bytes!` fixed-size arrays (`1D`, `2D`, arrays of structs, trailing `T arr[]`,
   real `FullM6Hdr` `3,456 B` with `u64 used_0[128]` and `ArCtx` `776 B`):
   - Constant-index `sym => fsteps` loads & stores via `@[fc_bytes]`
   - Dynamic-index `i < n` framing & repacking via `bytes_c0Arr_i64_eq_array64`
2. `c0_record_bytes!` unions (top-level `union`, Kissat `watch` union-of-bitfields, struct/array
   union arms, and inline anonymous `union` fields):
   - Full-width and sub-width `sym => fsteps` loads/stores + `[simp, grind =]` overlay laws
3. `c0_record_bytes!` packed bitfields (`ClauseHdr`, `: 0` alignment, `MixedBfByte` sub-unit
   trimming with adjacent `u8` field):
   - `sym => fsteps` read-modify-write + `c0Bf_extract_*` / `c0BfGet_c0BfSet_*` laws
4. `c0_record_bytes!` + `C0Stepper` `f64` (`double`) struct field loads and stores
5. `c0_switch_dispatch` over a 10-case OPT-12 `.ult`-bisected `switch` mutating a tagged union/
   bitfield record inside `sym =>`, plus `c0_decl_and_record_bytes!` `(wf := true)` options
6. Single-instance / explicit state-pointer enforcement (fail-closed rejection of mutable globals
   and function-local `static`/`extern` state) and `ProjectElab` balanced `fns_wf` scaling.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.C0RecordBytesSwitchScaleTest

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Fixed Arrays (`1D`, `2D`, Struct Arrays, Flexible Tail, `FullM6Hdr` & `ArCtx`) -/

c0_decl_and_record_bytes! (wf := true, prune_inline := true) arr_mod "
typedef struct {
  u32 lo;
  u32 hi;
} Pair32;

typedef struct {
  u32 count;
  u64 xs[4];
  Pair32 pairs[2];
  u32 mat[2][2];
  u32 flex[];
} ArrRec;

static inline u64 bump_val(u64 x) { return x + 7ULL; }

u64 arr_const_rw(u64 p_addr, u64 v) {
  ArrRec *p = (ArrRec *)p_addr;
  u64 old0 = p->xs[0];
  p->xs[2] = bump_val(v);
  return old0;
}

u64 arr_dyn_read(u64 p_addr, u32 idx) {
  ArrRec *p = (ArrRec *)p_addr;
  return p->xs[idx];
}

void arr_dyn_write(u64 p_addr, u32 idx, u64 v) {
  ArrRec *p = (ArrRec *)p_addr;
  p->xs[idx] = v;
}
"

-- `prune_inline := true` omitted `bump_val` from `arr_mod_fns`; `wf := true` emitted `*_wf`.
#guard arr_mod_fns.length == 3
example : Pair32.sizeof = 8 := rfl
example : ArrRec.sizeof = 72 := rfl

theorem arrRec_bij {s : ArrRec} : ArrRec.fromBytes (ArrRec.toBytes s) = s :=
  ArrRec.fromBytes_toBytes s

theorem arr_const_rw_wp (Γ : Env) (X : XPost) (p : BitVec 64) (v : BitVec 64)
    (s : ArrRec) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (s.At p) ⋆ R) m) :
    Func.wp Γ arr_const_rw_body (p, v, ()) m
      (fun r m' => r.1 = s.xs.get 0 ∧
        (Eq ({ s with xs := s.xs.set 2 (v + 7#64) }.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, arr_const_rw_body]
  sym =>
    fsteps
    framecalc

theorem arr_dyn_read_wp (Γ : Env) (X : XPost) (p : BitVec 64) (idx : BitVec 32)
    (hidx : idx.toNat < 4) (s : ArrRec) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (s.At p) ⋆ R) m) :
    Func.wp Γ arr_dyn_read_body (p, idx, ()) m
      (fun r m' => r.1 = s.xs.get idx.toNat ∧ (Eq (s.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, arr_dyn_read_body]
  have hlen : s.xs.toList.length = 4 := s.xs.length_toList
  have hcarve : (bytes (p + 8#64) (c0ArrToBytes (c0ScalarToBytes 8 64) s.xs) ⋆
      (bytes p ((ArrRec.toBytes s).take 8) ⋆
       bytes (p + 40#64) ((ArrRec.toBytes s).drop 40) ⋆ R)) m := by
    framecalc
  rw [bytes_c0Arr_i64_eq_array64 _ s.xs (by decide)] at hcarve
  set_option framecalc.normIdx true in
  sym =>
    fstep
    fstep
    fstep
    fstep
    fstep using hcarve
    fsteps
    tactic =>
      refine ⟨?_, hm⟩
      rw [C0Arr.get_eq_getElem s.xs hidx]

theorem arr_dyn_write_wp (Γ : Env) (X : XPost) (p : BitVec 64) (idx : BitVec 32)
    (v : BitVec 64) (hidx : idx.toNat < 4) (s : ArrRec) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (s.At p) ⋆ R) m) :
    Func.wp Γ arr_dyn_write_body (p, idx, v, ()) m
      (fun _ m' => (Eq ({ s with xs := s.xs.set idx.toNat v }.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, arr_dyn_write_body]
  have hlen : s.xs.toList.length = 4 := s.xs.length_toList
  have hcarve : (bytes (p + 8#64) (c0ArrToBytes (c0ScalarToBytes 8 64) s.xs) ⋆
      (bytes p ((ArrRec.toBytes s).take 8) ⋆
       bytes (p + 40#64) ((ArrRec.toBytes s).drop 40) ⋆ R)) m := by
    framecalc
  rw [bytes_c0Arr_i64_eq_array64 _ s.xs (by decide)] at hcarve
  clear hm
  set_option framecalc.normIdx true in
  sym =>
    fsteps
    tactic =>
      rename_i m1 pk pk_h hpk hm1
      subst pk_h
      have hset : array64 (p + 8#64) (s.xs.toList.set idx.toNat v) =
          bytes (p + 8#64) (c0ArrToBytes (c0ScalarToBytes 8 64) (s.xs.set idx.toNat v)) :=
        (bytes_c0Arr_i64_eq_array64 (p + 8#64) (s.xs.set idx.toNat v) (by decide)).symm
      rw [hset] at hm1
      rw [← ArrRec.set_xs_toBytes s (s.xs.set idx.toNat v)]
      framecalc

-- Real project scale headers with fixed arrays: Kissat `FullM6Hdr` (3,456B, `u64 used_0[128]`)
-- and Arisca `ArCtx` (776B, 90+ fields & pointer/scalar arrays).
c0_header_record_bytes! [FullM6Hdr] "kissat_internal.h"
c0_header_record_bytes! [ArCtx] "arisca_internal.h"

example : M6HdrExt.sizeof = 2304 := rfl
example : FullM6Hdr.sizeof = 3456 := rfl
example : ArCtx.sizeof = 776 := rfl

theorem full_m6_hdr_inj {a b : FullM6Hdr} (h : FullM6Hdr.toBytes a = FullM6Hdr.toBytes b) :
    a = b :=
  FullM6Hdr.toBytes_inj h

theorem ar_ctx_inj {a b : ArCtx} (h : ArCtx.toBytes a = ArCtx.toBytes b) : a = b :=
  ArCtx.toBytes_inj h

/-! ## 2. Unions (`watch` Union-of-Bitfields, Struct/Array Union Arms, Sub-Width Stores) -/

c0_decl_and_record_bytes! union_mod [WatchU, TaggedUnion, PairOverlay] "
typedef struct {
  u32 lo;
  u32 hi;
} Pair32;

typedef union {
  struct {
    u32 lit : 31;
    u32 binary : 1;
  } b;
  u32 raw;
} WatchU;

typedef struct {
  u32 tag;
  union {
    u64 full;
    u32 lo32;
  } u;
} TaggedUnion;

typedef union {
  Pair32 p;
  u64 word;
} PairOverlay;

u32 watch_is_bin_lit(u64 w_addr) {
  WatchU *w = (WatchU *)w_addr;
  if (w->b.binary) return w->b.lit;
  return w->raw;
}

void tagged_write_lo32(u64 p_addr, u32 v) {
  TaggedUnion *p = (TaggedUnion *)p_addr;
  p->u.lo32 = v;
}
"

example : WatchU.sizeof = 4 := rfl
example : TaggedUnion.sizeof = 16 := rfl
example : PairOverlay.sizeof = 8 := rfl

theorem watch_set_roundtrip (w : WatchU) (lit : BitVec 31) (bin : BitVec 1) :
    ((w.set_b_lit lit).set_b_binary bin).b_binary = bin ∧
    ((w.set_b_lit lit).set_b_binary bin).b_lit = lit := by
  simp [WatchU.b_binary, WatchU.b_lit, WatchU.set_b_binary, WatchU.set_b_lit]

theorem pair_overlay_roundtrip (u : PairOverlay) (p : Pair32) :
    (u.set_p p).p = p := by
  simp

theorem watch_is_bin_lit_wp (Γ : Env) (X : XPost) (wa : BitVec 64) (w : WatchU)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (w.At wa) ⋆ R) m) :
    Func.wp Γ watch_is_bin_lit_body (wa, ()) m
      (fun r m' =>
        r.1 = (if w.b_binary = 1#1 then w.b_lit.setWidth 32 else w.raw) ∧
        (Eq (w.At wa) ⋆ R) m') X := by
  dsimp only [Func.wp, watch_is_bin_lit_body]
  sym =>
    fsteps
    · tactic =>
        refine ⟨?_, by framecalc⟩
        have hshr := c0Bf_extract_shr (uBits := 32) (bitOff := 31) (w := 1)
          (by decide) (by decide) w._bytes
        have hc' : (w.b_binary).setWidth 32 ≠ 0#32 := by
          intro hz
          apply hc
          calc
            w._bytes >>> (31 : BitVec 32) &&& (1 : BitVec 32)
              = (w._bytes >>> BitVec.ofNat 32 31) &&& BitVec.ofNat 32 ((1 <<< 1) - 1) := rfl
            _ = (w.b_binary).setWidth 32 := hshr
            _ = 0 := hz
        have h1 : w.b_binary = 1#1 := by
          have hb : w.b_binary.toNat < 2 := w.b_binary.isLt
          have hne0 : w.b_binary.toNat ≠ 0 := by
            intro h0
            apply hc'
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_setWidth, h0]
          apply BitVec.eq_of_toNat_eq
          change w.b_binary.toNat = 1
          exact Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.pos_of_ne_zero hne0)
        simp only [h1, ↓reduceIte]
        simpa [WatchU.b_lit] using
          c0Bf_extract_zero (uBits := 32) (w := 31) (by decide) w._bytes
    · tactic =>
        refine ⟨?_, by framecalc⟩
        have hshr := c0Bf_extract_shr (uBits := 32) (bitOff := 31) (w := 1)
          (by decide) (by decide) w._bytes
        have h0 : w.b_binary ≠ 1#1 := by
          intro h1
          have hz : (w.b_binary).setWidth 32 = 0#32 := by
            calc
              (w.b_binary).setWidth 32
                = (w._bytes >>> BitVec.ofNat 32 31) &&& BitVec.ofNat 32 ((1 <<< 1) - 1) :=
                  hshr.symm
              _ = w._bytes >>> (31 : BitVec 32) &&& (1 : BitVec 32) := rfl
              _ = 0#32 := hc
          rw [h1] at hz
          cases hz
        simp only [h0, ↓reduceIte]
        rfl

theorem tagged_write_lo32_wp (Γ : Env) (X : XPost) (pa : BitVec 64) (v : BitVec 32)
    (s : TaggedUnion) (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At pa) ⋆ R) m) :
    Func.wp Γ tagged_write_lo32_body (pa, v, ()) m
      (fun _ m' => (Eq ((s.set_u_lo32 v).At pa) ⋆ R) m') X := by
  dsimp only [Func.wp, tagged_write_lo32_body]
  sym =>
    fsteps
    tactic =>
      dsimp only [TaggedUnion.set_u_lo32]
      framecalc

/-! ## 3. Packed Bitfields (`ClauseHdr`, `: 0` Alignment, Sub-Unit `MixedBfByte`) -/

c0_decl_and_record_bytes! bf_mod "
typedef struct {
  u32 redundant : 1;
  u32 keep : 1;
  u32 lbd : 6;
  u32 size : 24;
  u64 aux;
} ClauseHdr;

typedef struct {
  u32 a : 5;
  u8 tail_b;
  u32 : 0;
  u32 after_align;
} MixedBfByte;

u32 clause_get_lbd(u64 c_addr) {
  ClauseHdr *c = (ClauseHdr *)c_addr;
  return c->lbd;
}

void clause_set_keep(u64 c_addr) {
  ClauseHdr *c = (ClauseHdr *)c_addr;
  c->keep = 1u;
}
"

example : ClauseHdr.sizeof = 16 := rfl
example : MixedBfByte.sizeof = 8 := rfl

theorem mixed_bf_roundtrip (m0 : MixedBfByte) (a : BitVec 5) (b : BitVec 8) :
    ({ (m0.set_a a) with tail_b := b }).a = a ∧
    ({ (m0.set_a a) with tail_b := b }).tail_b = b := by
  simp [MixedBfByte.a, MixedBfByte.set_a]

theorem clause_disjoint_laws (c : ClauseHdr) (v : BitVec 6) :
    (c.set_lbd v).lbd = v ∧
    (c.set_lbd v).redundant = c.redundant ∧
    (c.set_lbd v).keep = c.keep ∧
    (c.set_lbd v).size = c.size := by
  simp [ClauseHdr.lbd, ClauseHdr.redundant, ClauseHdr.keep, ClauseHdr.size, ClauseHdr.set_lbd]

theorem clause_get_lbd_wp (Γ : Env) (X : XPost) (ca : BitVec 64) (c : ClauseHdr)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (c.At ca) ⋆ R) m) :
    Func.wp Γ clause_get_lbd_body (ca, ()) m
      (fun r m' => r.1 = c.lbd.setWidth 32 ∧ (Eq (c.At ca) ⋆ R) m') X := by
  dsimp only [Func.wp, clause_get_lbd_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨?_, by framecalc⟩
      simpa [ClauseHdr.lbd] using c0Bf_extract_shr (uBits := 32) (bitOff := 2) (w := 6)
        (by decide) (by decide) c._bf_0

theorem clause_set_keep_wp (Γ : Env) (X : XPost) (ca : BitVec 64) (c : ClauseHdr)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (c.At ca) ⋆ R) m) :
    Func.wp Γ clause_set_keep_body (ca, ()) m
      (fun _ m' => (Eq ((c.set_keep 1#1).At ca) ⋆ R) m') X := by
  dsimp only [Func.wp, clause_set_keep_body]
  sym =>
    fsteps
    tactic =>
      have hbf : (c._bf_0 &&& (4294967293 : BitVec 32)) ||| (2 : BitVec 32) =
          c0BfSet 1 1 c._bf_0 1#1 := by
        have hm1 : (4294967293 : BitVec 32) = ~~~((BitVec.allOnes 1).setWidth 32 <<< 1) := by
          decide
        have hm2 : (2 : BitVec 32) = (1#1).setWidth 32 <<< 1 := by decide
        rw [hm1, hm2]; rfl
      dsimp only [ClauseHdr.set_keep]
      rw [← hbf]
      framecalc

/-! ## 4. `f64` (`double`) Struct Fields + `C0Stepper` Load/Store -/

c0_decl_and_record_bytes! f64_mod "
typedef struct {
  u32 flags;
  f64 weight;
  f64 backup;
} FloatState;

void f64_copy_slot(u64 p_addr) {
  FloatState *p = (FloatState *)p_addr;
  f64 w = p->weight;
  p->backup = w;
}
"

example : FloatState.sizeof = 24 := rfl

theorem f64_copy_slot_wp (Γ : Env) (X : XPost) (pa : BitVec 64) (s : FloatState)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At pa) ⋆ R) m) :
    Func.wp Γ f64_copy_slot_body (pa, ()) m
      (fun _ m' => (Eq ({ s with backup := s.weight }.At pa) ⋆ R) m') X := by
  dsimp only [Func.wp, f64_copy_slot_body]
  sym =>
    fsteps
    framecalc

/-! ## 5. OPT-12 `.ult`-Bisected `switch` + Record Dispatch Stress Test (`c0_switch_dispatch`) -/

c0_decl_and_record_bytes! sw_rec_mod "
typedef struct {
  u32 op;
  u32 acc;
} SwCtx;

u32 dispatch_op10(u64 ctx_addr) {
  SwCtx *c = (SwCtx *)ctx_addr;
  u32 op = c->op;
  u32 a = c->acc;
  switch (op) {
    case 0:  return a + 1u;
    case 1:  return a + 2u;
    case 2:  return a + 3u;
    case 3:  return a + 4u;
    case 4:  return a + 5u;
    case 5:  return a + 6u;
    case 6:  return a + 7u;
    case 7:  return a + 8u;
    case 8:
    case 9:  return a + 100u;
    default: return a;
  }
}
"

def dispatchOp10Spec (op acc : BitVec 32) : BitVec 32 :=
  if op.toNat < 8 then acc + (op + 1#32)
  else if op = 8#32 ∨ op = 9#32 then acc + 100#32
  else acc

theorem dispatch_op10_wp (Γ : Env) (X : XPost) (ca : BitVec 64) (c : SwCtx)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (c.At ca) ⋆ R) m) :
    Func.wp Γ dispatch_op10_body (ca, ()) m
      (fun r m' => r.1 = dispatchOp10Spec c.op c.acc ∧ (Eq (c.At ca) ⋆ R) m') X := by
  dsimp only [Func.wp, dispatch_op10_body]
  sym =>
    fsteps_nogrp
    c0_switch_dispatch
    all_goals
      fsteps_nogrp
      tactic =>
        refine ⟨?_, by framecalc⟩
        first
        | (rcases hsw with hsw | hsw <;> rw [hsw] <;> rfl)
        | (rw [hsw]; rfl)
        | (have hge8 : ¬ (c.op.toNat < 8) :=
             Nat.not_lt.mpr (Nat.le_trans (by decide : 8 ≤ 10) hsw)
           have h8 : c.op ≠ 8#32 := by intro h; rw [h] at hsw; contradiction
           have h9 : c.op ≠ 9#32 := by intro h; rw [h] at hsw; contradiction
           simp [dispatchOp10Spec, hge8, h8, h9])

/-! ## 6. Single-Instance Global State Rejection & `ProjectElab` Multi-Fn Scaling -/

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

-- Top-level mutable/scalar globals and block-local `static`/`extern` state fail closed with
-- explicit state-pointer guidance.
#guard match parseC0 "static u32 g_cnt = 0; u32 f(void) { return g_cnt; }" with
  | .error e => strHas e "top-level global variable 'g_cnt' is unsupported in C0"
  | .ok _ => false

#guard match parseC0 "u64 g_ptr; u64 f(void) { return g_ptr; }" with
  | .error e => strHas e "top-level global variable 'g_ptr' is unsupported in C0"
  | .ok _ => false

#guard match parseC0 "u32 f(u32 x) { static u32 seen = 0; seen += x; return seen; }" with
  | .error e => strHas e "function-local 'static' variables are unsupported in C0"
  | .ok _ => false

#guard match parseC0 "u32 f(void) { extern u32 ext_v; return ext_v; }" with
  | .error e => strHas e "block-scoped 'extern' declarations are unsupported in C0"
  | .ok _ => false

section ProjectScaleSmoke

run_cmd do
  let src := "static inline u32 inl_helper(u32 x) { return x ^ 3u; }\n" ++
    "u32 sf0(u32 x) { return inl_helper(x) + 1u; }\n" ++
    "u32 sf1(u32 x) { return sf0(x) + 2u; }\n" ++
    "u32 sf2(u32 x) { return sf1(x) + 3u; }\n" ++
    "u32 sf3(u32 x) { return sf2(x) + 4u; }\n" ++
    "u32 sf4(u32 x) { return sf3(x) + 5u; }\n" ++
    "u32 sf5(u32 x) { return sf4(x) + 6u; }\n" ++
    "u32 sf6(u32 x) { return sf5(x) + 7u; }\n" ++
    "u32 sf7(u32 x) { return sf6(x) + 8u; }\n" ++
    "u32 sf8(u32 x) { return sf7(x) + 9u; }\n"
  elabProjectC0 `scale9 src (postlude := true) (pruneInline := true)

#guard fns.length == 9
theorem scale9_all_wf : ∀ f ∈ fns, f.Wf := fns_wf

end ProjectScaleSmoke

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show CoreM Unit from
  checkDeclsStd3
    [ ``arrRec_bij
    , ``arr_const_rw_wp
    , ``arr_dyn_read_wp
    , ``arr_dyn_write_wp
    , ``full_m6_hdr_inj
    , ``ar_ctx_inj
    , ``watch_set_roundtrip
    , ``pair_overlay_roundtrip
    , ``watch_is_bin_lit_wp
    , ``tagged_write_lo32_wp
    , ``mixed_bf_roundtrip
    , ``clause_disjoint_laws
    , ``clause_get_lbd_wp
    , ``clause_set_keep_wp
    , ``f64_copy_slot_wp
    , ``dispatch_op10_wp
    , ``scale9_all_wf
    ]

end

end LeanQbeTest.T.C0RecordBytesSwitchScaleTest
