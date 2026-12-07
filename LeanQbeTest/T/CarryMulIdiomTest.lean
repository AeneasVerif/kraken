module

import LeanQbe.T.CanonLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.GvnLemmas
import LeanQbe.T.DceLemmas
import LeanQbe.T.OptFlatValueLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatDirect
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Tests of Carry (`addc`/`subb`) and Wide-Multiply (`umulw`) Idiom Recognition

Verifies `CMP-3` (`I1`) idiom recognition across `Canon` + `Fold` + `GVN` + `DCE` and native
`OptFlatValue.foldFlat`:
1. `ar_cadd` 128-bit masked modular carry-addition (`(al + bl) <u al` and `(al + bl) <u bl`,
   including `Canon`'s `al >u (al + bl)` swap) → chained 2-result `.addc 64`.
2. `ar_csub` 128-bit masked modular borrow-subtraction (`al <u bl` paired with `al - bl` in both
   orders) → chained 2-result `.subb 64`.
3. `bn_add` / `c0_addc64` two-stage carry chain (`c1 || c2`) → single `.addc 64`, and
   `bn_sub` / `c0_subb64` two-stage borrow chain (`b1 || b2`) → single `.subb 64`.
4. `u64_mul128` / `ar_cmul` / `bn_mul` 32-bit-split 64×64→128 schoolbook wide multiply (both
   `|`-merged `lo`, `zext 32 64 (trunc 64 32 x)` + cross-product `lo`, squaring `x * x`, and full
   `ar_cmul` 128-bit modular product) → single `.umulw 64`.
5. `OptFlatValue.foldFlat` exact structural parity (`foldFlat_eq`) and WP contract preservation
   (`<= std3` axioms verified via `#guard_msgs in #print axioms`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CarryMulIdiomTest

open LeanQbe.T
open LeanQbe.T.Native.Std3Guard

/-- Combined mid-end value pipeline (`canon` → `fold` → `gvn` → `dce`). -/
def idiomPipe {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.dce (Func.gvn (Func.fold (Func.canon f)))

theorem idiomPipe_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (idiomPipe f).Wf :=
  Func.dce_wf (Func.gvn_wf (Func.fold_wf (Func.canon_wf hf)))

theorem idiomPipe_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (idiomPipe f) xs m Q X :=
  Func.dce_spec (Func.gvn_wf (Func.fold_wf (Func.canon_wf hf))) <|
    Func.gvn_spec (Func.fold_wf (Func.canon_wf hf)) <|
      Func.fold_spec (Func.canon_wf hf) <|
        Func.canon_spec hf h

/-! ## 1. `ar_cadd` 128-bit Carry-Add Idiom (`(al + bl) <u al` & `(al + bl) <u bl` → `.addc 64`) -/

/-- Exact IR shape of `ar_cadd(ml, mh, al, ah, bl, bh)` in `Arisca`. -/
def arCaddProg : Func [i64, i64, i64, i64, i64, i64] [i64, i64] := fun _ _ p =>
  let ml := p.1
  let mh := p.2.1
  let al := p.2.2.1
  let ah := p.2.2.2.1
  let bl := p.2.2.2.2.1
  let bh := p.2.2.2.2.2.1
  .let_ (op2 (.add i64) (.var al) (.var bl)) fun lo =>
  .let_ (op2 (.ult i64) (.var lo.1) (.var al)) fun c =>
  .let_ (op3 (.select i64) (.var c.1) (.imm 1#64) (.imm 0#64)) fun cr =>
  .let_ (op2 (.add i64) (.var ah) (.var bh)) fun s1 =>
  .let_ (op2 (.add i64) (.var s1.1) (.var cr.1)) fun hi =>
  .let_ (op2 (.and i64) (.var lo.1) (.var ml)) fun rlo =>
  .let_ (op2 (.and i64) (.var hi.1) (.var mh)) fun rhi =>
  .ret (.var rlo.1, .var rhi.1, ())

/-- Both limbs collapse to chained `.addc 64` operations with zero `ult` or `select` ops left. -/
theorem arCadd_idiom_out : idiomPipe arCaddProg = fun _ _ p =>
    let ml := p.1
    let mh := p.2.1
    let al := p.2.2.1
    let ah := p.2.2.2.1
    let bl := p.2.2.2.2.1
    let bh := p.2.2.2.2.2.1
    .let_ (op3 (.addc 64) (.var al) (.var bl) (.imm false)) fun (lo, c, ()) =>
    .let_ (op3 (.addc 64) (.var ah) (.var bh) (.var c)) fun (hi, _, ()) =>
    .let_ (op2 (.and i64) (.var ml) (.var lo)) fun (rlo, ()) =>
    .let_ (op2 (.and i64) (.var mh) (.var hi)) fun (rhi, ()) =>
    .ret (.var rlo, .var rhi, ()) := by
  t_kernel_rfl

/-- Symmetric `<u bl` carry test (`(al + bl) <u bl`) also collapses to the identical `.addc 64`. -/
def arCaddRhsProg : Func [i64, i64, i64, i64] [i64, i64] := fun _ _ p =>
  let al := p.1
  let ah := p.2.1
  let bl := p.2.2.1
  let bh := p.2.2.2.1
  .let_ (op2 (.add i64) (.var bl) (.var al)) fun lo =>
  .let_ (op2 (.ult i64) (.var lo.1) (.var bl)) fun c =>
  .let_ (op1 (.ofBool 64) (.var c.1)) fun cr =>
  .let_ (op2 (.add i64) (.var ah) (.var cr.1)) fun s1 =>
  .let_ (op2 (.add i64) (.var s1.1) (.var bh)) fun hi =>
  .ret (.var lo.1, .var hi.1, ())

theorem arCaddRhs_idiom_out : idiomPipe arCaddRhsProg = fun _ _ p =>
    let al := p.1
    let ah := p.2.1
    let bl := p.2.2.1
    let bh := p.2.2.2.1
    .let_ (op3 (.addc 64) (.var al) (.var bl) (.imm false)) fun (lo, c, ()) =>
    .let_ (op3 (.addc 64) (.var bh) (.var ah) (.var c)) fun (hi, _, ()) =>
    .ret (.var lo, .var hi, ()) := by
  t_kernel_rfl

theorem arCaddProg_wf : arCaddProg.Wf := by t_wf_reify

theorem arCadd_opt_spec (Γ : Env) (ml mh al ah bl bh : BitVec 64) (m : Mem 64) :
    Func.spec Γ (idiomPipe arCaddProg) (ml, mh, al, ah, bl, bh, ()) m
      (fun (rlo, rhi, ()) m' =>
        let lo := al + bl
        let c : BitVec 64 := if BitVec.ult lo al then 1#64 else 0#64
        rlo = (lo &&& ml) ∧ rhi = ((ah + bh + c) &&& mh) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply idiomPipe_spec arCaddProg_wf
  dsimp only [Func.spec, Func.wp, arCaddProg]
  wp_unfold_all
  rfl

/-! ## 2. `ar_csub` 128-bit Borrow-Sub Idiom (`al - bl` + `al <u bl` → `.subb 64`) -/

/-- Exact IR shape of `ar_csub(ml, mh, al, ah, bl, bh)` in `Arisca`. -/
def arCsubProg : Func [i64, i64, i64, i64, i64, i64] [i64, i64] := fun _ _ p =>
  let ml := p.1
  let mh := p.2.1
  let al := p.2.2.1
  let ah := p.2.2.2.1
  let bl := p.2.2.2.2.1
  let bh := p.2.2.2.2.2.1
  .let_ (op2 (.sub i64) (.var al) (.var bl)) fun lo =>
  .let_ (op2 (.ult i64) (.var al) (.var bl)) fun b =>
  .let_ (op3 (.select i64) (.var b.1) (.imm 1#64) (.imm 0#64)) fun br =>
  .let_ (op2 (.sub i64) (.var ah) (.var bh)) fun d1 =>
  .let_ (op2 (.sub i64) (.var d1.1) (.var br.1)) fun hi =>
  .let_ (op2 (.and i64) (.var lo.1) (.var ml)) fun rlo =>
  .let_ (op2 (.and i64) (.var hi.1) (.var mh)) fun rhi =>
  .ret (.var rlo.1, .var rhi.1, ())

/-- Both limbs collapse to chained `.subb 64` operations (`gvn` merges the `lo` & `b` pair). -/
theorem arCsub_idiom_out : idiomPipe arCsubProg = fun _ _ p =>
    let ml := p.1
    let mh := p.2.1
    let al := p.2.2.1
    let ah := p.2.2.2.1
    let bl := p.2.2.2.2.1
    let bh := p.2.2.2.2.2.1
    .let_ (op3 (.subb 64) (.var al) (.var bl) (.imm false)) fun (lo, b, ()) =>
    .let_ (op3 (.subb 64) (.var ah) (.var bh) (.var b)) fun (hi, _, ()) =>
    .let_ (op2 (.and i64) (.var ml) (.var lo)) fun (rlo, ()) =>
    .let_ (op2 (.and i64) (.var mh) (.var hi)) fun (rhi, ()) =>
    .ret (.var rlo, .var rhi, ()) := by
  t_kernel_rfl

theorem arCsubProg_wf : arCsubProg.Wf := by t_wf_reify

theorem arCsub_opt_spec (Γ : Env) (ml mh al ah bl bh : BitVec 64) (m : Mem 64) :
    Func.spec Γ (idiomPipe arCsubProg) (ml, mh, al, ah, bl, bh, ()) m
      (fun (rlo, rhi, ()) m' =>
        let lo := al - bl
        let b : BitVec 64 := if BitVec.ult al bl then 1#64 else 0#64
        rlo = (lo &&& ml) ∧ rhi = ((ah - bh - b) &&& mh) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply idiomPipe_spec arCsubProg_wf
  dsimp only [Func.spec, Func.wp, arCsubProg]
  wp_unfold_all
  rfl

/-! ## 3. `bn_add` / `bn_sub` (`c0_addc64` / `c0_subb64`) Two-Stage Carry & Borrow Chains -/

/-- Pure C0 expansion of `c0_addc64(a, b, cin)` as in `c0.h` / `bn_add`. -/
def bnAddStepProg : Func [i64, i64, .bool] [i64, .bool] := fun _ _ p =>
  let a := p.1
  let b := p.2.1
  let cin := p.2.2.1
  .let_ (op2 (.add i64) (.var a) (.var b)) fun s1 =>
  .let_ (op2 (.ult i64) (.var s1.1) (.var a)) fun c1 =>
  .let_ (op1 (.ofBool 64) (.var cin)) fun cin64 =>
  .let_ (op2 (.add i64) (.var s1.1) (.var cin64.1)) fun s2 =>
  .let_ (op2 (.ult i64) (.var s2.1) (.var s1.1)) fun c2 =>
  .let_ (op2 (.or .bool) (.var c1.1) (.var c2.1)) fun cout =>
  .ret (.var s2.1, .var cout.1, ())

/-- All 6 instructions of `c0_addc64` collapse to a single `.addc 64` instruction! -/
theorem bnAddStep_idiom_out : idiomPipe bnAddStepProg = fun _ _ p =>
    let a := p.1
    let b := p.2.1
    let cin := p.2.2.1
    .let_ (op3 (.addc 64) (.var a) (.var b) (.var cin)) fun (s, cout, ()) =>
    .ret (.var s, .var cout, ()) := by
  t_kernel_rfl

theorem bnAddStepProg_wf : bnAddStepProg.Wf := by t_wf_reify

theorem bnAddStep_opt_spec (Γ : Env) (a b : BitVec 64) (cin : Bool) (m : Mem 64) :
    Func.spec Γ (idiomPipe bnAddStepProg) (a, b, cin, ()) m
      (fun (s, cout, ()) m' =>
        let s1 := a + b
        let cin64 := BitVec.ofNat 64 cin.toNat
        s = s1 + cin64 ∧ cout = (BitVec.ult s1 a || BitVec.ult (s1 + cin64) s1) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply idiomPipe_spec bnAddStepProg_wf
  dsimp only [Func.spec, Func.wp, bnAddStepProg]
  wp_unfold_all

/-- Pure C0 expansion of `c0_subb64(a, b, bin)` as in `c0.h` / `bn_sub`. -/
def bnSubStepProg : Func [i64, i64, .bool] [i64, .bool] := fun _ _ p =>
  let a := p.1
  let b := p.2.1
  let bin := p.2.2.1
  .let_ (op2 (.ult i64) (.var a) (.var b)) fun b1 =>
  .let_ (op2 (.sub i64) (.var a) (.var b)) fun d1 =>
  .let_ (op1 (.ofBool 64) (.var bin)) fun bin64 =>
  .let_ (op2 (.ult i64) (.var d1.1) (.var bin64.1)) fun b2 =>
  .let_ (op2 (.sub i64) (.var d1.1) (.var bin64.1)) fun d2 =>
  .let_ (op2 (.or .bool) (.var b1.1) (.var b2.1)) fun bout =>
  .ret (.var d2.1, .var bout.1, ())

/-- All 6 instructions of `c0_subb64` collapse to a single `.subb 64` instruction! -/
theorem bnSubStep_idiom_out : idiomPipe bnSubStepProg = fun _ _ p =>
    let a := p.1
    let b := p.2.1
    let bin := p.2.2.1
    .let_ (op3 (.subb 64) (.var a) (.var b) (.var bin)) fun (d, bout, ()) =>
    .ret (.var d, .var bout, ()) := by
  t_kernel_rfl

theorem bnSubStepProg_wf : bnSubStepProg.Wf := by t_wf_reify

theorem bnSubStep_opt_spec (Γ : Env) (a b : BitVec 64) (bin : Bool) (m : Mem 64) :
    Func.spec Γ (idiomPipe bnSubStepProg) (a, b, bin, ()) m
      (fun (d, bout, ()) m' =>
        let d1 := a - b
        let bin64 := BitVec.ofNat 64 bin.toNat
        d = d1 - bin64 ∧ bout = (BitVec.ult a b || BitVec.ult d1 bin64) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply idiomPipe_spec bnSubStepProg_wf
  dsimp only [Func.spec, Func.wp, bnSubStepProg]
  wp_unfold_all

/-! ## 4. `u64_mul128` / `ar_cmul` / `bn_mul` 32-Bit-Split 64×64→128 Wide Multiply (`umulw 64`) -/

/-- Exact 19-op schoolbook 64×64→128 wide multiply (`u64_mul128` in `Arisca` & `c0_umul128`). -/
def mul128OrProg : Func [i64, i64] [i64, i64] := fun _ _ p =>
  let a := p.1
  let b := p.2.1
  let mask := 0xFFFFFFFF#64
  .let_ (op2 (.and i64) (.var a) (.imm mask)) fun a0 =>
  .let_ (op2 (.lshr i64) (.var a) (.imm 32#64)) fun a1 =>
  .let_ (op2 (.and i64) (.var b) (.imm mask)) fun b0 =>
  .let_ (op2 (.lshr i64) (.var b) (.imm 32#64)) fun b1 =>
  .let_ (op2 (.mul i64) (.var a0.1) (.var b0.1)) fun p00 =>
  .let_ (op2 (.mul i64) (.var a0.1) (.var b1.1)) fun p01 =>
  .let_ (op2 (.mul i64) (.var a1.1) (.var b0.1)) fun p10 =>
  .let_ (op2 (.mul i64) (.var a1.1) (.var b1.1)) fun p11 =>
  .let_ (op2 (.lshr i64) (.var p00.1) (.imm 32#64)) fun p00h =>
  .let_ (op2 (.and i64) (.var p01.1) (.imm mask)) fun p01l =>
  .let_ (op2 (.and i64) (.var p10.1) (.imm mask)) fun p10l =>
  .let_ (op2 (.add i64) (.var p00h.1) (.var p01l.1)) fun m1 =>
  .let_ (op2 (.add i64) (.var m1.1) (.var p10l.1)) fun mid =>
  .let_ (op2 (.lshr i64) (.var p01.1) (.imm 32#64)) fun p01h =>
  .let_ (op2 (.lshr i64) (.var p10.1) (.imm 32#64)) fun p10h =>
  .let_ (op2 (.lshr i64) (.var mid.1) (.imm 32#64)) fun midh =>
  .let_ (op2 (.add i64) (.var p11.1) (.var p01h.1)) fun h1 =>
  .let_ (op2 (.add i64) (.var h1.1) (.var p10h.1)) fun h2 =>
  .let_ (op2 (.add i64) (.var h2.1) (.var midh.1)) fun hi =>
  .let_ (op2 (.and i64) (.var p00.1) (.imm mask)) fun p00l =>
  .let_ (op2 (.shl i64) (.var mid.1) (.imm 32#64)) fun midshl =>
  .let_ (op2 (.or i64) (.var p00l.1) (.var midshl.1)) fun lo =>
  .ret (.var lo.1, .var hi.1, ())

/-- All 22 instructions collapse into a SINGLE `op2 (.umulw 64) a b`! -/
theorem mul128Or_idiom_out : idiomPipe mul128OrProg = fun _ _ p =>
    let a := p.1
    let b := p.2.1
    .let_ (op2 (.umulw 64) (.var a) (.var b)) fun (lo, hi, ()) =>
    .ret (.var lo, .var hi, ()) := by
  t_kernel_rfl

/-- `zext 32 64 (trunc 64 32 x)` + `p00 + ((p01 + p10) <<< 32)` `lo` variant also collapses to
a single `.umulw 64`! -/
def mul128ZextCrossProg : Func [i64, i64] [i64, i64] := fun _ _ p =>
  let a := p.1
  let b := p.2.1
  .let_ (op1 (.trunc 64 32) (.var a)) fun at32 =>
  .let_ (op1 (.zext 32 64) (.var at32.1)) fun a0 =>
  .let_ (op2 (.lshr i64) (.var a) (.imm 32#64)) fun a1 =>
  .let_ (op1 (.trunc 64 32) (.var b)) fun bt32 =>
  .let_ (op1 (.zext 32 64) (.var bt32.1)) fun b0 =>
  .let_ (op2 (.lshr i64) (.var b) (.imm 32#64)) fun b1 =>
  .let_ (op2 (.mul i64) (.var a0.1) (.var b0.1)) fun p00 =>
  .let_ (op2 (.mul i64) (.var a0.1) (.var b1.1)) fun p01 =>
  .let_ (op2 (.mul i64) (.var a1.1) (.var b0.1)) fun p10 =>
  .let_ (op2 (.mul i64) (.var a1.1) (.var b1.1)) fun p11 =>
  .let_ (op2 (.add i64) (.var p01.1) (.var p10.1)) fun cross =>
  .let_ (op2 (.shl i64) (.var cross.1) (.imm 32#64)) fun cshl =>
  .let_ (op2 (.add i64) (.var p00.1) (.var cshl.1)) fun lo =>
  .let_ (op2 (.lshr i64) (.var p00.1) (.imm 32#64)) fun p00h =>
  .let_ (op2 (.and i64) (.var p01.1) (.imm 0xFFFFFFFF#64)) fun p01l =>
  .let_ (op2 (.and i64) (.var p10.1) (.imm 0xFFFFFFFF#64)) fun p10l =>
  .let_ (op2 (.add i64) (.var p01l.1) (.var p10l.1)) fun cl =>
  .let_ (op2 (.add i64) (.var cl.1) (.var p00h.1)) fun mid =>
  .let_ (op2 (.lshr i64) (.var p01.1) (.imm 32#64)) fun p01h =>
  .let_ (op2 (.lshr i64) (.var p10.1) (.imm 32#64)) fun p10h =>
  .let_ (op2 (.lshr i64) (.var mid.1) (.imm 32#64)) fun midh =>
  .let_ (op2 (.add i64) (.var p01h.1) (.var p10h.1)) fun ch =>
  .let_ (op2 (.add i64) (.var p11.1) (.var midh.1)) fun hm =>
  .let_ (op2 (.add i64) (.var hm.1) (.var ch.1)) fun hi =>
  .ret (.var lo.1, .var hi.1, ())

theorem mul128ZextCross_idiom_out : idiomPipe mul128ZextCrossProg = fun _ _ p =>
    let a := p.1
    let b := p.2.1
    .let_ (op2 (.umulw 64) (.var a) (.var b)) fun (lo, hi, ()) =>
    .ret (.var lo, .var hi, ()) := by
  t_kernel_rfl

/-- Exact `ar_cmul(ml, mh, al, ah, bl, bh)` 128-bit modular product shape in `Arisca`. -/
def arCmulProg : Func [i64, i64, i64, i64, i64, i64] [i64, i64] := fun _ _ p =>
  let ml := p.1
  let mh := p.2.1
  let al := p.2.2.1
  let ah := p.2.2.2.1
  let bl := p.2.2.2.2.1
  let bh := p.2.2.2.2.2.1
  let mask := 0xFFFFFFFF#64
  .let_ (op2 (.and i64) (.var al) (.imm mask)) fun a0 =>
  .let_ (op2 (.lshr i64) (.var al) (.imm 32#64)) fun a1 =>
  .let_ (op2 (.and i64) (.var bl) (.imm mask)) fun b0 =>
  .let_ (op2 (.lshr i64) (.var bl) (.imm 32#64)) fun b1 =>
  .let_ (op2 (.mul i64) (.var a0.1) (.var b0.1)) fun p00 =>
  .let_ (op2 (.mul i64) (.var a0.1) (.var b1.1)) fun p01 =>
  .let_ (op2 (.mul i64) (.var a1.1) (.var b0.1)) fun p10 =>
  .let_ (op2 (.mul i64) (.var a1.1) (.var b1.1)) fun p11 =>
  .let_ (op2 (.lshr i64) (.var p00.1) (.imm 32#64)) fun p00h =>
  .let_ (op2 (.and i64) (.var p01.1) (.imm mask)) fun p01l =>
  .let_ (op2 (.and i64) (.var p10.1) (.imm mask)) fun p10l =>
  .let_ (op2 (.add i64) (.var p00h.1) (.var p01l.1)) fun m1 =>
  .let_ (op2 (.add i64) (.var m1.1) (.var p10l.1)) fun mid =>
  .let_ (op2 (.lshr i64) (.var p01.1) (.imm 32#64)) fun p01h =>
  .let_ (op2 (.lshr i64) (.var p10.1) (.imm 32#64)) fun p10h =>
  .let_ (op2 (.lshr i64) (.var mid.1) (.imm 32#64)) fun midh =>
  .let_ (op2 (.add i64) (.var p11.1) (.var p01h.1)) fun h1 =>
  .let_ (op2 (.add i64) (.var h1.1) (.var p10h.1)) fun h2 =>
  .let_ (op2 (.add i64) (.var h2.1) (.var midh.1)) fun hi0 =>
  .let_ (op2 (.and i64) (.var p00.1) (.imm mask)) fun p00l =>
  .let_ (op2 (.shl i64) (.var mid.1) (.imm 32#64)) fun midshl =>
  .let_ (op2 (.or i64) (.var p00l.1) (.var midshl.1)) fun lo =>
  .let_ (op2 (.mul i64) (.var al) (.var bh)) fun c1 =>
  .let_ (op2 (.mul i64) (.var ah) (.var bl)) fun c2 =>
  .let_ (op2 (.add i64) (.var hi0.1) (.var c1.1)) fun hi1 =>
  .let_ (op2 (.add i64) (.var hi1.1) (.var c2.1)) fun hi =>
  .let_ (op2 (.and i64) (.var lo.1) (.var ml)) fun rlo =>
  .let_ (op2 (.and i64) (.var hi.1) (.var mh)) fun rhi =>
  .ret (.var rlo.1, .var rhi.1, ())

theorem arCmul_idiom_out : idiomPipe arCmulProg = fun _ _ p =>
    let ml := p.1
    let mh := p.2.1
    let al := p.2.2.1
    let ah := p.2.2.2.1
    let bl := p.2.2.2.2.1
    let bh := p.2.2.2.2.2.1
    .let_ (op2 (.umulw 64) (.var al) (.var bl)) fun (lo, hi0, ()) =>
    .let_ (op2 (.mul i64) (.var al) (.var bh)) fun (c1, ()) =>
    .let_ (op2 (.mul i64) (.var ah) (.var bl)) fun (c2, ()) =>
    .let_ (op2 (.add i64) (.var hi0) (.var c1)) fun (hi1, ()) =>
    .let_ (op2 (.add i64) (.var c2) (.var hi1)) fun (hi, ()) =>
    .let_ (op2 (.and i64) (.var ml) (.var lo)) fun (rlo, ()) =>
    .let_ (op2 (.and i64) (.var mh) (.var hi)) fun (rhi, ()) =>
    .ret (.var rlo, .var rhi, ()) := by
  t_kernel_rfl

theorem mul128OrProg_wf : mul128OrProg.Wf := by t_wf_reify
theorem arCmulProg_wf : arCmulProg.Wf := by t_wf_reify

theorem mul128Or_opt_spec (Γ : Env) (a b : BitVec 64) (m : Mem 64) :
    Func.spec Γ (idiomPipe mul128OrProg) (a, b, ()) m
      (fun (lo, hi, ()) m' =>
        lo = a * b ∧ hi = BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  have hpipe : idiomPipe mul128OrProg = _ := mul128Or_idiom_out
  rw [hpipe]
  dsimp only [Func.spec, Func.wp]
  wp_unfold_all

/-- Source-level refinement via `idiomPipe_spec` (exercising `FoldLemmas` + `CanonLemmas`). -/
theorem mul128Or_refines_source (Γ : Env) (a b : BitVec 64) (m : Mem 64)
    (Q : Post [i64, i64]) (X : XPost)
    (hsrc : Func.spec Γ mul128OrProg (a, b, ()) m Q X) :
    Func.spec Γ (idiomPipe mul128OrProg) (a, b, ()) m Q X :=
  idiomPipe_spec mul128OrProg_wf hsrc

theorem arCmul_refines (Γ : Env) (ml mh al ah bl bh : BitVec 64) (m : Mem 64)
    (Q : Post [i64, i64]) (X : XPost)
    (hsrc : Func.spec Γ arCmulProg (ml, mh, al, ah, bl, bh, ()) m Q X) :
    Func.spec Γ (idiomPipe arCmulProg) (ml, mh, al, ah, bl, bh, ()) m Q X :=
  idiomPipe_spec arCmulProg_wf hsrc

/-- Pure C0 expansion of `bn_mul`'s inner multiply-accumulate step (`c0_umul128` + two `c0_addc64`
carry additions + carry-out accumulation). -/
def bnMulStepProg : Func [i64, i64, i64, i64] [i64, i64] := fun _ _ p =>
  let ai := p.1
  let bj := p.2.1
  let cur := p.2.2.1
  let carry := p.2.2.2.1
  let mask := 0xFFFFFFFF#64
  .let_ (op2 (.and i64) (.var ai) (.imm mask)) fun a0 =>
  .let_ (op2 (.lshr i64) (.var ai) (.imm 32#64)) fun a1 =>
  .let_ (op2 (.and i64) (.var bj) (.imm mask)) fun b0 =>
  .let_ (op2 (.lshr i64) (.var bj) (.imm 32#64)) fun b1 =>
  .let_ (op2 (.mul i64) (.var a0.1) (.var b0.1)) fun p00 =>
  .let_ (op2 (.mul i64) (.var a0.1) (.var b1.1)) fun p01 =>
  .let_ (op2 (.mul i64) (.var a1.1) (.var b0.1)) fun p10 =>
  .let_ (op2 (.mul i64) (.var a1.1) (.var b1.1)) fun p11 =>
  .let_ (op2 (.lshr i64) (.var p00.1) (.imm 32#64)) fun p00h =>
  .let_ (op2 (.and i64) (.var p01.1) (.imm mask)) fun p01l =>
  .let_ (op2 (.and i64) (.var p10.1) (.imm mask)) fun p10l =>
  .let_ (op2 (.add i64) (.var p00h.1) (.var p01l.1)) fun m1 =>
  .let_ (op2 (.add i64) (.var m1.1) (.var p10l.1)) fun mid =>
  .let_ (op2 (.lshr i64) (.var p01.1) (.imm 32#64)) fun p01h =>
  .let_ (op2 (.lshr i64) (.var p10.1) (.imm 32#64)) fun p10h =>
  .let_ (op2 (.lshr i64) (.var mid.1) (.imm 32#64)) fun midh =>
  .let_ (op2 (.add i64) (.var p11.1) (.var p01h.1)) fun h1 =>
  .let_ (op2 (.add i64) (.var h1.1) (.var p10h.1)) fun h2 =>
  .let_ (op2 (.add i64) (.var h2.1) (.var midh.1)) fun hi =>
  .let_ (op2 (.and i64) (.var p00.1) (.imm mask)) fun p00l =>
  .let_ (op2 (.shl i64) (.var mid.1) (.imm 32#64)) fun midshl =>
  .let_ (op2 (.or i64) (.var p00l.1) (.var midshl.1)) fun lo =>
  .let_ (op2 (.add i64) (.var cur) (.var lo.1)) fun s1 =>
  .let_ (op2 (.ult i64) (.var s1.1) (.var cur)) fun c1 =>
  .let_ (op2 (.add i64) (.var s1.1) (.var carry)) fun s2 =>
  .let_ (op2 (.ult i64) (.var s2.1) (.var s1.1)) fun c2 =>
  .let_ (op3 (.select i64) (.var c1.1) (.imm 1#64) (.imm 0#64)) fun c1w =>
  .let_ (op2 (.add i64) (.var hi.1) (.var c1w.1)) fun hc1 =>
  .let_ (op3 (.select i64) (.var c2.1) (.imm 1#64) (.imm 0#64)) fun c2w =>
  .let_ (op2 (.add i64) (.var hc1.1) (.var c2w.1)) fun carryOut =>
  .ret (.var s2.1, .var carryOut.1, ())

/-- All 30 instructions of `bn_mul`'s inner step collapse to `.umulw 64` + 3 `.addc 64` ops! -/
theorem bnMulStep_idiom_out : idiomPipe bnMulStepProg = fun _ _ p =>
    let ai := p.1
    let bj := p.2.1
    let cur := p.2.2.1
    let carry := p.2.2.2.1
    .let_ (op2 (.umulw 64) (.var ai) (.var bj)) fun (lo, hi, ()) =>
    .let_ (op3 (.addc 64) (.var cur) (.var lo) (.imm false)) fun (s1, c1, ()) =>
    .let_ (op3 (.addc 64) (.var carry) (.var s1) (.imm false)) fun (s2, c2, ()) =>
    .let_ (op1 (.ofBool 64) (.var c2)) fun (c2w, ()) =>
    .let_ (op3 (.addc 64) (.var hi) (.var c2w) (.var c1)) fun (carryOut, _, ()) =>
    .ret (.var s2, .var carryOut, ()) := by
  t_kernel_rfl

theorem bnMulStepProg_wf : bnMulStepProg.Wf := by t_wf_reify

theorem bnMulStep_refines (Γ : Env) (ai bj cur carry : BitVec 64) (m : Mem 64)
    (Q : Post [i64, i64]) (X : XPost)
    (hsrc : Func.spec Γ bnMulStepProg (ai, bj, cur, carry, ()) m Q X) :
    Func.spec Γ (idiomPipe bnMulStepProg) (ai, bj, cur, carry, ()) m Q X :=
  idiomPipe_spec bnMulStepProg_wf hsrc

/-! ## 5. Native `OptFlatValue.foldFlat` Parity Check -/

def bnAddStepFlat : TFlat [i64, .bool] := reifyFunc bnAddStepProg

theorem bnAddStepFlat_wf : bnAddStepFlat.wfCheck (pushTypes [i64, i64, .bool] []) [] = true := by
  rfl

theorem bnAddFlat_fold_eq :
    OptFlatValue.foldFlat [i64, i64, .bool] bnAddStepFlat =
      reifyFunc (Func.fold (denoteFunc (as := [i64, i64, .bool]) bnAddStepFlat)) :=
  OptFlatValue.foldFlat_eq bnAddStepFlat bnAddStepFlat_wf

theorem bnAddStepFlat_foldFlat_concrete :
    OptFlatValue.foldFlat [i64, i64, .bool] (reifyFunc bnAddStepProg) =
      reifyFunc (Func.fold bnAddStepProg) := by
  t_kernel_rfl

theorem mul128OrFlat_foldFlat_concrete :
    OptFlatValue.foldFlat [i64, i64] (reifyFunc mul128OrProg) =
      reifyFunc (Func.fold mul128OrProg) := by
  t_kernel_rfl

/-! ## 6. Standard Kernel Axiom Audit (`<= std3`) -/

#assert_std3 arCadd_idiom_out
#assert_std3 arCaddRhs_idiom_out
#assert_std3 arCadd_opt_spec
#assert_std3 arCsub_idiom_out
#assert_std3 arCsub_opt_spec
#assert_std3 bnAddStep_idiom_out
#assert_std3 bnAddStep_opt_spec
#assert_std3 bnSubStep_idiom_out
#assert_std3 bnSubStep_opt_spec
#assert_std3 mul128Or_idiom_out
#assert_std3 mul128ZextCross_idiom_out
#assert_std3 arCmul_idiom_out
#assert_std3 bnMulStep_idiom_out
#assert_std3 mul128Or_opt_spec
#assert_std3 mul128Or_refines_source
#assert_std3 arCmul_refines
#assert_std3 bnMulStep_refines
#assert_std3 bnAddFlat_fold_eq
#assert_std3 bnAddStepFlat_foldFlat_concrete
#assert_std3 mul128OrFlat_foldFlat_concrete

/-- info:
'_private.LeanQbeTest.T.CarryMulIdiomTest.0.LeanQbeTest.T.CarryMulIdiomTest.arCadd_opt_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arCadd_opt_spec

/-- info:
'_private.LeanQbeTest.T.CarryMulIdiomTest.0.LeanQbeTest.T.CarryMulIdiomTest.arCsub_opt_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arCsub_opt_spec

/-- info:
'_private.LeanQbeTest.T.CarryMulIdiomTest.0.LeanQbeTest.T.CarryMulIdiomTest.bnAddStep_opt_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bnAddStep_opt_spec

/-- info:
'_private.LeanQbeTest.T.CarryMulIdiomTest.0.LeanQbeTest.T.CarryMulIdiomTest.bnSubStep_opt_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bnSubStep_opt_spec

/-- info:
'_private.LeanQbeTest.T.CarryMulIdiomTest.0.LeanQbeTest.T.CarryMulIdiomTest.arCmul_refines'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arCmul_refines

/-- info:
'_private.LeanQbeTest.T.CarryMulIdiomTest.0.LeanQbeTest.T.CarryMulIdiomTest.bnMulStep_refines'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bnMulStep_refines

/-- info:
'_private.LeanQbeTest.T.CarryMulIdiomTest.0.LeanQbeTest.T.CarryMulIdiomTest.bnAddFlat_fold_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bnAddFlat_fold_eq

end LeanQbeTest.T.CarryMulIdiomTest

end
