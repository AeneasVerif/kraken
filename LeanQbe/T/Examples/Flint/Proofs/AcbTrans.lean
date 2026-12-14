/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Acb
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Proofs.AcbMath
public import LeanQbe.T.Examples.Flint.Proofs.AcbCore
public import LeanQbe.T.Examples.Flint.Proofs.AcbKit
public import LeanQbe.T.Examples.Flint.Proofs.AcbArith
public import LeanQbe.T.Examples.Flint.Proofs.AcbPolar
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for FLINT / Arb `acb` Transcendentals (`27`–`32`) (`AcbTrans.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `27`–`32` of `Flint/Src/Acb.lean` (re-exporting `AcbPolar` for `24`–`26`):
* `acb_exp`, `acb_log`, `acb_sin`, `acb_cos`, `acb_atan`, `acb_atanh`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.AcbArbDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 0. Non-NULL Scratch & Real-Fast-Path `arb_sin_cos` Helpers -/

private theorem acb_trans_repack_z_fail {mode : AcbUnMode} {s1 s2 sF : PoolState}
    {res z : BitVec 64} {vz : AcbVal} {Rz P : Mem 64 → Prop} {m : Mem 64}
    (he1 : s1.Extends sF) (he2 : s2.Extends sF)
    (hrepackZ : ∀ {st' : PoolState} {F : Mem 64 → Prop} {m' : Mem 64},
      (AcbAt st' z vz ⋆ Rz ⋆ F) m' → (AcbUnPre mode st' res z vz ⋆ F) m')
    (hm : (ArbAt s1 z vz.1 ⋆ ArbAt s2 (z + 40#64) vz.2 ⋆ Rz ⋆ P) m) :
    (AcbUnFail mode sF res z vz ⋆ P) m := by
  fsep_apply [
    ArbAt.mono (p := z) he1, ArbAt.mono (p := z + 40#64) he2, acbAt_pack (p := z), hrepackZ,
    acbUnPre_to_fail] at hm
  exact fperm% hm

private theorem scr_off_ne_zero {scr : BitVec 64} {cap k : Nat}
    (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64) (hk : k ≤ cap) :
    scr + BitVec.ofNat 64 k ≠ 0#64 := fun h0 => by
  have ht := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at ht
  change scr.toNat + k = 0 at ht
  omega

private theorem acb_un_prec_of_core {Γ : Env} {fn : Func [i64, i64, i64, i64] [i64]}
    {B : Nat} {P : CComplex → Prop} {f : CComplex → CComplex}
    (hcore : ∀ (mode : AcbUnMode) (ctx pool scr res z prec : BitVec 64) (cap : Nat)
      (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      prec.toNat ≤ B → mode.wf res z → st.Wf → cap < 2 ^ 58 → 0 < scr.toNat →
      scr.toNat + cap < 2 ^ 64 →
      (AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnPre mode st res z vz ⋆ R) m →
      (∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → (∀ w : CComplex, vz.contains w → P w → vr.contains (f w)) →
          (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnPost mode st' res z vz vr ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnFail mode st' res z vz ⋆ R) m' →
            Q (0#64, ()) m')) →
      Func.wp Γ fn (ctx, res, z, prec, ()) m Q X) :
    ∀ xs m Q X,
      (fun (c, r, z, p, ()) m Q X => p.toNat ≤ B ∧ acbUnaryFullSpec P f (c, r, z, p, ()) m Q X)
        xs m Q X →
      Func.wp Γ fn xs m Q X :=
  fun ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X ⟨hprec, hpre⟩ =>
    hpre.elim
      (fun ⟨pool, scr, cap, st, vz, R, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
        hcore .disj ctx pool scr res z prec cap st vz R m Q X hprec trivial hwf hcap hpos hfit
          (fperm% [AcbUnPre] hm) fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (fperm% [AcbUnPost, AcbUnRest] hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (fperm% [AcbUnFail, AcbUnRest] hm')⟩)
      (fun ⟨pool, scr, cap, st, vz, R, hrz, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
        hcore .inplace ctx pool scr res z prec cap st vz R m Q X hprec hrz hwf hcap hpos hfit
          (fperm% [AcbUnPre] hm) fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (fperm% [AcbUnPost, AcbUnRest] hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (fperm% [AcbUnFail, AcbUnRest] hm')⟩)

private theorem acb_un_nz_prec_of_core {Γ : Env} {fn : Func [i64, i64, i64, i64] [i64]}
    {B : Nat} {P : CComplex → Prop} {f : CComplex → CComplex}
    (hcore : ∀ (mode : AcbUnMode) (ctx pool scr res z prec : BitVec 64) (cap : Nat)
      (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      prec.toNat ≤ B → res ≠ 0#64 → mode.wf res z → st.Wf → cap < 2 ^ 58 → 0 < scr.toNat →
      scr.toNat + cap < 2 ^ 64 →
      (AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnPre mode st res z vz ⋆ R) m →
      (∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → (∀ w : CComplex, vz.contains w → P w → vr.contains (f w)) →
          (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnPost mode st' res z vz vr ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnFail mode st' res z vz ⋆ R) m' →
            Q (0#64, ()) m')) →
      Func.wp Γ fn (ctx, res, z, prec, ()) m Q X) :
    ∀ xs m Q X,
      (fun (c, r, z, p, ()) m Q X =>
        p.toNat ≤ B ∧ acbUnaryNzFullSpec P f (c, r, z, p, ()) m Q X) xs m Q X →
      Func.wp Γ fn xs m Q X :=
  fun ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X ⟨hprec, hpre⟩ =>
    hpre.elim
      (fun ⟨hresNz, pool, scr, cap, st, vz, R, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
        hcore .disj ctx pool scr res z prec cap st vz R m Q X hprec hresNz trivial hwf hcap hpos
          hfit (fperm% [AcbUnPre] hm) fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (fperm% [AcbUnPost, AcbUnRest] hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (fperm% [AcbUnFail, AcbUnRest] hm')⟩)
      (fun ⟨hresNz, pool, scr, cap, st, vz, R, hrz, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
        hcore .inplace ctx pool scr res z prec cap st vz R m Q X hprec hresNz hrz hwf hcap hpos
          hfit (fperm% [AcbUnPre] hm) fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (fperm% [AcbUnPost, AcbUnRest] hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (fperm% [AcbUnFail, AcbUnRest] hm')⟩)

private theorem wp_call_arbUn_real_mode_prec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {opName : Sym} {B : Nat} {P : CReal → Prop} {f : CReal → CReal} {mode : AcbUnMode}
    {ctx pool scr res z prec : BitVec 64} {cap : Nat} {st : PoolState} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOp : Γ.Has opName (show Spec [i64, i64, i64, i64] [i64] from
      fun (c, r, x, p, ()) m Q X =>
        p.toNat ≤ B ∧ AcbArbDeps.arbUnaryFullSpec P f (c, r, x, p, ()) m Q X))
    (hprec : prec.toNat ≤ B)
    (hwfM : mode.wf res z) (hwf : st.Wf) (hcap : cap < 2 ^ 58)
    (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnPre mode st res z vz ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (rc : BitVec 64) (st1 : PoolState) (vr1 : ArbVal) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st1.Wf → st.Extends st1 →
      (rc = 1#64 → (∀ a : CReal, vz.1.contains a → P a → vr1.contains (f a)) →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbAt st1 res vr1 ⋆ ArbSlot (res + 40#64) ⋆
          AcbUnRest mode st1 z vz ⋆ R) m1 → wp Γ Q X (k (1#64, ())) m1) ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ AcbUnFail mode st1 res z vz ⋆ R) m1 →
          wp Γ Q X (k (0#64, ())) m1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) opName
      (Arg.var ctx, Arg.var res, Arg.var z, Arg.var prec, ()) k) m := by
  cases mode with
  | disj =>
    dsimp only [AcbUnPre] at hm
    fsep_apply [acbSlot_unpack (p := res), acbAt_unpack (p := z)] at hm
    refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inl ⟨pool, scr, cap, st, vz.1,
      ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R,
      hwf, hcap, hpos, hfit, fperm% hm, fun rc st1 vr1 m1 hrc hwf1 hExt1 =>
      ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩⟩
    · fsep_apply [ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (fperm% [AcbUnRest] hm1)
    · fsep_apply [
        ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z), acbSlot_pack (p := res)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (fperm% [AcbUnFail, AcbUnRest] hm1)
  | inplace =>
    cases hwfM; dsimp only [AcbUnPre] at hm
    fsep_apply [acbAt_unpack (p := res)] at hm
    refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inr ⟨pool, scr, cap, st, vz.1, ArbAt st (res + 40#64) vz.2 ⋆ R, rfl,
      hwf, hcap, hpos, hfit, fperm% hm, fun rc st1 vr1 m1 hrc hwf1 hExt1 =>
      ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩⟩
    · fsep_apply [arbAt_to_slot_sep (p := (res + 40#64))] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (fperm% [AcbUnRest] hm1)
    · fsep_apply [arbAt_to_slot_sep (p := (res + 40#64)), acbSlot_pack (p := res)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (fperm% [AcbUnFail, AcbUnRest] hm1)

private theorem wp_call_arbSinOnly_mode {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mode : AcbUnMode} {ctx pool scr res z prec : BitVec 64} {cap : Nat} {st : PoolState}
    {vz : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hSinCos : Γ.Has "arb_sin_cos" AcbArbDeps.arbSinCosFullSpec)
    (hprec : prec.toNat ≤ 2 ^ 28)
    (hresNz : res ≠ 0#64) (hwfM : mode.wf res z) (hwf : st.Wf) (hcap : cap < 2 ^ 58)
    (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnPre mode st res z vz ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (rc : BitVec 64) (st1 : PoolState) (vr1 : ArbVal) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st1.Wf → st.Extends st1 →
      (rc = 1#64 → (∀ a : CReal, vz.1.contains a → vr1.contains (cSin a)) →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbAt st1 res vr1 ⋆ ArbSlot (res + 40#64) ⋆
          AcbUnRest mode st1 z vz ⋆ R) m1 → wp Γ Q X (k (1#64, ())) m1) ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ AcbUnFail mode st1 res z vz ⋆ R) m1 →
          wp Γ Q X (k (0#64, ())) m1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_sin_cos"
      (Arg.var ctx, Arg.var res, Arg.imm 0#64, Arg.var z, Arg.var prec, ()) k) m := by
  cases mode with
  | disj =>
    dsimp only [AcbUnPre] at hm
    fsep_apply [acbSlot_unpack (p := res), acbAt_unpack (p := z)] at hm
    refine wp_call_spec hSinCos ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inr (Or.inl ⟨pool, scr, cap, st, vz.1,
      ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R,
      hresNz, rfl, hwf, hcap, hpos, hfit, fperm% hm,
      fun rc st1 vr1 m1 hrc hwf1 hExt1 => ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩)⟩
    · fsep_apply [ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (fperm% [AcbUnRest] hm1)
    · fsep_apply [
        ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z), acbSlot_pack (p := res)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (fperm% [AcbUnFail, AcbUnRest] hm1)
  | inplace =>
    cases hwfM; dsimp only [AcbUnPre] at hm
    fsep_apply [acbAt_unpack (p := res)] at hm
    refine wp_call_spec hSinCos ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inr (Or.inr (Or.inl ⟨pool, scr, cap, st, vz.1,
      ArbAt st (res + 40#64) vz.2 ⋆ R,
      hresNz, rfl, rfl, hwf, hcap, hpos, hfit, fperm% hm,
      fun rc st1 vr1 m1 hrc hwf1 hExt1 => ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩))⟩
    · fsep_apply [arbAt_to_slot_sep (p := (res + 40#64))] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (fperm% [AcbUnRest] hm1)
    · fsep_apply [arbAt_to_slot_sep (p := (res + 40#64)), acbSlot_pack (p := res)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (fperm% [AcbUnFail, AcbUnRest] hm1)

private theorem wp_call_arbCosOnly_mode {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mode : AcbUnMode} {ctx pool scr res z prec : BitVec 64} {cap : Nat} {st : PoolState}
    {vz : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hSinCos : Γ.Has "arb_sin_cos" AcbArbDeps.arbSinCosFullSpec)
    (hprec : prec.toNat ≤ 2 ^ 28)
    (hresNz : res ≠ 0#64) (hwfM : mode.wf res z) (hwf : st.Wf) (hcap : cap < 2 ^ 58)
    (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnPre mode st res z vz ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (rc : BitVec 64) (st1 : PoolState) (vr1 : ArbVal) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st1.Wf → st.Extends st1 →
      (rc = 1#64 → (∀ a : CReal, vz.1.contains a → vr1.contains (cCos a)) →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbAt st1 res vr1 ⋆ ArbSlot (res + 40#64) ⋆
          AcbUnRest mode st1 z vz ⋆ R) m1 → wp Γ Q X (k (1#64, ())) m1) ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ AcbUnFail mode st1 res z vz ⋆ R) m1 →
          wp Γ Q X (k (0#64, ())) m1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_sin_cos"
      (Arg.var ctx, Arg.imm 0#64, Arg.var res, Arg.var z, Arg.var prec, ()) k) m := by
  cases mode with
  | disj =>
    dsimp only [AcbUnPre] at hm
    fsep_apply [acbSlot_unpack (p := res), acbAt_unpack (p := z)] at hm
    refine wp_call_spec hSinCos ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inr (Or.inr (Or.inr (Or.inl ⟨pool, scr, cap, st, vz.1,
      ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R,
      rfl, hresNz, hwf, hcap, hpos, hfit, fperm% hm,
      fun rc st1 vr1 m1 hrc hwf1 hExt1 => ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩)))⟩
    · fsep_apply [ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (fperm% [AcbUnRest] hm1)
    · fsep_apply [
        ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z), acbSlot_pack (p := res)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (fperm% [AcbUnFail, AcbUnRest] hm1)
  | inplace =>
    cases hwfM; dsimp only [AcbUnPre] at hm
    fsep_apply [acbAt_unpack (p := res)] at hm
    refine wp_call_spec hSinCos ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inr (Or.inr (Or.inr (Or.inr ⟨pool, scr, cap, st, vz.1,
      ArbAt st (res + 40#64) vz.2 ⋆ R,
      rfl, hresNz, rfl, hwf, hcap, hpos, hfit, fperm% hm,
      fun rc st1 vr1 m1 hrc hwf1 hExt1 => ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩)))⟩
    · fsep_apply [arbAt_to_slot_sep (p := (res + 40#64))] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (fperm% [AcbUnRest] hm1)
    · fsep_apply [arbAt_to_slot_sep (p := (res + 40#64)), acbSlot_pack (p := res)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (fperm% [AcbUnFail, AcbUnRest] hm1)

/-! ## 1. `acb_exp_wp` (Fn 27, Aliasing-Safe) -/

theorem acb_exp_wp (Γ : Env) (hT : RealTransLaws)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbExp : Γ.Has "arb_exp" AcbArbDeps.arbExpFullSpec)
    (hArbSinCos : Γ.Has "arb_sin_cos" AcbArbDeps.arbSinCosFullSpec)
    (hArbMul : Γ.Has "arb_mul" (arbBinaryDisjSpec (fun _ _ => True) (· * ·))) :
    ∀ xs m Q X, acbExpFullSpec xs m Q X → Func.wp Γ acb_exp.body xs m Q X := by
  refine acb_un_prec_of_core fun mode ctx pool scr res z prec cap st vz R m Q X
      hprec hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_exp, acb_exp_body]
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (fperm% hm)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · fsep_apply [acbUnPre_to_fail] at hm
    unfold AcbUnFail at hm
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      fperm% hm, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (fperm% [AcbUnPost] hm1)
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    refine wp_call_arbUn_real_mode_prec hArbExp (by omega) hwfM hwf hcap hpos hfit hm
      fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, fperm% hm1, fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      fsep_apply [acbAt_pack (p := res)] at hm2
      refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun w hw _ => ?_) (fperm% [AcbUnPost] hm2)
      rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
        cComplexExp_real_eq hT]
      exact ⟨hvr1 w.1 hw.1 trivial, arbVal_contains_zero_point⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
      · exact absurd rfl hbad
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (fperm% hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (fperm% hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (fperm% [AcbCtxPtrs] hmz)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht0 fun ea ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht1 fun sb ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht2 fun cb ok3 m3 h3T h3F ht3 => ?_
  refine wp_join0_same (ok3 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht3
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m3) (fperm% hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m3 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (fperm% hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (fperm% hp)⟩
  intro Jaf hJaf
  fbranch h1z h1nz
  · wp_unfold; exact hJaf (by cases ok3; rfl; exact absurd h1z (h1T (h2T (h3T rfl).1).1).2.2)
  fbranch h2z h2nz
  · wp_unfold; exact hJaf (by cases ok3; rfl; exact absurd h2z (h2T (h3T rfl).1).2.2)
  fbranch h3z h3nz
  · wp_unfold; exact hJaf (by cases ok3; rfl; exact absurd h3z (h3T rfl).2.2)
  have hok3T : ok3 = true := by
    cases h : ok3
    · exfalso
      rcases h3F h with h2 | h0; rotate_left; exact h3nz h0
      rcases h2F h2 with h1 | h0; rotate_left; exact h2nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
    · rfl
  obtain ⟨hok2T, rfl, _⟩ := h3T hok3T; obtain ⟨hok1T, rfl, _⟩ := h2T hok2T
  obtain ⟨_, h1eq, _⟩ := h1T hok1T
  obtain ⟨u3, h120Le, hu3Eq, hm3⟩ := ht3; have hu3 : u3 = 120 := hu3Eq hok3T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1eq
  subst hu3; rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h120Le
  have hm3c : (AcbCtxPtrs ctx pool st (scr + 120#64) (cap - 120) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
      ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆ Rz ⋆ R) m3 := by
    have hc := acb_carve3_arb (fperm% hm3)
    fsep_apply [acbAt_unpack (p := z)] at hc
    exact fperm% [AcbCtxPtrs] hc
  wp_unfold
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 120#64) (cap - 120) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
        AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore3_arb h120Le hcap (m := mF) (fperm% hmF)
    exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
      (fperm% hctx)⟩
  intro Jcf hJcf
  refine wp_call_spec hArbExp ?_; dsimp only [vals, Arg.val]
  refine ⟨bv64_toNat_add_le (k := 12) (by omega) (by decide),
    Or.inl ⟨pool, scr + 120#64, cap - 120, st, vz.1, _, hwf, hcapSub, hposSub, hfitSub,
      fperm% hm3c, fun _ st1 vea mA _ hwf1 hExt1 => ⟨fun h1 hea hmA => ?_, fun h0 hmA =>
        ?_⟩⟩⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    fsep_apply [ArbAt.mono (p := (z + 40#64)) hExt1] at hmA
    wp_unfold
    refine wp_call_spec hArbSinCos ?_; dsimp only [vals, Arg.val]
    refine ⟨bv64_toNat_add_le (k := 12) (by omega) (by decide),
      Or.inl ⟨pool, scr + 120#64, cap - 120, st1, vz.2, _,
        scr_off_ne_zero hpos hfit (by omega), scr_off_ne_zero hpos hfit (by omega),
        hwf1, hcapSub, hposSub, hfitSub, fperm% hmA,
        fun _ st2 vsb vcb mB _ hwf2 hExt2 => ⟨fun h2 hsc hmB => ?_, fun h0 hmB => ?_⟩⟩⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      fsep_apply [ArbAt.mono (p := z) hExt2, acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail] at hmB
      unfold AcbUnFail at hmB
      fsep_apply [acbSlot_unpack (p := res), ArbAt.mono (p := scr) hExt2] at hmB
      refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 120#64, cap - 120, st2, vea, vcb, _, hwf2, hcapSub, hposSub, hfitSub,
        fperm% hmB, fun _ st3 vr1 mC _ hwf3 hExt3 => ⟨fun h3 hvr1 hmC => ?_,
          fun h0 hmC => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        fsep_apply [ArbAt.mono (p := (scr + 40#64)) hExt3] at hmC
        wp_unfold
        refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 120#64, cap - 120, st3, vea, vsb, _, hwf3, hcapSub, hposSub, hfitSub,
          fperm% hmC, fun _ st4 vr2 mD _ hwf4 hExt4 => ⟨fun h4 hvr2 hmD => ?_,
            fun h0 hmD => ?_⟩⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          wp_unfold
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          fsep_apply [
            ArbAt.mono (p := res) hExt4, acbUnRest_mono (PoolState.Extends.trans hExt3 hExt4),
            acbAt_pack (p := res), * arbAt_to_slot_sep] at hmD
          obtain ⟨hok1, hok2, hctx⟩ :=
            acb_restore3_arb h120Le hcap (m := mD) (fperm% hmD)
          exact ⟨hok1, hok2, (hQ 1#64 st4 (vr1, vr2) _ (Or.inr rfl) hwf4 hExt04).1 rfl
            (fun w hw _ => ⟨hvr1 _ _ (hea w.1 hw.1 trivial) (hsc w.2 hw.2).2 trivial,
              hvr2 _ _ (hea w.1 hw.1 trivial) (hsc w.2 hw.2).1 trivial⟩)
            (fperm% [AcbUnPost] hctx)⟩
        · subst h0; fbranch _h hbad
          · wp_unfold
            fsep_apply [
              arbAt_to_slot_sep (p := res), acbUnRest_mono (PoolState.Extends.trans hExt3 hExt4),
              acbSlot_pack (p := res), * arbAt_to_slot_sep] at hmD
            exact hJcf mD ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4,
              fperm% [AcbUnFail] hmD⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          fsep_apply [acbUnRest_mono hExt3, acbSlot_pack (p := res), * arbAt_to_slot_sep] at hmC
          exact hJcf mC ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3,
            fperm% [AcbUnFail] hmC⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        fsep_apply [
          ArbAt.mono (p := z) hExt2, acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail,
          arbAt_to_slot_sep (p := scr)] at hmB
        exact hJcf mB ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, fperm% hmB⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      fsep_apply [
        ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail] at hmA
      exact hJcf mA ⟨st1, hwf1, hExt1, fperm% hmA⟩
    · exact absurd rfl hbad

/-! ## 2. `acb_log_wp` (Fn 28, Aliasing-Safe) -/

theorem acb_log_wp (Γ : Env) (hT : RealTransLaws)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbCz : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hAcbArg : Γ.Has "acb_arg" acbArgFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbPos : Γ.Has "arb_is_positive" AcbArbDeps.arbIsPositiveFullSpec)
    (hArbSqr : Γ.Has "arb_sqr" arbSqrSpec)
    (hArbAdd : Γ.Has "arb_add" (arbBinaryDisjSpec (fun _ _ => True) (· + ·)))
    (hArbLog : Γ.Has "arb_log" AcbArbDeps.arbLogFullSpec)
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiInplaceSpec)
    (hArbRnd : Γ.Has "arb_set_round" (arbUnaryDisjSpec (fun _ => True) id)) :
    ∀ xs m Q X, acbLogFullSpec xs m Q X → Func.wp Γ acb_log.body xs m Q X := by
  refine acb_un_prec_of_core fun mode ctx pool scr res z prec cap st vz R m Q X
      hprec hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_log, acb_log_body]
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    fsep_apply [acbUnPre_to_fail] at hm
    unfold AcbUnFail at hm
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      fperm% hm, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (fperm% [AcbUnPost] hm1)
  intro Jind hJind
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (fperm% hm)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only; fbranch _hf0 _hfNz; · wp_unfold; exact hJind trivial
  wp_unfold
  refine ⟨pool, acbCtxPtrs_load_pool (fperm% hm), ?_⟩
  refine wp_call_spec hAcbCz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆ region scr cap ⋆ Rz ⋆ R, hwf,
    fperm% [AcbCtxPtrs] hmz, fun _ _ _ => ?_⟩
  dsimp only; fbranch _hczNz _hczZ; · wp_unfold; exact hJind trivial
  -- Real positive fast path (`acb_is_real(z) && arb_is_positive(ctx->pool, &z->real)`)
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨scr, acbCtxPtrs_load_scr (fperm% hm), BitVec.ofNat 64 cap,
      acbCtxPtrs_load_cap (fperm% hm), ?_⟩
    have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
      (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
      (fperm% [AcbCtxPtrs] hmz)
    refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
      ht0 fun a2 ok1 m1 h1T h1F ht1 => ?_
    refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
      ht1 fun b2 ok2 m2 h2T h2F ht2 => ?_
    refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
      ht2 fun m2P ok3 m3 h3T h3F ht3 => ?_
    refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
      ht3 fun reP ok4 m4 h4T h4F ht4 => ?_
    refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
      ht4 fun imP ok5 m5 h5T h5F ht5 => ?_
    refine wp_join0_same (ok5 = false) ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
      obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht5
      obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m5) (fperm% hmF)
      have hp := acbUnPre_to_fail (hrepackZ
        (m' := storeMem (storeMem m5 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
        (fperm% hctx))
      exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
        (PoolState.Extends.refl st)).2 rfl (fperm% hp)⟩
    intro Jaf hJaf
    fbranch h1z h1nz
    · wp_unfold; exact hJaf
        (by cases ok5; rfl; exact absurd h1z (h1T (h2T (h3T (h4T (h5T rfl).1).1).1).1).2.2)
    fbranch h2z h2nz
    · wp_unfold; exact hJaf
        (by cases ok5; rfl; exact absurd h2z (h2T (h3T (h4T (h5T rfl).1).1).1).2.2)
    fbranch h3z h3nz
    · wp_unfold; exact hJaf (by cases ok5; rfl; exact absurd h3z (h3T (h4T (h5T rfl).1).1).2.2)
    fbranch h4z h4nz
    · wp_unfold; exact hJaf (by cases ok5; rfl; exact absurd h4z (h4T (h5T rfl).1).2.2)
    fbranch h5z h5nz
    · wp_unfold; exact hJaf (by cases ok5; rfl; exact absurd h5z (h5T rfl).2.2)
    have hok5T : ok5 = true := by
      cases h : ok5
      · exfalso
        rcases h5F h with h4 | h0; rotate_left; exact h5nz h0
        rcases h4F h4 with h3 | h0; rotate_left; exact h4nz h0
        rcases h3F h3 with h2 | h0; rotate_left; exact h3nz h0
        rcases h2F h2 with h1 | h0; rotate_left; exact h2nz h0
        rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
      · rfl
    obtain ⟨hok4T, rfl, _⟩ := h5T hok5T; obtain ⟨hok3T, rfl, _⟩ := h4T hok4T
    obtain ⟨hok2T, rfl, _⟩ := h3T hok3T; obtain ⟨hok1T, rfl, _⟩ := h2T hok2T
    obtain ⟨_, h1eq, _⟩ := h1T hok1T
    obtain ⟨u5, h200Le, hu5Eq, hm5⟩ := ht5; have hu5 : u5 = 200 := hu5Eq hok5T
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1eq
    subst hu5; rcases h1eq.symm with rfl
    obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h200Le
    have hm5c : (AcbCtxPtrs ctx pool st (scr + 200#64) (cap - 200) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
        ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆
        ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆ Rz ⋆ R) m5 := by
      have hc := acb_carve5_arb (fperm% hm5)
      fsep_apply [acbAt_unpack (p := z)] at hc
      exact fperm% [AcbCtxPtrs] hc
    wp_unfold
    refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
        (AcbCtxPtrs ctx pool stF (scr + 200#64) (cap - 200) ⋆
          ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
          ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆
          AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
    · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
      obtain ⟨hok1, hok2, hctx⟩ := acb_restore5_arb h200Le hcap (m := mF) (fperm% hmF)
      exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
        (fperm% hctx)⟩
    intro Jcf hJcf
    refine wp_call_spec hArbSqr ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 200#64, cap - 200, st, vz.1, _, hwf, hcapSub, hposSub, hfitSub,
      fperm% hm5c, fun _ st1 va2 mA _ hwf1 hExt1 => ⟨fun h1 ha2 hmA => ?_, fun h0 hmA =>
        ?_⟩⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      fsep_apply [ArbAt.mono (p := (z + 40#64)) hExt1] at hmA
      wp_unfold
      refine wp_call_spec hArbSqr ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 200#64, cap - 200, st1, vz.2, _, hwf1, hcapSub, hposSub, hfitSub,
        fperm% hmA, fun _ st2 vb2 mB _ hwf2 hExt2 => ⟨fun h2 hb2 hmB => ?_,
          fun h0 hmB => ?_⟩⟩
      · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt02 := PoolState.Extends.trans hExt1 hExt2
        fsep_apply [ArbAt.mono (p := scr) hExt2] at hmB
        refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 200#64, cap - 200, st2, va2, vb2, _, hwf2, hcapSub, hposSub, hfitSub,
          fperm% hmB, fun _ st3 vm2 mC _ hwf3 hExt3 => ⟨fun h3 hm2v hmC => ?_,
            fun h0 hmC => ?_⟩⟩
        · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt03 := PoolState.Extends.trans hExt02 hExt3
          refine wp_call_spec hArbLog ?_; dsimp only [vals, Arg.val]
          refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
            Or.inl ⟨pool, scr + 200#64, cap - 200, st3, vm2, _, hwf3, hcapSub, hposSub, hfitSub,
              fperm% hmC, fun _ st4 vre mD _ hwf4 hExt4 => ⟨fun h4 hre hmD => ?_,
                fun h0 hmD => ?_⟩⟩⟩
          · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt04 := PoolState.Extends.trans hExt03 hExt4
            fsep_apply [
              ArbAt.mono (p := z)
                (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)),
              ArbAt.mono (p := (z + 40#64)) (PoolState.Extends.trans hExt3 hExt4),
              acbAt_pack (p := z)] at hmD
            refine wp_call_spec hAcbArg ?_; dsimp only [vals, Arg.val]
            refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
              pool, scr + 200#64, cap - 200, st4, vz, _, hwf4, hcapSub, hposSub, hfitSub,
              fperm% hmD, fun _ st5 vim mE _ hwf5 hExt5 => ⟨fun h5 him hmE => ?_,
                fun h0 hmE => ?_⟩⟩
            · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
              have hExt05 := PoolState.Extends.trans hExt04 hExt5
              fsep_apply [ArbAt.mono (p := (scr + 120#64)) hExt5] at hmE
              wp_unfold
              refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
              refine ⟨st5, vre, _, rfl, hwf5, fperm% hmE, fun vre2 mF hre2 hmF => ?_⟩
              dsimp only
              fsep_apply [hrepackZ, acbUnPre_to_fail] at hmF
              unfold AcbUnFail at hmF
              fsep_apply [
                acbSlot_unpack (p := res), arbAt_to_slot_sep (p := scr),
                arbAt_to_slot_sep (p := scr + 40#64), arbAt_to_slot_sep (p := scr + 80#64)
              ] at hmF
              fjoin_vars (inv := fun ok mX => ∃ (stX : PoolState) (vr : AcbVal),
                  (ok = 0#64 ∨ ok = 1#64) ∧ stX.Wf ∧ st.Extends stX ∧
                  (ok = 1#64 → (∀ w : CComplex, vz.contains w → w ≠ (0,
                    0) → vr.contains (cComplexLog w)) ∧
                    (AcbCtxPtrs ctx pool stX (scr + 200#64) (cap - 200) ⋆
                      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
                      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆
                      AcbUnPost mode stX res z vz vr ⋆ R) mX) ∧
                  (ok = 0#64 →
                    (AcbCtxPtrs ctx pool stX (scr + 200#64) (cap - 200) ⋆
                      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
                      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆
                      AcbUnFail mode stX res z vz ⋆ R) mX))
              · rintro ⟨stX, vr, hok, hwfX, hExtX, h1X, h0X⟩; wp_unfold
                rcases hok with rfl | rfl
                · have hm0 := h0X rfl
                  obtain ⟨hok1, hok2, hctx⟩ :=
                    acb_restore5_arb h200Le hcap (m := mX) (fperm% hm0)
                  exact ⟨hok1, hok2, (hQ 0#64 stX vr _ (Or.inl rfl) hwfX hExtX).2 rfl
                    (fperm% hctx)⟩
                · obtain ⟨hvr, hmOk⟩ := h1X rfl
                  obtain ⟨hok1, hok2, hctx⟩ :=
                    acb_restore5_arb h200Le hcap (m := mX) (fperm% hmOk)
                  exact ⟨hok1, hok2, (hQ 1#64 stX vr _ (Or.inr rfl) hwfX hExtX).1 rfl hvr
                    (fperm% hctx)⟩
              · refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
                refine ⟨pool, scr + 200#64, cap - 200, st5, vre2, _, hwf5, hcapSub, hposSub,
                  hfitSub,
                  fperm% hmF, fun _ st6 vr1 mG _ hwf6 hExt6 => ⟨fun h6 hvr1 hmG => ?_,
                    fun h0 hmG => ?_⟩⟩
                · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
                  have hExt06 := PoolState.Extends.trans hExt05 hExt6
                  fsep_apply [ArbAt.mono (p := (scr + 160#64)) hExt6] at hmG
                  wp_unfold
                  refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, scr + 200#64, cap - 200, st6, vim, _, hwf6, hcapSub, hposSub,
                    hfitSub,
                    fperm% hmG, fun _ st7 vr2 mH _ hwf7 hExt7 => ⟨fun h7 hvr2 hmH =>
                      ?_, fun h0 hmH => ?_⟩⟩
                  · subst h7; fbranch hbad _h; · exact absurd hbad (by decide)
                    wp_unfold
                    have hExt07 := PoolState.Extends.trans hExt06 hExt7
                    fsep_apply [
                      ArbAt.mono (p := res) hExt7,
                      acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7), acbAt_pack (p := res),
                      * arbAt_to_slot_sep] at hmH
                    refine hJ 1#64 mH ⟨st7, (vr1, vr2), Or.inr rfl, hwf7, hExt07,
                      fun _ => ⟨fun w hw hwne => ?_, fperm% [AcbUnPost] hmH⟩,
                      fun h => absurd h (by decide)⟩
                    rw [cComplexLog_general_eq hT hwne]
                    have hm2w : vm2.contains (w.1 * w.1 + w.2 * w.2) :=
                      hm2v _ _ (ha2 w.1 hw.1 trivial) (hb2 w.2 hw.2 trivial) trivial
                    have hrew : vre2.contains
                        (CReal.ofRat (1 / 2) * cLog (w.1 * w.1 + w.2 * w.2)) := by
                      have := hre2 _ (hre _ hm2w (cComplex_normSq_pos hwne))
                      rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
                    exact ⟨hvr1 _ hrew trivial, hvr2 _ (him w hw) trivial⟩
                  · subst h0; fbranch _h hbad
                    · wp_unfold
                      fsep_apply [
                        arbAt_to_slot_sep (p := res),
                        acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7),
                        acbSlot_pack (p := res), * arbAt_to_slot_sep] at hmH
                      exact hJ 0#64 mH ⟨st7, (.indet, .indet), Or.inl rfl, hwf7,
                        PoolState.Extends.trans hExt06 hExt7, fun h => absurd h (by decide),
                        fun _ => fperm% [AcbUnFail] hmH⟩
                    · exact absurd rfl hbad
                · subst h0; fbranch _h hbad
                  · wp_unfold
                    fsep_apply [
                      acbUnRest_mono hExt6, acbSlot_pack (p := res), * arbAt_to_slot_sep] at hmG
                    exact hJ 0#64 mG ⟨st6, (.indet, .indet), Or.inl rfl, hwf6,
                      PoolState.Extends.trans hExt05 hExt6, fun h => absurd h (by decide),
                      fun _ => fperm% [AcbUnFail] hmG⟩
                  · exact absurd rfl hbad
            · subst h0; fbranch _h hbad
              · wp_unfold
                fsep_apply [hrepackZ, acbUnPre_to_fail, * arbAt_to_slot_sep] at hmE
                exact hJcf mE ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5,
                  fperm% hmE⟩
              · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              fsep_apply [
                ArbAt.mono (p := z)
                  (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)),
                ArbAt.mono (p := (z + 40#64)) (PoolState.Extends.trans hExt3 hExt4),
                acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail, * arbAt_to_slot_sep] at hmD
              exact hJcf mD ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4, fperm% hmD⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            fsep_apply [
              ArbAt.mono (p := z) (PoolState.Extends.trans hExt2 hExt3),
              ArbAt.mono (p := (z + 40#64)) hExt3, acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail,
              * arbAt_to_slot_sep] at hmC
            exact hJcf mC ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3, fperm% hmC⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          fsep_apply [
            ArbAt.mono (p := z) hExt2, acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail,
            arbAt_to_slot_sep (p := scr)] at hmB
          exact hJcf mB ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, fperm% hmB⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        fsep_apply [
          ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail
        ] at hmA
        exact hJcf mA ⟨st1, hwf1, hExt1, fperm% hmA⟩
      · exact absurd rfl hbad
  intro Jgen hJgen
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    wp_unfold
    refine ⟨pool, acbCtxPtrs_load_pool (fperm% hm), ?_⟩
    fsep_apply [acbAt_unpack (p := z)] at hmz
    refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.1, _, hwf, fperm% [AcbCtxPtrs] hmz, ?_⟩
    dsimp only
    fbranch hposNz _hposZ
    · have hreP : vz.1.isStrictlyPos = true := bool_true_of_ite64_ne_zero hposNz
      refine wp_call_arbUn_real_mode_prec hArbLog (by omega) hwfM hwf hcap hpos hfit hm
        fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
      · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
        wp_unfold
        refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, _, hwf1, fperm% hm1, fun m2 hm2 => ?_⟩
        dsimp only; wp_unfold
        fsep_apply [acbAt_pack (p := res)] at hm2
        refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
          (fun w hw _ => ?_) (fperm% [AcbUnPost] hm2)
        have hw1 := arbVal_pos_of_isStrictlyPos hreP hw.1
        rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
          cComplexLog_real_pos_eq hT hw1]
        exact ⟨hvr1 w.1 hw.1 hw1, arbVal_contains_zero_point⟩
      · subst h0; fbranch _h hbad
        · wp_unfold
          exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
        · exact absurd rfl hbad
    · wp_unfold; exact hJgen trivial
  · wp_unfold; exact hJgen trivial

/-! ## 3. `acb_sin_wp` & `acb_cos_wp` (Fns 29–30, Aliasing-Safe) -/

theorem acb_sin_wp (Γ : Env) (hT : RealTransLaws)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbSinCos : Γ.Has "arb_sin_cos" AcbArbDeps.arbSinCosFullSpec)
    (hArbExp : Γ.Has "arb_exp" AcbArbDeps.arbExpFullSpec)
    (hArbInv : Γ.Has "arb_inv" (arbUnaryDisjSpec (fun r => r ≠ 0) (fun r => 1 / r)))
    (hArbAdd : Γ.Has "arb_add" (arbBinaryDisjSpec (fun _ _ => True) (· + ·)))
    (hArbSub : Γ.Has "arb_sub" (arbBinaryDisjSpec (fun _ _ => True) (· - ·)))
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiInplaceSpec)
    (hArbMul : Γ.Has "arb_mul" (arbBinaryDisjSpec (fun _ _ => True) (· * ·))) :
    ∀ xs m Q X, acbSinFullSpec xs m Q X → Func.wp Γ acb_sin.body xs m Q X := by
  refine acb_un_nz_prec_of_core fun mode ctx pool scr res z prec cap st vz R m Q X
      hprec hresNz hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_sin, acb_sin_body]
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (fperm% hm)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · fsep_apply [acbUnPre_to_fail] at hm
    unfold AcbUnFail at hm
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      fperm% hm, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (fperm% [AcbUnPost] hm1)
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    refine wp_call_arbSinOnly_mode hArbSinCos (by omega) hresNz hwfM hwf hcap hpos hfit hm
      fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, fperm% hm1, fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      fsep_apply [acbAt_pack (p := res)] at hm2
      refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun w hw _ => ?_) (fperm% [AcbUnPost] hm2)
      rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
        cComplexSin_real_eq hT]
      exact ⟨hvr1 w.1 hw.1, arbVal_contains_zero_point⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
      · exact absurd rfl hbad
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (fperm% hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (fperm% hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (fperm% [AcbCtxPtrs] hmz)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht0 fun sa ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht1 fun ca ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht2 fun eb ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht3 fun emb ok4 m4 h4T h4F ht4 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht4 fun ch ok5 m5 h5T h5F ht5 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht5 fun sh ok6 m6 h6T h6F ht6 => ?_
  refine wp_join0_same (ok6 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht6
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m6) (fperm% hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m6 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (fperm% hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (fperm% hp)⟩
  intro Jaf hJaf
  fbranch h1z h1nz
  · wp_unfold; exact hJaf
      (by cases ok6; rfl; exact absurd h1z (h1T (h2T (h3T (h4T (h5T (h6T rfl).1).1).1).1).1).2.2)
  fbranch h2z h2nz
  · wp_unfold; exact hJaf
      (by cases ok6; rfl; exact absurd h2z (h2T (h3T (h4T (h5T (h6T rfl).1).1).1).1).2.2)
  fbranch h3z h3nz
  · wp_unfold; exact hJaf
      (by cases ok6; rfl; exact absurd h3z (h3T (h4T (h5T (h6T rfl).1).1).1).2.2)
  fbranch h4z h4nz
  · wp_unfold; exact hJaf (by cases ok6; rfl; exact absurd h4z (h4T (h5T (h6T rfl).1).1).2.2)
  fbranch h5z h5nz
  · wp_unfold; exact hJaf (by cases ok6; rfl; exact absurd h5z (h5T (h6T rfl).1).2.2)
  fbranch h6z h6nz
  · wp_unfold; exact hJaf (by cases ok6; rfl; exact absurd h6z (h6T rfl).2.2)
  have hok6T : ok6 = true := by
    cases h : ok6
    · exfalso
      rcases h6F h with h5 | h0; rotate_left; exact h6nz h0
      rcases h5F h5 with h4 | h0; rotate_left; exact h5nz h0
      rcases h4F h4 with h3 | h0; rotate_left; exact h4nz h0
      rcases h3F h3 with h2 | h0; rotate_left; exact h3nz h0
      rcases h2F h2 with h1 | h0; rotate_left; exact h2nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
    · rfl
  obtain ⟨hok5T, rfl, _⟩ := h6T hok6T; obtain ⟨hok4T, rfl, _⟩ := h5T hok5T
  obtain ⟨hok3T, rfl, _⟩ := h4T hok4T; obtain ⟨hok2T, rfl, _⟩ := h3T hok3T
  obtain ⟨hok1T, rfl, _⟩ := h2T hok2T; obtain ⟨_, h1eq, _⟩ := h1T hok1T
  obtain ⟨u6, h240Le, hu6Eq, hm6⟩ := ht6; have hu6 : u6 = 240 := hu6Eq hok6T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1eq
  subst hu6; rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h240Le
  have hm6c : (AcbCtxPtrs ctx pool st (scr + 240#64) (cap - 240) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆
      ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆ Rz ⋆ R) m6 := by
    have hc := acb_carve6_arb (fperm% hm6)
    fsep_apply [acbAt_unpack (p := z)] at hc
    exact fperm% [AcbCtxPtrs] hc
  wp_unfold
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 240#64) (cap - 240) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
        ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆
        AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore6_arb h240Le hcap (m := mF) (fperm% hmF)
    exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
      (fperm% hctx)⟩
  intro Jcf hJcf
  have hscrNz : scr ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0; change scr.toNat = 0 at this; omega
  refine wp_call_spec hArbSinCos ?_; dsimp only [vals, Arg.val]
  refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
    Or.inl ⟨pool, scr + 240#64, cap - 240, st, vz.1, _, hscrNz,
      scr_off_ne_zero hpos hfit (by omega),
      hwf, hcapSub, hposSub, hfitSub, fperm% hm6c,
      fun _ st1 vsa vca mA _ hwf1 hExt1 => ⟨fun h1 hsc hmA => ?_, fun h0 hmA => ?_⟩⟩⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    fsep_apply [ArbAt.mono (p := (z + 40#64)) hExt1] at hmA
    wp_unfold
    refine wp_call_spec hArbExp ?_; dsimp only [vals, Arg.val]
    refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
      Or.inl ⟨pool, scr + 240#64, cap - 240, st1, vz.2, _, hwf1, hcapSub, hposSub, hfitSub,
        fperm% hmA, fun _ st2 veb mB _ hwf2 hExt2 => ⟨fun h2 heb hmB => ?_,
          fun h0 hmB => ?_⟩⟩⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      refine wp_call_spec hArbInv ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 240#64, cap - 240, st2, veb, _, hwf2, hcapSub, hposSub, hfitSub,
        fperm% hmB, fun _ st3 vemb mC _ hwf3 hExt3 => ⟨fun h3 hemb hmC => ?_,
          fun h0 hmC => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 240#64, cap - 240, st3, veb, vemb, _, hwf3, hcapSub, hposSub, hfitSub,
          fperm% hmC, fun _ st4 vch0 mD _ hwf4 hExt4 => ⟨fun h4 hch0 hmD => ?_,
            fun h0 hmD => ?_⟩⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          refine wp_call_spec hArbSub ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scr + 240#64, cap - 240, st4, veb, vemb, _, hwf4, hcapSub, hposSub, hfitSub,
            fperm% hmD, fun _ st5 vsh0 mE _ hwf5 hExt5 => ⟨fun h5 hsh0 hmE => ?_,
              fun h0 hmE => ?_⟩⟩
          · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt05 := PoolState.Extends.trans hExt04 hExt5
            have hExt15 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
              (PoolState.Extends.trans hExt4 hExt5))
            have hExt25 := PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5)
            fsep_apply [ArbAt.mono (p := (scr + 160#64)) hExt5] at hmE
            wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vch0, _, rfl, hwf5, fperm% hmE, fun vch mF hch hmF => ?_⟩
            dsimp only; wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vsh0, _, rfl, hwf5, fperm% hmF, fun vsh mG hsh hmG => ?_⟩
            dsimp only
            fsep_apply [
              ArbAt.mono (p := z) hExt15, ArbAt.mono (p := (z + 40#64)) hExt25, acbAt_pack (p := z),
              hrepackZ, acbUnPre_to_fail] at hmG
            unfold AcbUnFail at hmG
            fsep_apply [
              acbSlot_unpack (p := res), ArbAt.mono (p := scr) hExt15,
              ArbAt.mono (p := scr + 40#64) hExt15, arbAt_to_slot_sep (p := scr + 80#64),
              arbAt_to_slot_sep (p := scr + 120#64)] at hmG
            fjoin_vars (inv := fun ok mX => ∃ (stX : PoolState) (vr : AcbVal),
                (ok = 0#64 ∨ ok = 1#64) ∧ stX.Wf ∧ st.Extends stX ∧
                (ok = 1#64 → (∀ w : CComplex, vz.contains w → vr.contains (cComplexSin w)) ∧
                  (AcbCtxPtrs ctx pool stX (scr + 240#64) (cap - 240) ⋆
                    ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
                    ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆
                    AcbUnPost mode stX res z vz vr ⋆ R) mX) ∧
                (ok = 0#64 →
                  (AcbCtxPtrs ctx pool stX (scr + 240#64) (cap - 240) ⋆
                    ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
                    ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆
                    AcbUnFail mode stX res z vz ⋆ R) mX))
            · rintro ⟨stX, vr, hok, hwfX, hExtX, h1X, h0X⟩; wp_unfold
              rcases hok with rfl | rfl
              · have hm0 := h0X rfl
                obtain ⟨hok1, hok2, hctx⟩ :=
                  acb_restore6_arb h240Le hcap (m := mX) (fperm% hm0)
                exact ⟨hok1, hok2, (hQ 0#64 stX vr _ (Or.inl rfl) hwfX hExtX).2 rfl
                  (fperm% hctx)⟩
              · obtain ⟨hvr, hmOk⟩ := h1X rfl
                obtain ⟨hok1, hok2, hctx⟩ :=
                  acb_restore6_arb h240Le hcap (m := mX) (fperm% hmOk)
                exact ⟨hok1, hok2, (hQ 1#64 stX vr _ (Or.inr rfl) hwfX hExtX).1 rfl
                  (fun w hw _ => hvr w hw) (fperm% hctx)⟩
            · refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, scr + 240#64, cap - 240, st5, vsa, vch, _, hwf5, hcapSub, hposSub,
                hfitSub,
                fperm% hmG, fun _ st6 vr1 mH _ hwf6 hExt6 => ⟨fun h6 hvr1 hmH => ?_,
                  fun h0 hmH => ?_⟩⟩
              · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
                have hExt06 := PoolState.Extends.trans hExt05 hExt6
                fsep_apply [
                  ArbAt.mono (p := (scr + 40#64)) hExt6, ArbAt.mono (p := (scr + 200#64)) hExt6
                ] at hmH
                wp_unfold
                refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
                refine ⟨pool, scr + 240#64, cap - 240, st6, vca, vsh, _, hwf6, hcapSub, hposSub,
                  hfitSub,
                  fperm% hmH, fun _ st7 vr2 mI _ hwf7 hExt7 => ⟨fun h7 hvr2 hmI => ?_,
                    fun h0 hmI => ?_⟩⟩
                · subst h7; fbranch hbad _h; · exact absurd hbad (by decide)
                  wp_unfold
                  have hExt07 := PoolState.Extends.trans hExt06 hExt7
                  fsep_apply [
                    ArbAt.mono (p := res) hExt7,
                    acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7), acbAt_pack (p := res),
                    * arbAt_to_slot_sep] at hmI
                  refine hJ 1#64 mI ⟨st7, (vr1, vr2), Or.inr rfl, hwf7, hExt07,
                    fun _ => ⟨fun w hw => ?_, fperm% [AcbUnPost] hmI⟩,
                    fun h => absurd h (by decide)⟩
                  rw [cComplexSin_general_eq hT]
                  have hebw := heb w.2 hw.2 trivial
                  have hembw := hemb _ hebw (cExp_ne_zero hT w.2)
                  have hchw : vch.contains (CReal.ofRat (1 / 2) * (cExp w.2 + 1 / cExp w.2)) := by
                    have := hch _ (hch0 _ _ hebw hembw trivial)
                    rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
                  have hshw : vsh.contains (CReal.ofRat (1 / 2) * (cExp w.2 - 1 / cExp w.2)) := by
                    have := hsh _ (hsh0 _ _ hebw hembw trivial)
                    rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
                  exact ⟨hvr1 _ _ (hsc w.1 hw.1).1 hchw trivial,
                    hvr2 _ _ (hsc w.1 hw.1).2 hshw trivial⟩
                · subst h0; fbranch _h hbad
                  · wp_unfold
                    fsep_apply [
                      arbAt_to_slot_sep (p := res),
                      acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7), acbSlot_pack (p := res),
                      * arbAt_to_slot_sep] at hmI
                    exact hJ 0#64 mI ⟨st7, (.indet, .indet), Or.inl rfl, hwf7,
                      PoolState.Extends.trans hExt06 hExt7, fun h => absurd h (by decide),
                      fun _ => fperm% [AcbUnFail] hmI⟩
                  · exact absurd rfl hbad
              · subst h0; fbranch _h hbad
                · wp_unfold
                  fsep_apply [
                    acbUnRest_mono hExt6, acbSlot_pack (p := res), * arbAt_to_slot_sep] at hmH
                  exact hJ 0#64 mH ⟨st6, (.indet, .indet), Or.inl rfl, hwf6,
                    PoolState.Extends.trans hExt05 hExt6,
                    fun h => absurd h (by decide), fun _ => fperm% [AcbUnFail] hmH⟩
                · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hEzp := acb_trans_repack_z_fail
                (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
                  (PoolState.Extends.trans hExt4 hExt5)))
                (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5))
                hrepackZ (m := mE) (fperm% hmE)
              fsep_apply [* arbAt_to_slot_sep] at hEzp
              exact hJcf mE ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5, fperm% hEzp⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hDzp := acb_trans_repack_z_fail
              (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4))
              (PoolState.Extends.trans hExt3 hExt4) hrepackZ (m := mD) (fperm% hmD)
            fsep_apply [* arbAt_to_slot_sep] at hDzp
            exact hJcf mD ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4, fperm% hDzp⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hCzp := acb_trans_repack_z_fail (PoolState.Extends.trans hExt2 hExt3) hExt3
            hrepackZ (m := mC) (fperm% hmC)
          fsep_apply [* arbAt_to_slot_sep] at hCzp
          exact hJcf mC ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3, fperm% hCzp⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hBzp := acb_trans_repack_z_fail hExt2 (PoolState.Extends.refl st2)
          hrepackZ (m := mB) (fperm% hmB)
        fsep_apply [* arbAt_to_slot_sep] at hBzp
        exact hJcf mB ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, fperm% hBzp⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have hAzp := acb_trans_repack_z_fail (PoolState.Extends.refl st1) hExt1
        hrepackZ (m := mA) (fperm% hmA)
      exact hJcf mA ⟨st1, hwf1, hExt1, fperm% hAzp⟩
    · exact absurd rfl hbad

theorem acb_cos_wp (Γ : Env) (hT : RealTransLaws)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbSinCos : Γ.Has "arb_sin_cos" AcbArbDeps.arbSinCosFullSpec)
    (hArbExp : Γ.Has "arb_exp" AcbArbDeps.arbExpFullSpec)
    (hArbInv : Γ.Has "arb_inv" (arbUnaryDisjSpec (fun r => r ≠ 0) (fun r => 1 / r)))
    (hArbAdd : Γ.Has "arb_add" (arbBinaryDisjSpec (fun _ _ => True) (· + ·)))
    (hArbSub : Γ.Has "arb_sub" (arbBinaryDisjSpec (fun _ _ => True) (· - ·)))
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiInplaceSpec)
    (hArbMul : Γ.Has "arb_mul" (arbBinaryDisjSpec (fun _ _ => True) (· * ·)))
    (hArbNeg : Γ.Has "arb_neg" arbNegDisjSpec) :
    ∀ xs m Q X, acbCosFullSpec xs m Q X → Func.wp Γ acb_cos.body xs m Q X := by
  refine acb_un_nz_prec_of_core fun mode ctx pool scr res z prec cap st vz R m Q X
      hprec hresNz hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_cos, acb_cos_body]
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (fperm% hm)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · fsep_apply [acbUnPre_to_fail] at hm
    unfold AcbUnFail at hm
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      fperm% hm, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (fperm% [AcbUnPost] hm1)
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    refine wp_call_arbCosOnly_mode hArbSinCos (by omega) hresNz hwfM hwf hcap hpos hfit hm
      fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, fperm% hm1, fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      fsep_apply [acbAt_pack (p := res)] at hm2
      refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun w hw _ => ?_) (fperm% [AcbUnPost] hm2)
      rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
        cComplexCos_real_eq hT]
      exact ⟨hvr1 w.1 hw.1, arbVal_contains_zero_point⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
      · exact absurd rfl hbad
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (fperm% hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (fperm% hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (fperm% [AcbCtxPtrs] hmz)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht0 fun sa ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht1 fun ca ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht2 fun eb ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht3 fun emb ok4 m4 h4T h4F ht4 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht4 fun ch ok5 m5 h5T h5F ht5 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht5 fun sh ok6 m6 h6T h6F ht6 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht6 fun im ok7 m7 h7T h7F ht7 => ?_
  refine wp_join0_same (ok7 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht7
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m7) (fperm% hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m7 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (fperm% hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (fperm% hp)⟩
  intro Jaf hJaf
  fbranch h1z h1nz
  · wp_unfold; exact hJaf (by
      cases ok7; rfl
      exact absurd h1z (h1T (h2T (h3T (h4T (h5T (h6T (h7T rfl).1).1).1).1).1).1).2.2)
  fbranch h2z h2nz
  · wp_unfold; exact hJaf
      (by cases ok7; rfl; exact absurd h2z (h2T (h3T (h4T (h5T (h6T (h7T rfl).1).1).1).1).1).2.2)
  fbranch h3z h3nz
  · wp_unfold; exact hJaf
      (by cases ok7; rfl; exact absurd h3z (h3T (h4T (h5T (h6T (h7T rfl).1).1).1).1).2.2)
  fbranch h4z h4nz
  · wp_unfold; exact hJaf
      (by cases ok7; rfl; exact absurd h4z (h4T (h5T (h6T (h7T rfl).1).1).1).2.2)
  fbranch h5z h5nz
  · wp_unfold; exact hJaf (by cases ok7; rfl; exact absurd h5z (h5T (h6T (h7T rfl).1).1).2.2)
  fbranch h6z h6nz
  · wp_unfold; exact hJaf (by cases ok7; rfl; exact absurd h6z (h6T (h7T rfl).1).2.2)
  fbranch h7z h7nz
  · wp_unfold; exact hJaf (by cases ok7; rfl; exact absurd h7z (h7T rfl).2.2)
  have hok7T : ok7 = true := by
    cases h : ok7
    · exfalso
      rcases h7F h with h6 | h0; rotate_left; exact h7nz h0
      rcases h6F h6 with h5 | h0; rotate_left; exact h6nz h0
      rcases h5F h5 with h4 | h0; rotate_left; exact h5nz h0
      rcases h4F h4 with h3 | h0; rotate_left; exact h4nz h0
      rcases h3F h3 with h2 | h0; rotate_left; exact h3nz h0
      rcases h2F h2 with h1 | h0; rotate_left; exact h2nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
    · rfl
  obtain ⟨hok6T, rfl, _⟩ := h7T hok7T; obtain ⟨hok5T, rfl, _⟩ := h6T hok6T
  obtain ⟨hok4T, rfl, _⟩ := h5T hok5T; obtain ⟨hok3T, rfl, _⟩ := h4T hok4T
  obtain ⟨hok2T, rfl, _⟩ := h3T hok3T; obtain ⟨hok1T, rfl, _⟩ := h2T hok2T
  obtain ⟨_, h1eq, _⟩ := h1T hok1T
  obtain ⟨u7, h280Le, hu7Eq, hm7⟩ := ht7; have hu7 : u7 = 280 := hu7Eq hok7T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1eq
  subst hu7; rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h280Le
  have hm7c : (AcbCtxPtrs ctx pool st (scr + 280#64) (cap - 280) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆ ArbSlot (scr + 120#64) ⋆
      ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆ ArbSlot (scr + 240#64) ⋆
      ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆ Rz ⋆ R) m7 := by
    have hc := acb_carve7_arb (fperm% hm7)
    fsep_apply [acbAt_unpack (p := z)] at hc
    exact fperm% [AcbCtxPtrs] hc
  wp_unfold
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 280#64) (cap - 280) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆ ArbSlot (scr + 120#64) ⋆
        ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆ ArbSlot (scr + 240#64) ⋆
        AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore7_arb h280Le hcap (m := mF) (fperm% hmF)
    exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
      (fperm% hctx)⟩
  intro Jcf hJcf
  have hscrNz : scr ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0; change scr.toNat = 0 at this; omega
  refine wp_call_spec hArbSinCos ?_; dsimp only [vals, Arg.val]
  refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
    Or.inl ⟨pool, scr + 280#64, cap - 280, st, vz.1, _, hscrNz,
      scr_off_ne_zero hpos hfit (by omega),
      hwf, hcapSub, hposSub, hfitSub, fperm% hm7c,
      fun _ st1 vsa vca mA _ hwf1 hExt1 => ⟨fun h1 hsc hmA => ?_, fun h0 hmA => ?_⟩⟩⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    fsep_apply [ArbAt.mono (p := (z + 40#64)) hExt1] at hmA
    wp_unfold
    refine wp_call_spec hArbExp ?_; dsimp only [vals, Arg.val]
    refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
      Or.inl ⟨pool, scr + 280#64, cap - 280, st1, vz.2, _, hwf1, hcapSub, hposSub, hfitSub,
        fperm% hmA, fun _ st2 veb mB _ hwf2 hExt2 => ⟨fun h2 heb hmB => ?_,
          fun h0 hmB => ?_⟩⟩⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      refine wp_call_spec hArbInv ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 280#64, cap - 280, st2, veb, _, hwf2, hcapSub, hposSub, hfitSub,
        fperm% hmB, fun _ st3 vemb mC _ hwf3 hExt3 => ⟨fun h3 hemb hmC => ?_,
          fun h0 hmC => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 280#64, cap - 280, st3, veb, vemb, _, hwf3, hcapSub, hposSub, hfitSub,
          fperm% hmC, fun _ st4 vch0 mD _ hwf4 hExt4 => ⟨fun h4 hch0 hmD => ?_,
            fun h0 hmD => ?_⟩⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          refine wp_call_spec hArbSub ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scr + 280#64, cap - 280, st4, veb, vemb, _, hwf4, hcapSub, hposSub, hfitSub,
            fperm% hmD, fun _ st5 vsh0 mE _ hwf5 hExt5 => ⟨fun h5 hsh0 hmE => ?_,
              fun h0 hmE => ?_⟩⟩
          · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt05 := PoolState.Extends.trans hExt04 hExt5
            have hExt15 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
              (PoolState.Extends.trans hExt4 hExt5))
            have hExt25 := PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5)
            fsep_apply [ArbAt.mono (p := (scr + 160#64)) hExt5] at hmE
            wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vch0, _, rfl, hwf5, fperm% hmE, fun vch mF hch hmF => ?_⟩
            dsimp only; wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vsh0, _, rfl, hwf5, fperm% hmF, fun vsh mG hsh hmG => ?_⟩
            dsimp only
            fsep_apply [
              ArbAt.mono (p := z) hExt15, ArbAt.mono (p := (z + 40#64)) hExt25, acbAt_pack (p := z),
              hrepackZ, acbUnPre_to_fail] at hmG
            unfold AcbUnFail at hmG
            fsep_apply [
              acbSlot_unpack (p := res), ArbAt.mono (p := scr) hExt15,
              ArbAt.mono (p := scr + 40#64) hExt15, arbAt_to_slot_sep (p := scr + 80#64),
              arbAt_to_slot_sep (p := scr + 120#64)] at hmG
            fjoin_vars (inv := fun ok mX => ∃ (stX : PoolState) (vr : AcbVal),
                (ok = 0#64 ∨ ok = 1#64) ∧ stX.Wf ∧ st.Extends stX ∧
                (ok = 1#64 → (∀ w : CComplex, vz.contains w → vr.contains (cComplexCos w)) ∧
                  (AcbCtxPtrs ctx pool stX (scr + 280#64) (cap - 280) ⋆
                    ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
                    ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆
                    ArbSlot (scr + 200#64) ⋆ ArbSlot (scr + 240#64) ⋆
                    AcbUnPost mode stX res z vz vr ⋆ R) mX) ∧
                (ok = 0#64 →
                  (AcbCtxPtrs ctx pool stX (scr + 280#64) (cap - 280) ⋆
                    ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
                    ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆
                    ArbSlot (scr + 200#64) ⋆ ArbSlot (scr + 240#64) ⋆
                    AcbUnFail mode stX res z vz ⋆ R) mX))
            · rintro ⟨stX, vr, hok, hwfX, hExtX, h1X, h0X⟩; wp_unfold
              rcases hok with rfl | rfl
              · have hm0 := h0X rfl
                obtain ⟨hok1, hok2, hctx⟩ :=
                  acb_restore7_arb h280Le hcap (m := mX) (fperm% hm0)
                exact ⟨hok1, hok2, (hQ 0#64 stX vr _ (Or.inl rfl) hwfX hExtX).2 rfl
                  (fperm% hctx)⟩
              · obtain ⟨hvr, hmOk⟩ := h1X rfl
                obtain ⟨hok1, hok2, hctx⟩ :=
                  acb_restore7_arb h280Le hcap (m := mX) (fperm% hmOk)
                exact ⟨hok1, hok2, (hQ 1#64 stX vr _ (Or.inr rfl) hwfX hExtX).1 rfl
                  (fun w hw _ => hvr w hw) (fperm% hctx)⟩
            · refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, scr + 280#64, cap - 280, st5, vca, vch, _, hwf5, hcapSub, hposSub,
                hfitSub,
                fperm% hmG, fun _ st6 vr1 mH _ hwf6 hExt6 => ⟨fun h6 hvr1 hmH => ?_,
                  fun h0 hmH => ?_⟩⟩
              · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
                have hExt06 := PoolState.Extends.trans hExt05 hExt6
                fsep_apply [
                  ArbAt.mono (p := scr) hExt6, ArbAt.mono (p := (scr + 200#64)) hExt6] at hmH
                refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
                refine ⟨pool, scr + 280#64, cap - 280, st6, vsa, vsh, _, hwf6, hcapSub, hposSub,
                  hfitSub,
                  fperm% hmH, fun _ st7 vim mI _ hwf7 hExt7 => ⟨fun h7 him hmI => ?_,
                    fun h0 hmI => ?_⟩⟩
                · subst h7; fbranch hbad _h; · exact absurd hbad (by decide)
                  have hExt07 := PoolState.Extends.trans hExt06 hExt7
                  wp_unfold
                  refine ⟨pool, acbCtxPtrs_load_pool (fperm% hmI), ?_⟩
                  refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
                  refine ⟨st7, vim, _, hwf7, fperm% [AcbCtxPtrs] hmI,
                    fun _ st8 vr2 mK _ hwf8 hExt8 =>
                      ⟨fun h8 ⟨_, hvr2⟩ hmK => ?_, fun h0 hmK => ?_⟩⟩
                  · subst h8; fbranch hbad _h; · exact absurd hbad (by decide)
                    wp_unfold
                    have hExt08 := PoolState.Extends.trans hExt07 hExt8
                    fsep_apply [
                      ArbAt.mono (p := res) (PoolState.Extends.trans hExt7 hExt8),
                      acbUnRest_mono
                        (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7 hExt8)),
                      acbAt_pack (p := res), * arbAt_to_slot_sep] at hmK
                    refine hJ 1#64 mK ⟨st8, (vr1, vr2), Or.inr rfl, hwf8, hExt08,
                      fun _ => ⟨fun w hw => ?_, fperm% [AcbCtxPtrs, AcbUnPost] hmK⟩,
                      fun h => absurd h (by decide)⟩
                    rw [cComplexCos_general_eq hT]
                    have hebw := heb w.2 hw.2 trivial
                    have hembw := hemb _ hebw (cExp_ne_zero hT w.2)
                    have hchw : vch.contains (CReal.ofRat (1 / 2) * (cExp w.2 + 1 / cExp w.2)) := by
                      have := hch _ (hch0 _ _ hebw hembw trivial)
                      rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
                    have hshw : vsh.contains (CReal.ofRat (1 / 2) * (cExp w.2 - 1 / cExp w.2)) := by
                      have := hsh _ (hsh0 _ _ hebw hembw trivial)
                      rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
                    exact ⟨hvr1 _ _ (hsc w.1 hw.1).2 hchw trivial,
                      hvr2 _ (him _ _ (hsc w.1 hw.1).1 hshw trivial)⟩
                  · subst h0; fbranch _h hbad
                    · wp_unfold
                      fsep_apply [
                        arbAt_to_slot_sep (p := res),
                        acbUnRest_mono
                          (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7 hExt8)),
                        acbSlot_pack (p := res), * arbAt_to_slot_sep] at hmK
                      exact hJ 0#64 mK ⟨st8, (.indet, .indet), Or.inl rfl, hwf8,
                        PoolState.Extends.trans hExt07 hExt8, fun h => absurd h (by decide),
                        fun _ => fperm% [AcbCtxPtrs, AcbUnFail] hmK⟩
                    · exact absurd rfl hbad
                · subst h0; fbranch _h hbad
                  · wp_unfold
                    fsep_apply [
                      arbAt_to_slot_sep (p := res),
                      acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7), acbSlot_pack (p := res),
                      * arbAt_to_slot_sep] at hmI
                    exact hJ 0#64 mI ⟨st7, (.indet, .indet), Or.inl rfl, hwf7,
                      PoolState.Extends.trans hExt06 hExt7, fun h => absurd h (by decide),
                      fun _ => fperm% [AcbUnFail] hmI⟩
                  · exact absurd rfl hbad
              · subst h0; fbranch _h hbad
                · wp_unfold
                  fsep_apply [
                    acbUnRest_mono hExt6, acbSlot_pack (p := res), * arbAt_to_slot_sep] at hmH
                  exact hJ 0#64 mH ⟨st6, (.indet, .indet), Or.inl rfl, hwf6,
                    PoolState.Extends.trans hExt05 hExt6, fun h => absurd h (by decide),
                    fun _ => fperm% [AcbUnFail] hmH⟩
                · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hEzp := acb_trans_repack_z_fail
                (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
                  (PoolState.Extends.trans hExt4 hExt5)))
                (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5))
                hrepackZ (m := mE) (fperm% hmE)
              fsep_apply [* arbAt_to_slot_sep] at hEzp
              exact hJcf mE ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5, fperm% hEzp⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hDzp := acb_trans_repack_z_fail
              (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4))
              (PoolState.Extends.trans hExt3 hExt4) hrepackZ (m := mD) (fperm% hmD)
            fsep_apply [* arbAt_to_slot_sep] at hDzp
            exact hJcf mD ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4, fperm% hDzp⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hCzp := acb_trans_repack_z_fail (PoolState.Extends.trans hExt2 hExt3) hExt3
            hrepackZ (m := mC) (fperm% hmC)
          fsep_apply [* arbAt_to_slot_sep] at hCzp
          exact hJcf mC ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3, fperm% hCzp⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hBzp := acb_trans_repack_z_fail hExt2 (PoolState.Extends.refl st2)
          hrepackZ (m := mB) (fperm% hmB)
        fsep_apply [* arbAt_to_slot_sep] at hBzp
        exact hJcf mB ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, fperm% hBzp⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have hAzp := acb_trans_repack_z_fail (PoolState.Extends.refl st1) hExt1
        hrepackZ (m := mA) (fperm% hmA)
      exact hJcf mA ⟨st1, hwf1, hExt1, fperm% hAzp⟩
    · exact absurd rfl hbad

/-! ## 4. `acb_atan_wp` & `acb_atanh_wp` (Fns 31–32, Aliasing-Safe) -/

theorem acb_atan_wp (Γ : Env) (hT : RealTransLaws)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hAcbOne : Γ.Has "acb_one" acbOneFullSpec)
    (hAcbAdd : Γ.Has "acb_add" (acbBinaryDisjFullSpec (fun _ _ => True) CComplex.cAdd))
    (hAcbSub : Γ.Has "acb_sub" (acbBinaryDisjFullSpec (fun _ _ => True) CComplex.cSub))
    (hAcbDiv : Γ.Has "acb_div" (acbBinaryDisjFullSpec (fun _ v => v ≠ (0, 0)) cComplexDiv))
    (hAcbLog : Γ.Has "acb_log" acbLogFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hArbNeg : Γ.Has "arb_neg" arbNegSpec)
    (hArbAtan : Γ.Has "arb_atan" AcbArbDeps.arbAtanFullSpec)
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiInplaceSpec)
    (hArbRnd : Γ.Has "arb_set_round" (arbUnaryDisjSpec (fun _ => True) id)) :
    ∀ xs m Q X, acbAtanFullSpec xs m Q X → Func.wp Γ acb_atan.body xs m Q X := by
  refine acb_un_prec_of_core fun mode ctx pool scr res z prec cap st vz R m Q X
      hprec hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_atan, acb_atan_body]
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (fperm% hm)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · fsep_apply [acbUnPre_to_fail] at hm
    unfold AcbUnFail at hm
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      fperm% hm, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (fperm% [AcbUnPost] hm1)
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    refine wp_call_arbUn_real_mode_prec hArbAtan (by omega) hwfM hwf hcap hpos hfit hm
      fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, fperm% hm1, fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      fsep_apply [acbAt_pack (p := res)] at hm2
      refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun w hw _ => ?_) (fperm% [AcbUnPost] hm2)
      rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
        cComplexAtan_real_eq hT]
      exact ⟨hvr1 w.1 hw.1 trivial, arbVal_contains_zero_point⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
      · exact absurd rfl hbad
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (fperm% hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (fperm% hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (fperm% [AcbCtxPtrs] hmz)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht0 fun iz ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht1 fun one ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht2 fun num ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht3 fun den ok4 m4 h4T h4F ht4 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht4 fun qP ok5 m5 h5T h5F ht5 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht5 fun lq ok6 m6 h6T h6F ht6 => ?_
  refine wp_join0_same (ok6 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht6
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m6) (fperm% hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m6 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (fperm% hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (fperm% hp)⟩
  intro Jaf hJaf
  fbranch h1z h1nz
  · wp_unfold; exact hJaf
      (by cases ok6; rfl; exact absurd h1z (h1T (h2T (h3T (h4T (h5T (h6T rfl).1).1).1).1).1).2.2)
  fbranch h2z h2nz
  · wp_unfold; exact hJaf
      (by cases ok6; rfl; exact absurd h2z (h2T (h3T (h4T (h5T (h6T rfl).1).1).1).1).2.2)
  fbranch h3z h3nz
  · wp_unfold; exact hJaf
      (by cases ok6; rfl; exact absurd h3z (h3T (h4T (h5T (h6T rfl).1).1).1).2.2)
  fbranch h4z h4nz
  · wp_unfold; exact hJaf (by cases ok6; rfl; exact absurd h4z (h4T (h5T (h6T rfl).1).1).2.2)
  fbranch h5z h5nz
  · wp_unfold; exact hJaf (by cases ok6; rfl; exact absurd h5z (h5T (h6T rfl).1).2.2)
  fbranch h6z h6nz
  · wp_unfold; exact hJaf (by cases ok6; rfl; exact absurd h6z (h6T rfl).2.2)
  have hok6T : ok6 = true := by
    cases h : ok6
    · exfalso
      rcases h6F h with h5 | h0; rotate_left; exact h6nz h0
      rcases h5F h5 with h4 | h0; rotate_left; exact h5nz h0
      rcases h4F h4 with h3 | h0; rotate_left; exact h4nz h0
      rcases h3F h3 with h2 | h0; rotate_left; exact h3nz h0
      rcases h2F h2 with h1 | h0; rotate_left; exact h2nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
    · rfl
  obtain ⟨hok5T, rfl, _⟩ := h6T hok6T; obtain ⟨hok4T, rfl, _⟩ := h5T hok5T
  obtain ⟨hok3T, rfl, _⟩ := h4T hok4T; obtain ⟨hok2T, rfl, _⟩ := h3T hok3T
  obtain ⟨hok1T, rfl, _⟩ := h2T hok2T; obtain ⟨_, h1eq, _⟩ := h1T hok1T
  obtain ⟨u6, h480Le, hu6Eq, hm6⟩ := ht6; have hu6 : u6 = 480 := hu6Eq hok6T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1eq
  subst hu6; rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h480Le
  have hm6c : (AcbCtxPtrs ctx pool st (scr + 480#64) (cap - 480) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆
      AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆ AcbSlot (scr + 240#64) ⋆
      AcbSlot (scr + 320#64) ⋆ AcbSlot (scr + 400#64) ⋆
      ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆ Rz ⋆ R) m6 := by
    have hc := acb_carve6_acb (fperm% hm6)
    fsep_apply [acbSlot_unpack (p := scr), acbAt_unpack (p := z)] at hc
    exact fperm% [AcbCtxPtrs] hc
  wp_unfold
  refine ⟨pool, acbCtxPtrs_load_pool (fperm% hm6c), ?_⟩
  refine wp_call_spec (hArbNeg.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.2, _, hwf, fperm% [AcbCtxPtrs] hm6c,
    fun _ st1 viz1 mA _ hwf1 hExt1 => ⟨fun h1 ⟨_, hiz1⟩ hmA => ?_, fun h0 hmA => ?_⟩⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    fsep_apply [ArbAt.mono (p := z) hExt1] at hmA
    wp_unfold
    refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, vz.1, _, hwf1, fperm% hmA, fun mB hmB => ?_⟩
    dsimp only
    fsep_apply [acbAt_pack (p := scr), acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail] at hmB
    refine wp_call_spec hAcbOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, fperm% hmB, fun mC hmC => ?_⟩
    dsimp only
    refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
        (AcbCtxPtrs ctx pool stF (scr + 480#64) (cap - 480) ⋆
          AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆
          AcbSlot (scr + 240#64) ⋆ AcbSlot (scr + 320#64) ⋆ AcbSlot (scr + 400#64) ⋆
          AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
    · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
      obtain ⟨hok1, hok2, hctx⟩ := acb_restore6_acb h480Le hcap (m := mF) (fperm% hmF)
      exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
        (fperm% hctx)⟩
    intro Jcf hJcf
    refine wp_call_spec hAcbAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 480#64, cap - 480, st1,
      (.ball (RatBall.point 1), .ball (RatBall.point 0)), (viz1, vz.1), _,
      hwf1, hcapSub, hposSub, hfitSub, fperm% [AcbCtxPtrs] hmC,
      fun _ st2 vnum mD _ hwf2 hExt2 => ⟨fun h2 hnum hmD => ?_, fun h0 hmD => ?_⟩⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      refine wp_call_spec hAcbSub ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 480#64, cap - 480, st2,
        (.ball (RatBall.point 1), .ball (RatBall.point 0)), (viz1, vz.1), _,
        hwf2, hcapSub, hposSub, hfitSub, fperm% hmD,
        fun _ st3 vden mE _ hwf3 hExt3 => ⟨fun h3 hden hmE => ?_, fun h0 hmE => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        fsep_apply [AcbAt.mono (p := (scr + 160#64)) hExt3] at hmE
        refine wp_call_spec hAcbDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 480#64, cap - 480, st3, vnum, vden, _,
          hwf3, hcapSub, hposSub, hfitSub, fperm% hmE,
          fun _ st4 vq mF _ hwf4 hExt4 => ⟨fun h4 hq hmF => ?_, fun h0 hmF => ?_⟩⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          refine wp_call_spec hAcbLog ?_; dsimp only [vals, Arg.val]
          refine ⟨bv64_toNat_add_le (k := 20) (by omega) (by decide),
            Or.inl ⟨pool, scr + 480#64, cap - 480, st4, vq, _,
              hwf4, hcapSub, hposSub, hfitSub, fperm% hmF,
              fun _ st5 vlq mG _ hwf5 hExt5 => ⟨fun h5 hlq hmG => ?_, fun h0 hmG => ?_⟩⟩⟩
          · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt05 := PoolState.Extends.trans hExt04 hExt5
            have hExt15 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
              (PoolState.Extends.trans hExt4 hExt5))
            fsep_apply [acbAt_unpack (p := (scr + 400#64))] at hmG
            wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vlq.1, _, rfl, hwf5, fperm% hmG, fun vl1 mH hl1 hmH => ?_⟩
            dsimp only; wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vlq.2, _, rfl, hwf5, fperm% hmH, fun vl2 mI hl2 hmI => ?_⟩
            dsimp only
            have hIrest := acbUnRest_mono hExt15 (fperm% [AcbUnFail] hmI :
              (AcbUnRest mode st1 z vz ⋆ _) mI)
            fsep_apply [acbSlot_unpack (p := res), * acbAt_to_slot_sep] at hIrest
            fjoin_vars (inv := fun ok mX => ∃ (stX : PoolState) (vr : AcbVal),
                (ok = 0#64 ∨ ok = 1#64) ∧ stX.Wf ∧ st.Extends stX ∧
                (ok = 1#64 → (∀ w : CComplex, vz.contains w → w ≠ (0, 1) ∧ w ≠ (0, -1) →
                    vr.contains (cComplexAtan w)) ∧
                  (AcbCtxPtrs ctx pool stX (scr + 480#64) (cap - 480) ⋆
                    AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆
                    AcbSlot (scr + 240#64) ⋆ AcbSlot (scr + 320#64) ⋆ AcbSlot (scr + 400#64) ⋆
                    AcbUnPost mode stX res z vz vr ⋆ R) mX) ∧
                (ok = 0#64 →
                  (AcbCtxPtrs ctx pool stX (scr + 480#64) (cap - 480) ⋆
                    AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆
                    AcbSlot (scr + 240#64) ⋆ AcbSlot (scr + 320#64) ⋆ AcbSlot (scr + 400#64) ⋆
                    AcbUnFail mode stX res z vz ⋆ R) mX))
            · rintro ⟨stX, vr, hok, hwfX, hExtX, h1X, h0X⟩; wp_unfold
              rcases hok with rfl | rfl
              · have hm0 := h0X rfl
                obtain ⟨hok1, hok2, hctx⟩ :=
                  acb_restore6_acb h480Le hcap (m := mX) (fperm% hm0)
                exact ⟨hok1, hok2, (hQ 0#64 stX vr _ (Or.inl rfl) hwfX hExtX).2 rfl
                  (fperm% hctx)⟩
              · obtain ⟨hvr, hmOk⟩ := h1X rfl
                obtain ⟨hok1, hok2, hctx⟩ :=
                  acb_restore6_acb h480Le hcap (m := mX) (fperm% hmOk)
                exact ⟨hok1, hok2, (hQ 1#64 stX vr _ (Or.inr rfl) hwfX hExtX).1 rfl hvr
                  (fperm% hctx)⟩
            · wp_unfold
              refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, scr + 480#64, cap - 480, st5, vl2, _, hwf5, hcapSub, hposSub, hfitSub,
                fperm% hIrest, fun _ st6 vr1 mK _ hwf6 hExt6 => ⟨fun h6 hvr1 hmK => ?_,
                  fun h0 hmK => ?_⟩⟩
              · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
                have hExt06 := PoolState.Extends.trans hExt05 hExt6
                fsep_apply [ArbAt.mono (p := (scr + 400#64)) hExt6] at hmK
                wp_unfold
                refine ⟨pool, acbCtxPtrs_load_pool (fperm% hmK), ?_⟩
                refine wp_call_spec (hArbNeg.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
                refine ⟨st6, vl1, _, rfl, hwf6, fperm% [AcbCtxPtrs] hmK,
                  fun _ st7 vnl1 mL _ hwf7 hExt7 =>
                    ⟨fun h7 ⟨_, hnl1⟩ hmL => ?_, fun h0 hmL => ?_⟩⟩
                · subst h7; fbranch hbad _h; · exact absurd hbad (by decide)
                  have hExt07 := PoolState.Extends.trans hExt06 hExt7
                  wp_unfold
                  refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, scr + 480#64, cap - 480, st7, vnl1, _, hwf7, hcapSub, hposSub,
                    hfitSub,
                    fperm% [AcbCtxPtrs] hmL,
                    fun _ st8 vr2 mM _ hwf8 hExt8 => ⟨fun h8 hvr2 hmM => ?_, fun h0 hmM => ?_⟩⟩
                  · subst h8; fbranch hbad _h; · exact absurd hbad (by decide)
                    wp_unfold
                    have hExt08 := PoolState.Extends.trans hExt07 hExt8
                    fsep_apply [
                      ArbAt.mono (p := res) (PoolState.Extends.trans hExt7 hExt8),
                      acbUnRest_mono
                        (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7 hExt8)),
                      acbAt_pack (p := res), arbAt_to_slot_sep (p := (scr + 400#64)),
                      arbAt_to_slot_sep (p := (scr + 400#64 + 40#64)),
                      acbSlot_pack (p := (scr + 400#64))] at hmM
                    refine hJ 1#64 mM ⟨st8, (vr1, vr2), Or.inr rfl, hwf8, hExt08,
                      fun _ => ⟨fun w hw ⟨hw1, hw2⟩ => ?_, fperm% [AcbUnPost] hmM⟩,
                      fun h => absurd h (by decide)⟩
                    obtain ⟨hdenNe, hqNe⟩ := cComplexAtan_domain_valid hw1 hw2
                    have hizC : AcbVal.contains (-w.2, w.1) (viz1, vz.1) := ⟨hiz1 w.2 hw.2, hw.1⟩
                    have hnumC := hnum _ _ acbVal_contains_one_point hizC trivial
                    have hdenC := hden _ _ acbVal_contains_one_point hizC trivial
                    have hqC := hq _ _ hnumC hdenC hdenNe
                    have hlqC := hlq _ hqC hqNe
                    let qW := cComplexDiv (CComplex.cAdd (1, 0) (-w.2, w.1))
                      (CComplex.cSub (1, 0) (-w.2, w.1))
                    have hl1C : vl1.contains (CReal.ofRat (1 / 2) * (cComplexLog qW).1) := by
                      have := hl1 _ hlqC.1
                      rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
                    have hl2C : vl2.contains (CReal.ofRat (1 / 2) * (cComplexLog qW).2) := by
                      have := hl2 _ hlqC.2
                      rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
                    exact ⟨hvr1 _ hl2C trivial, hvr2 _ (hnl1 _ hl1C) trivial⟩
                  · subst h0; fbranch _h hbad
                    · wp_unfold
                      fsep_apply [
                        arbAt_to_slot_sep (p := res),
                        acbUnRest_mono
                          (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7 hExt8)),
                        acbSlot_pack (p := res), arbAt_to_slot_sep (p := (scr + 400#64)),
                        arbAt_to_slot_sep (p := (scr + 400#64 + 40#64)),
                        acbSlot_pack (p := (scr + 400#64))] at hmM
                      exact hJ 0#64 mM ⟨st8, (.indet, .indet), Or.inl rfl, hwf8,
                        PoolState.Extends.trans hExt07 hExt8, fun h => absurd h (by decide),
                        fun _ => fperm% [AcbUnFail] hmM⟩
                    · exact absurd rfl hbad
                · subst h0; fbranch _h hbad
                  · wp_unfold
                    fsep_apply [
                      arbAt_to_slot_sep (p := res),
                      acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7), acbSlot_pack (p := res),
                      arbAt_to_slot_sep (p := (scr + 400#64 + 40#64)),
                      acbSlot_pack (p := (scr + 400#64))] at hmL
                    exact hJ 0#64 mL ⟨st7, (.indet, .indet), Or.inl rfl, hwf7,
                      PoolState.Extends.trans hExt06 hExt7, fun h => absurd h (by decide),
                      fun _ => fperm% [AcbCtxPtrs, AcbUnFail] hmL⟩
                  · exact absurd rfl hbad
              · subst h0; fbranch _h hbad
                · wp_unfold
                  fsep_apply [
                    acbUnRest_mono hExt6, acbSlot_pack (p := res),
                    arbAt_to_slot_sep (p := (scr + 400#64)),
                    arbAt_to_slot_sep (p := (scr + 400#64 + 40#64)),
                    acbSlot_pack (p := (scr + 400#64))] at hmK
                  exact hJ 0#64 mK ⟨st6, (.indet, .indet), Or.inl rfl, hwf6,
                    PoolState.Extends.trans hExt05 hExt6, fun h => absurd h (by decide),
                    fun _ => fperm% [AcbUnFail] hmK⟩
                · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hExt15 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
                (PoolState.Extends.trans hExt4 hExt5))
              have hGrest := acbUnRest_mono hExt15
                (fperm% [AcbUnFail] hmG : (AcbUnRest mode st1 z vz ⋆ _) mG)
              fsep_apply [* acbAt_to_slot_sep] at hGrest
              exact hJcf mG ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5,
                fperm% [AcbUnFail] hGrest⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hExt14 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)
            have hFrest := acbUnRest_mono hExt14 (fperm% [AcbUnFail] hmF :
              (AcbUnRest mode st1 z vz ⋆ _) mF)
            fsep_apply [* acbAt_to_slot_sep] at hFrest
            exact hJcf mF ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4,
              fperm% [AcbUnFail] hFrest⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hErest := acbUnRest_mono (PoolState.Extends.trans hExt2 hExt3)
            (fperm% [AcbUnFail] hmE : (AcbUnRest mode st1 z vz ⋆ _) mE)
          fsep_apply [* acbAt_to_slot_sep] at hErest
          exact hJcf mE ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3,
            fperm% [AcbUnFail] hErest⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hDrest := acbUnRest_mono hExt2
          (fperm% [AcbUnFail] hmD : (AcbUnRest mode st1 z vz ⋆ _) mD)
        fsep_apply [* acbAt_to_slot_sep] at hDrest
        exact hJcf mD ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2,
          fperm% [AcbUnFail] hDrest⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      fsep_apply [
        ArbAt.mono (p := z) hExt1, acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail,
        acbSlot_pack (p := scr)] at hmA
      obtain ⟨hok1, hok2, hctx⟩ := acb_restore6_acb h480Le hcap (m := mA)
        (fperm% [AcbCtxPtrs] hmA)
      exact ⟨hok1, hok2, (hQ 0#64 st1 (.indet, .indet) _ (Or.inl rfl) hwf1 hExt1).2 rfl
        (fperm% hctx)⟩
    · exact absurd rfl hbad

theorem acb_atanh_wp (Γ : Env) (hT : RealTransLaws)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hAcbOne : Γ.Has "acb_one" acbOneFullSpec)
    (hAcbAdd : Γ.Has "acb_add" (acbBinaryDisjFullSpec (fun _ _ => True) CComplex.cAdd))
    (hAcbSub : Γ.Has "acb_sub" (acbBinaryDisjFullSpec (fun _ _ => True) CComplex.cSub))
    (hAcbDiv : Γ.Has "acb_div" (acbBinaryDisjFullSpec (fun _ v => v ≠ (0, 0)) cComplexDiv))
    (hAcbLog : Γ.Has "acb_log" acbLogFullSpec)
    (hAcbRnd : Γ.Has "acb_set_round" (acbUnaryDisjFullSpec (fun _ => True) id))
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hArbFin : Γ.Has "arb_is_finite" arbIsFiniteSpec)
    (hArbAtanh : Γ.Has "arb_atanh" AcbArbDeps.arbAtanhFullSpec)
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiInplaceSpec) :
    ∀ xs m Q X, acbAtanhFullSpec xs m Q X → Func.wp Γ acb_atanh.body xs m Q X := by
  refine acb_un_prec_of_core fun mode ctx pool scr res z prec cap st vz R m Q X
      hprec hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_atanh, acb_atanh_body]
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (fperm% hm)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, fperm% hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · fsep_apply [acbUnPre_to_fail] at hm
    unfold AcbUnFail at hm
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      fperm% hm, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (fperm% [AcbUnPost] hm1)
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (fperm% hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (fperm% hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (fperm% [AcbCtxPtrs] hmz)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht0 fun one ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht1 fun num ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht2 fun den ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht3 fun qP ok4 m4 h4T h4F ht4 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht4 fun lq ok5 m5 h5T h5F ht5 => ?_
  refine wp_join0_same (ok5 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht5
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m5) (fperm% hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m5 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (fperm% hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (fperm% hp)⟩
  intro Jaf hJaf
  fbranch h1z h1nz
  · wp_unfold; exact hJaf
      (by cases ok5; rfl; exact absurd h1z (h1T (h2T (h3T (h4T (h5T rfl).1).1).1).1).2.2)
  fbranch h2z h2nz
  · wp_unfold; exact hJaf
      (by cases ok5; rfl; exact absurd h2z (h2T (h3T (h4T (h5T rfl).1).1).1).2.2)
  fbranch h3z h3nz
  · wp_unfold; exact hJaf (by cases ok5; rfl; exact absurd h3z (h3T (h4T (h5T rfl).1).1).2.2)
  fbranch h4z h4nz
  · wp_unfold; exact hJaf (by cases ok5; rfl; exact absurd h4z (h4T (h5T rfl).1).2.2)
  fbranch h5z h5nz
  · wp_unfold; exact hJaf (by cases ok5; rfl; exact absurd h5z (h5T rfl).2.2)
  have hok5T : ok5 = true := by
    cases h : ok5
    · exfalso
      rcases h5F h with h4 | h0; rotate_left; exact h5nz h0
      rcases h4F h4 with h3 | h0; rotate_left; exact h4nz h0
      rcases h3F h3 with h2 | h0; rotate_left; exact h3nz h0
      rcases h2F h2 with h1 | h0; rotate_left; exact h2nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
    · rfl
  obtain ⟨hok4T, rfl, _⟩ := h5T hok5T; obtain ⟨hok3T, rfl, _⟩ := h4T hok4T
  obtain ⟨hok2T, rfl, _⟩ := h3T hok3T; obtain ⟨hok1T, rfl, _⟩ := h2T hok2T
  obtain ⟨_, h1eq, _⟩ := h1T hok1T
  obtain ⟨u5, h400Le, hu5Eq, hm5⟩ := ht5; have hu5 : u5 = 400 := hu5Eq hok5T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1eq
  subst hu5; rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h400Le
  have hm5c : (AcbCtxPtrs ctx pool st (scr + 400#64) (cap - 400) ⋆
      AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆
      AcbSlot (scr + 240#64) ⋆ AcbSlot (scr + 320#64) ⋆
      AcbAt st z vz ⋆ Rz ⋆ R) m5 := by
    have hc := acb_carve5_acb (fperm% hm5)
    exact fperm% [AcbCtxPtrs] hc
  -- Join point after optional real fast path: general `(1/2) * log((1 + z) / (1 - z))`
  refine wp_join0 (fun mG => ∃ stG : PoolState, stG.Wf ∧ st.Extends stG ∧
      (AcbCtxPtrs ctx pool stG (scr + 400#64) (cap - 400) ⋆
        AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆
        AcbSlot (scr + 240#64) ⋆ AcbSlot (scr + 320#64) ⋆
        AcbAt stG z vz ⋆ Rz ⋆ R) mG) ?_ ?_
  · intro _ mG ⟨stG, hwfG, hExtG, hmG⟩; dsimp only [Blocks.get_here]; wp_unfold
    refine wp_call_spec hAcbOne ?_; dsimp only [vals, Arg.val]
    refine ⟨stG, _, hwfG, fperm% hmG, fun mA hmA => ?_⟩
    dsimp only
    refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
        (AcbCtxPtrs ctx pool stF (scr + 400#64) (cap - 400) ⋆
          AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆
          AcbSlot (scr + 240#64) ⋆ AcbSlot (scr + 320#64) ⋆
          AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
    · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
      obtain ⟨hok1, hok2, hctx⟩ := acb_restore5_acb h400Le hcap (m := mF) (fperm% hmF)
      exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
        (fperm% hctx)⟩
    intro Jcf hJcf
    refine wp_call_spec hAcbAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 400#64, cap - 400, stG,
      (.ball (RatBall.point 1), .ball (RatBall.point 0)), vz, _,
      hwfG, hcapSub, hposSub, hfitSub, fperm% hmA,
      fun _ st1 vnum mB _ hwf1 hExt1 => ⟨fun h1 hnum hmB => ?_, fun h0 hmB => ?_⟩⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt01 := PoolState.Extends.trans hExtG hExt1
      refine wp_call_spec hAcbSub ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 400#64, cap - 400, st1,
        (.ball (RatBall.point 1), .ball (RatBall.point 0)), vz, _,
        hwf1, hcapSub, hposSub, hfitSub, fperm% hmB,
        fun _ st2 vden mC _ hwf2 hExt2 => ⟨fun h2 hden hmC => ?_, fun h0 hmC => ?_⟩⟩
      · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt02 := PoolState.Extends.trans hExt01 hExt2
        fsep_apply [AcbAt.mono (p := (scr + 80#64)) hExt2] at hmC
        refine wp_call_spec hAcbDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 400#64, cap - 400, st2, vnum, vden, _,
          hwf2, hcapSub, hposSub, hfitSub, fperm% hmC,
          fun _ st3 vq mD _ hwf3 hExt3 => ⟨fun h3 hq hmD => ?_, fun h0 hmD => ?_⟩⟩
        · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt03 := PoolState.Extends.trans hExt02 hExt3
          refine wp_call_spec hAcbLog ?_; dsimp only [vals, Arg.val]
          refine ⟨bv64_toNat_add_le (k := 20) (by omega) (by decide),
            Or.inl ⟨pool, scr + 400#64, cap - 400, st3, vq, _,
              hwf3, hcapSub, hposSub, hfitSub, fperm% hmD,
              fun _ st4 vlq mE _ hwf4 hExt4 => ⟨fun h4 hlq hmE => ?_, fun h0 hmE => ?_⟩⟩⟩
          · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt04 := PoolState.Extends.trans hExt03 hExt4
            fsep_apply [acbAt_unpack (p := (scr + 320#64))] at hmE
            wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st4, vlq.1, _, rfl, hwf4, fperm% hmE, fun vl1 mF hl1 hmF => ?_⟩
            dsimp only; wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st4, vlq.2, _, rfl, hwf4, fperm% hmF, fun vl2 mH hl2 hmH => ?_⟩
            dsimp only
            fsep_apply [
              AcbAt.mono (p := z) (PoolState.Extends.trans hExt3 hExt4), hrepackZ, acbUnPre_to_fail
            ] at hmH
            unfold AcbUnFail at hmH
            fsep_apply [acbAt_pack (p := (scr + 320#64))] at hmH
            refine wp_call_spec hAcbRnd ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scr + 400#64, cap - 400, st4, (vl1, vl2), _,
              hwf4, hcapSub, hposSub, hfitSub, fperm% hmH,
              fun _ st5 vr mI _ hwf5 hExt5 => ⟨fun h5 hvr hmI => ?_, fun h0 hmI => ?_⟩⟩
            · subst h5; wp_unfold
              have hExt05 := PoolState.Extends.trans hExt04 hExt5
              fsep_apply [
                acbUnRest_mono hExt5, acbAt_to_slot_sep (p := scr),
                acbAt_to_slot_sep (p := scr + 80#64), acbAt_to_slot_sep (p := scr + 160#64),
                acbAt_to_slot_sep (p := scr + 240#64), acbAt_to_slot_sep (p := scr + 320#64)
              ] at hmI
              obtain ⟨hok1, hok2, hctx⟩ :=
                acb_restore5_acb h400Le hcap (m := mI) (fperm% hmI)
              refine ⟨hok1, hok2, (hQ 1#64 st5 vr _ (Or.inr rfl) hwf5 hExt05).1 rfl
                (fun w hw ⟨hw1, hw2⟩ => ?_) (fperm% [AcbUnPost] hctx)⟩
              obtain ⟨hdenNe, hqNe⟩ := cComplexAtanh_domain_valid hw1 hw2
              have hnumC := hnum _ _ acbVal_contains_one_point hw trivial
              have hdenC := hden _ _ acbVal_contains_one_point hw trivial
              have hqC := hq _ _ hnumC hdenC hdenNe
              have hlqC := hlq _ hqC hqNe
              let qW := cComplexDiv (CComplex.cAdd (1, 0) w) (CComplex.cSub (1, 0) w)
              have hl1C : vl1.contains (CReal.ofRat (1 / 2) * (cComplexLog qW).1) := by
                have := hl1 _ hlqC.1; rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
              have hl2C : vl2.contains (CReal.ofRat (1 / 2) * (cComplexLog qW).2) := by
                have := hl2 _ hlqC.2; rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
              exact hvr _ ⟨hl1C, hl2C⟩ trivial
            · subst h0; wp_unfold
              have hExt05 := PoolState.Extends.trans hExt04 hExt5
              fsep_apply [
                acbUnRest_mono hExt5, acbAt_to_slot_sep (p := scr),
                acbAt_to_slot_sep (p := scr + 80#64), acbAt_to_slot_sep (p := scr + 160#64),
                acbAt_to_slot_sep (p := scr + 240#64), acbAt_to_slot_sep (p := scr + 320#64)
              ] at hmI
              obtain ⟨hok1, hok2, hctx⟩ :=
                acb_restore5_acb h400Le hcap (m := mI) (fperm% hmI)
              exact ⟨hok1, hok2, (hQ 0#64 st5 (.indet, .indet) _ (Or.inl rfl) hwf5 hExt05).2 rfl
                (fperm% [AcbUnFail] hctx)⟩
          · subst h0; fbranch _h hbad
            · wp_unfold
              fsep_apply [
                AcbAt.mono (p := z) (PoolState.Extends.trans hExt3 hExt4), hrepackZ,
                acbUnPre_to_fail, * acbAt_to_slot_sep] at hmE
              exact hJcf mE ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4, fperm% hmE⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            fsep_apply [
              AcbAt.mono (p := z) hExt3, hrepackZ, acbUnPre_to_fail, * acbAt_to_slot_sep] at hmD
            exact hJcf mD ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3, fperm% hmD⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          fsep_apply [hrepackZ, acbUnPre_to_fail, * acbAt_to_slot_sep] at hmC
          exact hJcf mC ⟨st2, hwf2, PoolState.Extends.trans hExt01 hExt2, fperm% hmC⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        fsep_apply [hrepackZ, acbUnPre_to_fail, acbAt_to_slot_sep (p := scr)] at hmB
        exact hJcf mB ⟨st1, hwf1, PoolState.Extends.trans hExtG hExt1, fperm% hmB⟩
      · exact absurd rfl hbad
  -- Optional real fast path (`if (acb_is_real(z) != 0)`)
  intro Jgen hJgen
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, _, hwf, fperm% hm5c, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    have hm5u : (AcbCtxPtrs ctx pool st (scr + 400#64) (cap - 400) ⋆
        ArbSlot (scr + 320#64) ⋆ ArbSlot (scr + 320#64 + 40#64) ⋆
        ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆
        AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆ AcbSlot (scr + 240#64) ⋆
        Rz ⋆ R) m5 := by
      fsep_apply [acbSlot_unpack (p := (scr + 320#64)), acbAt_unpack (p := z)] at hm5c
      exact fperm% hm5c
    refine wp_call_spec hArbAtanh ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 400#64, cap - 400, st, vz.1, _, hwf, by omega, hcapSub, hposSub, hfitSub,
      fperm% hm5u, fun _ st1 vlq1 mA _ hwf1 hExt1 => ⟨fun h1 hatanh hfinDom hmA => ?_,
        fun h0 hmA => ?_⟩⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, vlq1, _, hwf1, fperm% hmA, ?_⟩
      dsimp only
      fbranch hfinNz _hfinZ
      · have hfinT : vlq1.isFinite = true := bool_true_of_ite64_ne_zero hfinNz
        fsep_apply [
          ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail
        ] at hmA
        unfold AcbUnFail at hmA
        fsep_apply [acbSlot_unpack (p := res)] at hmA
        refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, vlq1, _, hwf1, fperm% hmA, fun mB hmB => ?_⟩
        dsimp only; wp_unfold
        refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, _, hwf1, fperm% hmB, fun mC hmC => ?_⟩
        dsimp only; wp_unfold
        fsep_apply [
          acbAt_pack (p := res), arbAt_to_slot_sep (p := (scr + 320#64)),
          acbSlot_pack (p := (scr + 320#64))] at hmC
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore5_acb h400Le hcap (m := mC) (fperm% hmC)
        refine ⟨hok1, hok2, (hQ 1#64 st1 (vlq1,
          .ball (RatBall.point 0)) _ (Or.inr rfl) hwf1 hExt1).1 rfl
          (fun w hw _ => ?_) (fperm% [AcbUnPost] hctx)⟩
        obtain ⟨hlo, hhi⟩ := hfinDom hfinT w.1 hw.1
        rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
          cComplexAtanh_real_eq hT hlo hhi]
        exact ⟨hatanh w.1 hw.1 hlo hhi, arbVal_contains_zero_point⟩
      · wp_unfold
        fsep_apply [
          ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z),
          arbAt_to_slot_sep (p := (scr + 320#64)), acbSlot_pack (p := (scr + 320#64))] at hmA
        exact hJgen mA ⟨st1, hwf1, hExt1, fperm% hmA⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        fsep_apply [
          ArbAt.mono (p := (z + 40#64)) hExt1, acbAt_pack (p := z), hrepackZ, acbUnPre_to_fail,
          acbSlot_pack (p := (scr + 320#64))] at hmA
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore5_acb h400Le hcap (m := mA) (fperm% hmA)
        exact ⟨hok1, hok2, (hQ 0#64 st1 (.indet, .indet) _ (Or.inl rfl) hwf1 hExt1).2 rfl
          (fperm% hctx)⟩
      · exact absurd rfl hbad
  · wp_unfold; exact hJgen m5 ⟨st, hwf, PoolState.Extends.refl st, hm5c⟩

end

end LeanQbe.T.Examples.Flint.Proofs
