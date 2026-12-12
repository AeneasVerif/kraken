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
  have a := sep_mono (P' := ArbAt sF z vz.1) (fun _ h => ArbAt.mono he1 h)
    (by framecalc using hm : (ArbAt s1 z vz.1 ⋆ _) m)
  have b := sep_mono (P' := ArbAt sF (z + 40#64) vz.2) (fun _ h => ArbAt.mono he2 h)
    (by framecalc using a : (ArbAt s2 (z + 40#64) vz.2 ⋆ _) m)
  have p := acbAt_pack (by framecalc using b : (ArbAt sF z vz.1 ⋆ ArbAt sF (z + 40#64) vz.2 ⋆ _) m)
  exact acbUnPre_to_fail (hrepackZ (m' := m) (by framecalc using p))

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
          (by dsimp only [AcbUnPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (by dsimp only [AcbUnPost, AcbUnRest] at hm'; framecalc using hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (by dsimp only [AcbUnFail, AcbUnRest] at hm'; framecalc using hm')⟩)
      (fun ⟨pool, scr, cap, st, vz, R, hrz, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
        hcore .inplace ctx pool scr res z prec cap st vz R m Q X hprec hrz hwf hcap hpos hfit
          (by dsimp only [AcbUnPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (by dsimp only [AcbUnPost, AcbUnRest] at hm'; framecalc using hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (by dsimp only [AcbUnFail, AcbUnRest] at hm'; framecalc using hm')⟩)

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
          hfit (by dsimp only [AcbUnPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (by dsimp only [AcbUnPost, AcbUnRest] at hm'; framecalc using hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (by dsimp only [AcbUnFail, AcbUnRest] at hm'; framecalc using hm')⟩)
      (fun ⟨hresNz, pool, scr, cap, st, vz, R, hrz, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
        hcore .inplace ctx pool scr res z prec cap st vz R m Q X hprec hresNz hrz hwf hcap hpos
          hfit (by dsimp only [AcbUnPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (by dsimp only [AcbUnPost, AcbUnRest] at hm'; framecalc using hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (by dsimp only [AcbUnFail, AcbUnRest] at hm'; framecalc using hm')⟩)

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
    have h1 := acbSlot_unpack (by framecalc using hm : (AcbSlot res ⋆ _) m)
    have h2 := acbAt_unpack (by framecalc using h1 : (AcbAt st z vz ⋆ _) m)
    refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inl ⟨pool, scr, cap, st, vz.1,
      ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R,
      hwf, hcap, hpos, hfit, by framecalc using h2, fun rc st1 vr1 m1 hrc hwf1 hExt1 =>
      ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩⟩
    · have hz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hm1 : (ArbAt st (z + 40#64) vz.2 ⋆ _) m1)
      have hzp := acbAt_pack (by framecalc using hz2 :
        (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (by dsimp only [AcbUnRest]; framecalc using hzp)
    · have hz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hm1 : (ArbAt st (z + 40#64) vz.2 ⋆ _) m1)
      have hzp := acbAt_pack (by framecalc using hz2 :
        (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) m1)
      have hrp := acbSlot_pack (by framecalc using hzp :
        (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [AcbUnFail, AcbUnRest]; framecalc using hrp)
  | inplace =>
    cases hwfM; dsimp only [AcbUnPre] at hm
    have h1 := acbAt_unpack (by framecalc using hm : (AcbAt st res vz ⋆ _) m)
    refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inr ⟨pool, scr, cap, st, vz.1, ArbAt st (res + 40#64) vz.2 ⋆ R, rfl,
      hwf, hcap, hpos, hfit, by framecalc using h1, fun rc st1 vr1 m1 hrc hwf1 hExt1 =>
      ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩⟩
    · have hs2 := arbAt_to_slot_sep (by framecalc using hm1 : (ArbAt st (res + 40#64) vz.2 ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (by dsimp only [AcbUnRest]; framecalc using hs2)
    · have hs2 := arbAt_to_slot_sep (by framecalc using hm1 : (ArbAt st (res + 40#64) vz.2 ⋆ _) m1)
      have hrp := acbSlot_pack (by framecalc using hs2 :
        (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [AcbUnFail, AcbUnRest]; framecalc using hrp)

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
    have h1 := acbSlot_unpack (by framecalc using hm : (AcbSlot res ⋆ _) m)
    have h2 := acbAt_unpack (by framecalc using h1 : (AcbAt st z vz ⋆ _) m)
    refine wp_call_spec hSinCos ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inr (Or.inl ⟨pool, scr, cap, st, vz.1,
      ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R,
      hresNz, rfl, hwf, hcap, hpos, hfit, by framecalc using h2,
      fun rc st1 vr1 m1 hrc hwf1 hExt1 => ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩)⟩
    · have hz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hm1 : (ArbAt st (z + 40#64) vz.2 ⋆ _) m1)
      have hzp := acbAt_pack (by framecalc using hz2 :
        (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (by dsimp only [AcbUnRest]; framecalc using hzp)
    · have hz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hm1 : (ArbAt st (z + 40#64) vz.2 ⋆ _) m1)
      have hzp := acbAt_pack (by framecalc using hz2 :
        (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) m1)
      have hrp := acbSlot_pack (by framecalc using hzp : (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆
        _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [AcbUnFail, AcbUnRest]; framecalc using hrp)
  | inplace =>
    cases hwfM; dsimp only [AcbUnPre] at hm
    have h1 := acbAt_unpack (by framecalc using hm : (AcbAt st res vz ⋆ _) m)
    refine wp_call_spec hSinCos ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inr (Or.inr (Or.inl ⟨pool, scr, cap, st, vz.1,
      ArbAt st (res + 40#64) vz.2 ⋆ R,
      hresNz, rfl, rfl, hwf, hcap, hpos, hfit, by framecalc using h1,
      fun rc st1 vr1 m1 hrc hwf1 hExt1 => ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩))⟩
    · have hs2 := arbAt_to_slot_sep (by framecalc using hm1 : (ArbAt st (res + 40#64) vz.2 ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (by dsimp only [AcbUnRest]; framecalc using hs2)
    · have hs2 := arbAt_to_slot_sep (by framecalc using hm1 : (ArbAt st (res + 40#64) vz.2 ⋆ _) m1)
      have hrp := acbSlot_pack (by framecalc using hs2 : (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆
        _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [AcbUnFail, AcbUnRest]; framecalc using hrp)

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
    have h1 := acbSlot_unpack (by framecalc using hm : (AcbSlot res ⋆ _) m)
    have h2 := acbAt_unpack (by framecalc using h1 : (AcbAt st z vz ⋆ _) m)
    refine wp_call_spec hSinCos ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inr (Or.inr (Or.inr (Or.inl ⟨pool, scr, cap, st, vz.1,
      ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R,
      rfl, hresNz, hwf, hcap, hpos, hfit, by framecalc using h2,
      fun rc st1 vr1 m1 hrc hwf1 hExt1 => ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩)))⟩
    · have hz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hm1 : (ArbAt st (z + 40#64) vz.2 ⋆ _) m1)
      have hzp := acbAt_pack (by framecalc using hz2 :
        (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (by dsimp only [AcbUnRest]; framecalc using hzp)
    · have hz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hm1 : (ArbAt st (z + 40#64) vz.2 ⋆ _) m1)
      have hzp := acbAt_pack (by framecalc using hz2 :
        (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) m1)
      have hrp := acbSlot_pack (by framecalc using hzp : (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆
        _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [AcbUnFail, AcbUnRest]; framecalc using hrp)
  | inplace =>
    cases hwfM; dsimp only [AcbUnPre] at hm
    have h1 := acbAt_unpack (by framecalc using hm : (AcbAt st res vz ⋆ _) m)
    refine wp_call_spec hSinCos ?_; dsimp only [vals, Arg.val]
    refine ⟨hprec, Or.inr (Or.inr (Or.inr (Or.inr ⟨pool, scr, cap, st, vz.1,
      ArbAt st (res + 40#64) vz.2 ⋆ R,
      rfl, hresNz, rfl, hwf, hcap, hpos, hfit, by framecalc using h1,
      fun rc st1 vr1 m1 hrc hwf1 hExt1 => ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩)))⟩
    · have hs2 := arbAt_to_slot_sep (by framecalc using hm1 : (ArbAt st (res + 40#64) vz.2 ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (by dsimp only [AcbUnRest]; framecalc using hs2)
    · have hs2 := arbAt_to_slot_sep (by framecalc using hm1 : (ArbAt st (res + 40#64) vz.2 ⋆ _) m1)
      have hrp := acbSlot_pack (by framecalc using hs2 : (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆
        _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [AcbUnFail, AcbUnRest]; framecalc using hrp)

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
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (by framecalc using hm :
    (AcbUnPre mode st res z vz ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · have hf := acbUnPre_to_fail (by framecalc using hm : (AcbUnPre mode st res z vz ⋆ _) m)
    unfold AcbUnFail at hf
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (by unfold AcbUnPost; framecalc using hm1)
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    refine wp_call_arbUn_real_mode_prec hArbExp (by omega) hwfM hwf hcap hpos hfit hm
      fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, by framecalc using hm1, fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      have hp := acbAt_pack (by framecalc using hm2 :
        (ArbAt st1 res vr1 ⋆ ArbAt st1 (res + 40#64) (.ball (RatBall.point 0)) ⋆ _) m2)
      refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun w hw _ => ?_) (by unfold AcbUnPost; framecalc using hp)
      rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
        cComplexExp_real_eq hT]
      exact ⟨hvr1 w.1 hw.1 trivial, arbVal_contains_zero_point⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
      · exact absurd rfl hbad
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (by unfold AcbCtxPtrs at hmz; framecalc using hmz)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht0 fun ea ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht1 fun sb ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht2 fun cb ok3 m3 h3T h3F ht3 => ?_
  refine wp_join0_same (ok3 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht3
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m3) (by framecalc using hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m3 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (by framecalc using hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hp)⟩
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
    have hc := acb_carve3_arb (by framecalc using hm3 : (region scr 120 ⋆ _) m3)
    have hz := acbAt_unpack (by framecalc using hc : (AcbAt st z vz ⋆ _) m3)
    unfold AcbCtxPtrs; framecalc using hz
  wp_unfold
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 120#64) (cap - 120) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
        AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore3_arb h120Le hcap (m := mF) (by framecalc using hmF)
    exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
      (by framecalc using hctx)⟩
  intro Jcf hJcf
  refine wp_call_spec hArbExp ?_; dsimp only [vals, Arg.val]
  refine ⟨bv64_toNat_add_le (k := 12) (by omega) (by decide),
    Or.inl ⟨pool, scr + 120#64, cap - 120, st, vz.1, _, hwf, hcapSub, hposSub, hfitSub,
      by framecalc using hm3c, fun _ st1 vea mA _ hwf1 hExt1 => ⟨fun h1 hea hmA => ?_, fun h0 hmA =>
        ?_⟩⟩⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    have hAz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
      (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
    wp_unfold
    refine wp_call_spec hArbSinCos ?_; dsimp only [vals, Arg.val]
    refine ⟨bv64_toNat_add_le (k := 12) (by omega) (by decide),
      Or.inl ⟨pool, scr + 120#64, cap - 120, st1, vz.2, _,
        scr_off_ne_zero hpos hfit (by omega), scr_off_ne_zero hpos hfit (by omega),
        hwf1, hcapSub, hposSub, hfitSub, by framecalc using hAz2,
        fun _ st2 vsb vcb mB _ hwf2 hExt2 => ⟨fun h2 hsc hmB => ?_, fun h0 hmB => ?_⟩⟩⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      have hBz1 := sep_mono (P' := ArbAt st2 z vz.1) (fun _ h => ArbAt.mono hExt2 h)
        (by framecalc using hmB : (ArbAt st1 z vz.1 ⋆ _) mB)
      have hBzp := acbUnPre_to_fail (hrepackZ (m' := mB) (by
        have p := acbAt_pack (by framecalc using hBz1 :
          (ArbAt st2 z vz.1 ⋆ ArbAt st2 (z + 40#64) vz.2 ⋆ _) mB)
        framecalc using p))
      unfold AcbUnFail at hBzp
      have hBrs := acbSlot_unpack (by framecalc using hBzp : (AcbSlot res ⋆ _) mB)
      have hBea := sep_mono (P' := ArbAt st2 scr vea) (fun _ h => ArbAt.mono hExt2 h)
        (by framecalc using hBrs : (ArbAt st1 scr vea ⋆ _) mB)
      refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 120#64, cap - 120, st2, vea, vcb, _, hwf2, hcapSub, hposSub, hfitSub,
        by framecalc using hBea, fun _ st3 vr1 mC _ hwf3 hExt3 => ⟨fun h3 hvr1 hmC => ?_,
          fun h0 hmC => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        have hCsb := sep_mono (P' := ArbAt st3 (scr + 40#64) vsb) (fun _ h => ArbAt.mono hExt3 h)
          (by framecalc using hmC : (ArbAt st2 (scr + 40#64) vsb ⋆ _) mC)
        wp_unfold
        refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 120#64, cap - 120, st3, vea, vsb, _, hwf3, hcapSub, hposSub, hfitSub,
          by framecalc using hCsb, fun _ st4 vr2 mD _ hwf4 hExt4 => ⟨fun h4 hvr2 hmD => ?_,
            fun h0 hmD => ?_⟩⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          wp_unfold
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          have hD1 := sep_mono (P' := ArbAt st4 res vr1) (fun _ h => ArbAt.mono hExt4 h)
            (by framecalc using hmD : (ArbAt st3 res vr1 ⋆ _) mD)
          have hDrest := acbUnRest_mono (PoolState.Extends.trans hExt3 hExt4)
            (by framecalc using hD1 : (AcbUnRest mode st2 z vz ⋆ _) mD)
          have hDresP := acbAt_pack (by framecalc using hDrest :
            (ArbAt st4 res vr1 ⋆ ArbAt st4 (res + 40#64) vr2 ⋆ _) mD)
          have s1 := arbAt_to_slot_sep (by framecalc using hDresP : (ArbAt st4 scr vea ⋆ _) mD)
          have s2 := arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st4 (scr + 40#64) vsb ⋆
            _) mD)
          have s3 := arbAt_to_slot_sep (by framecalc using s2 : (ArbAt st3 (scr + 80#64) vcb ⋆
            _) mD)
          obtain ⟨hok1, hok2, hctx⟩ :=
            acb_restore3_arb h120Le hcap (m := mD) (by framecalc using s3)
          exact ⟨hok1, hok2, (hQ 1#64 st4 (vr1, vr2) _ (Or.inr rfl) hwf4 hExt04).1 rfl
            (fun w hw _ => ⟨hvr1 _ _ (hea w.1 hw.1 trivial) (hsc w.2 hw.2).2 trivial,
              hvr2 _ _ (hea w.1 hw.1 trivial) (hsc w.2 hw.2).1 trivial⟩)
            (by unfold AcbUnPost; framecalc using hctx)⟩
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hD1 := arbAt_to_slot_sep (by framecalc using hmD : (ArbAt st3 res vr1 ⋆ _) mD)
            have hDrest := acbUnRest_mono (PoolState.Extends.trans hExt3 hExt4)
              (by framecalc using hD1 : (AcbUnRest mode st2 z vz ⋆ _) mD)
            have hDresS := acbSlot_pack (by framecalc using hDrest : (ArbSlot res ⋆
              ArbSlot (res + 40#64) ⋆ _) mD)
            have s1 := arbAt_to_slot_sep (by framecalc using hDresS : (ArbAt st4 scr vea ⋆ _) mD)
            have s2 := arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st4 (scr + 40#64) vsb ⋆
              _) mD)
            have s3 := arbAt_to_slot_sep (by framecalc using s2 : (ArbAt st3 (scr + 80#64) vcb ⋆
              _) mD)
            exact hJcf mD ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4,
              by unfold AcbUnFail; framecalc using s3⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hCrest := acbUnRest_mono hExt3 (by framecalc using hmC : (AcbUnRest mode st2 z vz ⋆
            _) mC)
          have hCresS := acbSlot_pack (by framecalc using hCrest : (ArbSlot res ⋆
            ArbSlot (res + 40#64) ⋆ _) mC)
          have s1 := arbAt_to_slot_sep (by framecalc using hCresS : (ArbAt st3 scr vea ⋆ _) mC)
          have s2 := arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st2 (scr + 40#64) vsb ⋆
            _) mC)
          have s3 := arbAt_to_slot_sep (by framecalc using s2 : (ArbAt st3 (scr + 80#64) vcb ⋆
            _) mC)
          exact hJcf mC ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3,
            by unfold AcbUnFail; framecalc using s3⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hBz1 := sep_mono (P' := ArbAt st2 z vz.1) (fun _ h => ArbAt.mono hExt2 h)
          (by framecalc using hmB : (ArbAt st1 z vz.1 ⋆ _) mB)
        have hBzp := acbUnPre_to_fail (hrepackZ (m' := mB) (by
          have p := acbAt_pack (by framecalc using hBz1 :
            (ArbAt st2 z vz.1 ⋆ ArbAt st2 (z + 40#64) vz.2 ⋆ _) mB)
          framecalc using p))
        have s1 := arbAt_to_slot_sep (by framecalc using hBzp : (ArbAt st1 scr vea ⋆ _) mB)
        exact hJcf mB ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, by framecalc using s1⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have hAz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
      have hAzp := acbUnPre_to_fail (hrepackZ (m' := mA) (by
        have p := acbAt_pack (by framecalc using hAz2 :
          (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) mA)
        framecalc using p))
      exact hJcf mA ⟨st1, hwf1, hExt1, by framecalc using hAzp⟩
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
    have hf := acbUnPre_to_fail (by framecalc using hm : (AcbUnPre mode st res z vz ⋆ _) m)
    unfold AcbUnFail at hf
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (by unfold AcbUnPost; framecalc using hm1)
  intro Jind hJind
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (by framecalc using hm :
    (AcbUnPre mode st res z vz ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only; fbranch _hf0 _hfNz; · wp_unfold; exact hJind trivial
  wp_unfold
  refine ⟨pool, acbCtxPtrs_load_pool (by framecalc using hm), ?_⟩
  refine wp_call_spec hAcbCz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆ region scr cap ⋆ Rz ⋆ R, hwf,
    by unfold AcbCtxPtrs at hmz; framecalc using hmz, fun _ _ _ => ?_⟩
  dsimp only; fbranch _hczNz _hczZ; · wp_unfold; exact hJind trivial
  -- Real positive fast path (`acb_is_real(z) && arb_is_positive(ctx->pool, &z->real)`)
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
      acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
    have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
      (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
      (by unfold AcbCtxPtrs at hmz; framecalc using hmz)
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
      obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m5) (by framecalc using hmF)
      have hp := acbUnPre_to_fail (hrepackZ
        (m' := storeMem (storeMem m5 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
        (by framecalc using hctx))
      exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
        (PoolState.Extends.refl st)).2 rfl (by framecalc using hp)⟩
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
      have hc := acb_carve5_arb (by framecalc using hm5 : (region scr 200 ⋆ _) m5)
      have hz := acbAt_unpack (by framecalc using hc : (AcbAt st z vz ⋆ _) m5)
      unfold AcbCtxPtrs; framecalc using hz
    wp_unfold
    refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
        (AcbCtxPtrs ctx pool stF (scr + 200#64) (cap - 200) ⋆
          ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
          ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆
          AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
    · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
      obtain ⟨hok1, hok2, hctx⟩ := acb_restore5_arb h200Le hcap (m := mF) (by framecalc using hmF)
      exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
        (by framecalc using hctx)⟩
    intro Jcf hJcf
    refine wp_call_spec hArbSqr ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 200#64, cap - 200, st, vz.1, _, hwf, hcapSub, hposSub, hfitSub,
      by framecalc using hm5c, fun _ st1 va2 mA _ hwf1 hExt1 => ⟨fun h1 ha2 hmA => ?_, fun h0 hmA =>
        ?_⟩⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      have hAz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
      wp_unfold
      refine wp_call_spec hArbSqr ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 200#64, cap - 200, st1, vz.2, _, hwf1, hcapSub, hposSub, hfitSub,
        by framecalc using hAz2, fun _ st2 vb2 mB _ hwf2 hExt2 => ⟨fun h2 hb2 hmB => ?_,
          fun h0 hmB => ?_⟩⟩
      · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt02 := PoolState.Extends.trans hExt1 hExt2
        have hBa2 := sep_mono (P' := ArbAt st2 scr va2) (fun _ h => ArbAt.mono hExt2 h)
          (by framecalc using hmB : (ArbAt st1 scr va2 ⋆ _) mB)
        refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 200#64, cap - 200, st2, va2, vb2, _, hwf2, hcapSub, hposSub, hfitSub,
          by framecalc using hBa2, fun _ st3 vm2 mC _ hwf3 hExt3 => ⟨fun h3 hm2v hmC => ?_,
            fun h0 hmC => ?_⟩⟩
        · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt03 := PoolState.Extends.trans hExt02 hExt3
          refine wp_call_spec hArbLog ?_; dsimp only [vals, Arg.val]
          refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
            Or.inl ⟨pool, scr + 200#64, cap - 200, st3, vm2, _, hwf3, hcapSub, hposSub, hfitSub,
              by framecalc using hmC, fun _ st4 vre mD _ hwf4 hExt4 => ⟨fun h4 hre hmD => ?_,
                fun h0 hmD => ?_⟩⟩⟩
          · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt04 := PoolState.Extends.trans hExt03 hExt4
            have hDz1 := sep_mono (P' := ArbAt st4 z vz.1)
              (fun _ h =>
                ArbAt.mono (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)) h)
              (by framecalc using hmD : (ArbAt st1 z vz.1 ⋆ _) mD)
            have hDz2 := sep_mono (P' := ArbAt st4 (z + 40#64) vz.2)
              (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt3 hExt4) h)
              (by framecalc using hDz1 : (ArbAt st2 (z + 40#64) vz.2 ⋆ _) mD)
            have hDzp := acbAt_pack (by framecalc using hDz2 :
              (ArbAt st4 z vz.1 ⋆ ArbAt st4 (z + 40#64) vz.2 ⋆ _) mD)
            refine wp_call_spec hAcbArg ?_; dsimp only [vals, Arg.val]
            refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
              pool, scr + 200#64, cap - 200, st4, vz, _, hwf4, hcapSub, hposSub, hfitSub,
              by framecalc using hDzp, fun _ st5 vim mE _ hwf5 hExt5 => ⟨fun h5 him hmE => ?_,
                fun h0 hmE => ?_⟩⟩
            · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
              have hExt05 := PoolState.Extends.trans hExt04 hExt5
              have hEre := sep_mono (P' := ArbAt st5 (scr + 120#64) vre) (fun _ h =>
                ArbAt.mono hExt5 h)
                (by framecalc using hmE : (ArbAt st4 (scr + 120#64) vre ⋆ _) mE)
              wp_unfold
              refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
              refine ⟨st5, vre, _, rfl, hwf5, by framecalc using hEre, fun vre2 mF hre2 hmF => ?_⟩
              dsimp only
              have hFzp := acbUnPre_to_fail (hrepackZ (m' := mF) (by framecalc using hmF))
              unfold AcbUnFail at hFzp
              have hFrs := acbSlot_unpack (by framecalc using hFzp : (AcbSlot res ⋆ _) mF)
              have s1 := arbAt_to_slot_sep (by framecalc using hFrs : (ArbAt st3 scr va2 ⋆ _) mF)
              have s2 := arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st3 (scr + 40#64) vb2 ⋆
                _) mF)
              have s3 := arbAt_to_slot_sep (by framecalc using s2 : (ArbAt st4 (scr + 80#64) vm2 ⋆
                _) mF)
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
                    acb_restore5_arb h200Le hcap (m := mX) (by framecalc using hm0)
                  exact ⟨hok1, hok2, (hQ 0#64 stX vr _ (Or.inl rfl) hwfX hExtX).2 rfl
                    (by framecalc using hctx)⟩
                · obtain ⟨hvr, hmOk⟩ := h1X rfl
                  obtain ⟨hok1, hok2, hctx⟩ :=
                    acb_restore5_arb h200Le hcap (m := mX) (by framecalc using hmOk)
                  exact ⟨hok1, hok2, (hQ 1#64 stX vr _ (Or.inr rfl) hwfX hExtX).1 rfl hvr
                    (by framecalc using hctx)⟩
              · refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
                refine ⟨pool, scr + 200#64, cap - 200, st5, vre2, _, hwf5, hcapSub, hposSub,
                  hfitSub,
                  by framecalc using s3, fun _ st6 vr1 mG _ hwf6 hExt6 => ⟨fun h6 hvr1 hmG => ?_,
                    fun h0 hmG => ?_⟩⟩
                · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
                  have hExt06 := PoolState.Extends.trans hExt05 hExt6
                  have hGim := sep_mono (P' := ArbAt st6 (scr + 160#64) vim) (fun _ h =>
                    ArbAt.mono hExt6 h)
                    (by framecalc using hmG : (ArbAt st5 (scr + 160#64) vim ⋆ _) mG)
                  wp_unfold
                  refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, scr + 200#64, cap - 200, st6, vim, _, hwf6, hcapSub, hposSub,
                    hfitSub,
                    by framecalc using hGim, fun _ st7 vr2 mH _ hwf7 hExt7 => ⟨fun h7 hvr2 hmH =>
                      ?_, fun h0 hmH => ?_⟩⟩
                  · subst h7; fbranch hbad _h; · exact absurd hbad (by decide)
                    wp_unfold
                    have hExt07 := PoolState.Extends.trans hExt06 hExt7
                    have hH1 := sep_mono (P' := ArbAt st7 res vr1) (fun _ h => ArbAt.mono hExt7 h)
                      (by framecalc using hmH : (ArbAt st6 res vr1 ⋆ _) mH)
                    have hHrest := acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7)
                      (by framecalc using hH1 : (AcbUnRest mode st5 z vz ⋆ _) mH)
                    have hHresP := acbAt_pack (by framecalc using hHrest :
                      (ArbAt st7 res vr1 ⋆ ArbAt st7 (res + 40#64) vr2 ⋆ _) mH)
                    have s4 := arbAt_to_slot_sep (by framecalc using hHresP :
                      (ArbAt st6 (scr + 120#64) vre2 ⋆ _) mH)
                    have s5 := arbAt_to_slot_sep (by framecalc using s4 :
                      (ArbAt st7 (scr + 160#64) vim ⋆ _) mH)
                    refine hJ 1#64 mH ⟨st7, (vr1, vr2), Or.inr rfl, hwf7, hExt07,
                      fun _ => ⟨fun w hw hwne => ?_, by unfold AcbUnPost; framecalc using s5⟩,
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
                      have hH1 := arbAt_to_slot_sep (by framecalc using hmH : (ArbAt st6 res vr1 ⋆
                        _) mH)
                      have hHrest := acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7)
                        (by framecalc using hH1 : (AcbUnRest mode st5 z vz ⋆ _) mH)
                      have hHresS := acbSlot_pack (by framecalc using hHrest : (ArbSlot res ⋆
                        ArbSlot (res + 40#64) ⋆ _) mH)
                      have s4 := arbAt_to_slot_sep (by framecalc using hHresS :
                        (ArbAt st6 (scr + 120#64) vre2 ⋆ _) mH)
                      have s5 := arbAt_to_slot_sep (by framecalc using s4 :
                        (ArbAt st7 (scr + 160#64) vim ⋆ _) mH)
                      exact hJ 0#64 mH ⟨st7, (.indet, .indet), Or.inl rfl, hwf7,
                        PoolState.Extends.trans hExt06 hExt7, fun h => absurd h (by decide),
                        fun _ => by unfold AcbUnFail; framecalc using s5⟩
                    · exact absurd rfl hbad
                · subst h0; fbranch _h hbad
                  · wp_unfold
                    have hGrest := acbUnRest_mono hExt6 (by framecalc using hmG :
                      (AcbUnRest mode st5 z vz ⋆ _) mG)
                    have hGresS := acbSlot_pack (by framecalc using hGrest : (ArbSlot res ⋆
                      ArbSlot (res + 40#64) ⋆ _) mG)
                    have s4 := arbAt_to_slot_sep (by framecalc using hGresS :
                      (ArbAt st6 (scr + 120#64) vre2 ⋆ _) mG)
                    have s5 := arbAt_to_slot_sep (by framecalc using s4 :
                      (ArbAt st5 (scr + 160#64) vim ⋆ _) mG)
                    exact hJ 0#64 mG ⟨st6, (.indet, .indet), Or.inl rfl, hwf6,
                      PoolState.Extends.trans hExt05 hExt6, fun h => absurd h (by decide),
                      fun _ => by unfold AcbUnFail; framecalc using s5⟩
                  · exact absurd rfl hbad
            · subst h0; fbranch _h hbad
              · wp_unfold
                have hEzp := acbUnPre_to_fail (hrepackZ (m' := mE) (by framecalc using hmE))
                have s1 := arbAt_to_slot_sep (by framecalc using hEzp : (ArbAt st3 scr va2 ⋆ _) mE)
                have s2 := arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st3 (scr + 40#64) vb2 ⋆
                  _) mE)
                have s3 := arbAt_to_slot_sep (by framecalc using s2 : (ArbAt st4 (scr + 80#64) vm2 ⋆
                  _) mE)
                have s4 := arbAt_to_slot_sep (by framecalc using s3 :
                  (ArbAt st4 (scr + 120#64) vre ⋆ _) mE)
                exact hJcf mE ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5,
                  by framecalc using s4⟩
              · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hDz1 := sep_mono (P' := ArbAt st4 z vz.1)
                (fun _ h => ArbAt.mono
                  (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)) h)
                (by framecalc using hmD : (ArbAt st1 z vz.1 ⋆ _) mD)
              have hDz2 := sep_mono (P' := ArbAt st4 (z + 40#64) vz.2)
                (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt3 hExt4) h)
                (by framecalc using hDz1 : (ArbAt st2 (z + 40#64) vz.2 ⋆ _) mD)
              have hDzp := acbUnPre_to_fail (hrepackZ (m' := mD) (by
                have p := acbAt_pack (by framecalc using hDz2 : (ArbAt st4 z vz.1 ⋆
                  ArbAt st4 (z + 40#64) vz.2 ⋆ _) mD)
                framecalc using p))
              have s1 := arbAt_to_slot_sep (by framecalc using hDzp : (ArbAt st3 scr va2 ⋆ _) mD)
              have s2 := arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st3 (scr + 40#64) vb2 ⋆
                _) mD)
              have s3 := arbAt_to_slot_sep (by framecalc using s2 : (ArbAt st4 (scr + 80#64) vm2 ⋆
                _) mD)
              exact hJcf mD ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4, by framecalc using s3⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hCz1 := sep_mono (P' := ArbAt st3 z vz.1)
              (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt2 hExt3) h)
              (by framecalc using hmC : (ArbAt st1 z vz.1 ⋆ _) mC)
            have hCz2 := sep_mono (P' := ArbAt st3 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt3 h)
              (by framecalc using hCz1 : (ArbAt st2 (z + 40#64) vz.2 ⋆ _) mC)
            have hCzp := acbUnPre_to_fail (hrepackZ (m' := mC) (by
              have p := acbAt_pack (by framecalc using hCz2 : (ArbAt st3 z vz.1 ⋆
                ArbAt st3 (z + 40#64) vz.2 ⋆ _) mC)
              framecalc using p))
            have s1 := arbAt_to_slot_sep (by framecalc using hCzp : (ArbAt st3 scr va2 ⋆ _) mC)
            have s2 := arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st3 (scr + 40#64) vb2 ⋆
              _) mC)
            exact hJcf mC ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3, by framecalc using s2⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hBz1 := sep_mono (P' := ArbAt st2 z vz.1) (fun _ h => ArbAt.mono hExt2 h)
            (by framecalc using hmB : (ArbAt st1 z vz.1 ⋆ _) mB)
          have hBzp := acbUnPre_to_fail (hrepackZ (m' := mB) (by
            have p := acbAt_pack (by framecalc using hBz1 : (ArbAt st2 z vz.1 ⋆
              ArbAt st2 (z + 40#64) vz.2 ⋆ _) mB)
            framecalc using p))
          have s1 := arbAt_to_slot_sep (by framecalc using hBzp : (ArbAt st1 scr va2 ⋆ _) mB)
          exact hJcf mB ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, by framecalc using s1⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hAz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
          (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
        have hAzp := acbUnPre_to_fail (hrepackZ (m' := mA) (by
          have p := acbAt_pack (by framecalc using hAz2 : (ArbAt st1 z vz.1 ⋆
            ArbAt st1 (z + 40#64) vz.2 ⋆ _) mA)
          framecalc using p))
        exact hJcf mA ⟨st1, hwf1, hExt1, by framecalc using hAzp⟩
      · exact absurd rfl hbad
  intro Jgen hJgen
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    wp_unfold
    refine ⟨pool, acbCtxPtrs_load_pool (by framecalc using hm), ?_⟩
    have hmzu := acbAt_unpack (by framecalc using hmz : (AcbAt st z vz ⋆ _) m)
    refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.1, _, hwf, by unfold AcbCtxPtrs at hmzu; framecalc using hmzu, ?_⟩
    dsimp only
    fbranch hposNz _hposZ
    · have hreP : vz.1.isStrictlyPos = true := bool_true_of_ite64_ne_zero hposNz
      refine wp_call_arbUn_real_mode_prec hArbLog (by omega) hwfM hwf hcap hpos hfit hm
        fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
      · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
        wp_unfold
        refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, _, hwf1, by framecalc using hm1, fun m2 hm2 => ?_⟩
        dsimp only; wp_unfold
        have hp := acbAt_pack (by framecalc using hm2 :
          (ArbAt st1 res vr1 ⋆ ArbAt st1 (res + 40#64) (.ball (RatBall.point 0)) ⋆ _) m2)
        refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
          (fun w hw _ => ?_) (by unfold AcbUnPost; framecalc using hp)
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
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (by framecalc using hm :
    (AcbUnPre mode st res z vz ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · have hf := acbUnPre_to_fail (by framecalc using hm : (AcbUnPre mode st res z vz ⋆ _) m)
    unfold AcbUnFail at hf
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (by unfold AcbUnPost; framecalc using hm1)
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    refine wp_call_arbSinOnly_mode hArbSinCos (by omega) hresNz hwfM hwf hcap hpos hfit hm
      fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, by framecalc using hm1, fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      have hp := acbAt_pack (by framecalc using hm2 :
        (ArbAt st1 res vr1 ⋆ ArbAt st1 (res + 40#64) (.ball (RatBall.point 0)) ⋆ _) m2)
      refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun w hw _ => ?_) (by unfold AcbUnPost; framecalc using hp)
      rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
        cComplexSin_real_eq hT]
      exact ⟨hvr1 w.1 hw.1, arbVal_contains_zero_point⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
      · exact absurd rfl hbad
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (by unfold AcbCtxPtrs at hmz; framecalc using hmz)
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
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m6) (by framecalc using hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m6 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (by framecalc using hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hp)⟩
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
    have hc := acb_carve6_arb (by framecalc using hm6 : (region scr 240 ⋆ _) m6)
    have hz := acbAt_unpack (by framecalc using hc : (AcbAt st z vz ⋆ _) m6)
    unfold AcbCtxPtrs; framecalc using hz
  wp_unfold
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 240#64) (cap - 240) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
        ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆
        AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore6_arb h240Le hcap (m := mF) (by framecalc using hmF)
    exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
      (by framecalc using hctx)⟩
  intro Jcf hJcf
  have hscrNz : scr ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0; change scr.toNat = 0 at this; omega
  refine wp_call_spec hArbSinCos ?_; dsimp only [vals, Arg.val]
  refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
    Or.inl ⟨pool, scr + 240#64, cap - 240, st, vz.1, _, hscrNz,
      scr_off_ne_zero hpos hfit (by omega),
      hwf, hcapSub, hposSub, hfitSub, by framecalc using hm6c,
      fun _ st1 vsa vca mA _ hwf1 hExt1 => ⟨fun h1 hsc hmA => ?_, fun h0 hmA => ?_⟩⟩⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    have hAz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
      (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
    wp_unfold
    refine wp_call_spec hArbExp ?_; dsimp only [vals, Arg.val]
    refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
      Or.inl ⟨pool, scr + 240#64, cap - 240, st1, vz.2, _, hwf1, hcapSub, hposSub, hfitSub,
        by framecalc using hAz2, fun _ st2 veb mB _ hwf2 hExt2 => ⟨fun h2 heb hmB => ?_,
          fun h0 hmB => ?_⟩⟩⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      refine wp_call_spec hArbInv ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 240#64, cap - 240, st2, veb, _, hwf2, hcapSub, hposSub, hfitSub,
        by framecalc using hmB, fun _ st3 vemb mC _ hwf3 hExt3 => ⟨fun h3 hemb hmC => ?_,
          fun h0 hmC => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 240#64, cap - 240, st3, veb, vemb, _, hwf3, hcapSub, hposSub, hfitSub,
          by framecalc using hmC, fun _ st4 vch0 mD _ hwf4 hExt4 => ⟨fun h4 hch0 hmD => ?_,
            fun h0 hmD => ?_⟩⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          refine wp_call_spec hArbSub ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scr + 240#64, cap - 240, st4, veb, vemb, _, hwf4, hcapSub, hposSub, hfitSub,
            by framecalc using hmD, fun _ st5 vsh0 mE _ hwf5 hExt5 => ⟨fun h5 hsh0 hmE => ?_,
              fun h0 hmE => ?_⟩⟩
          · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt05 := PoolState.Extends.trans hExt04 hExt5
            have hExt15 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
              (PoolState.Extends.trans hExt4 hExt5))
            have hExt25 := PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5)
            have hEch := sep_mono (P' := ArbAt st5 (scr + 160#64) vch0) (fun _ h =>
              ArbAt.mono hExt5 h)
              (by framecalc using hmE : (ArbAt st4 (scr + 160#64) vch0 ⋆ _) mE)
            wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vch0, _, rfl, hwf5, by framecalc using hEch, fun vch mF hch hmF => ?_⟩
            dsimp only; wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vsh0, _, rfl, hwf5, by framecalc using hmF, fun vsh mG hsh hmG => ?_⟩
            dsimp only
            have hGz1 := sep_mono (P' := ArbAt st5 z vz.1) (fun _ h => ArbAt.mono hExt15 h)
              (by framecalc using hmG : (ArbAt st1 z vz.1 ⋆ _) mG)
            have hGz2 := sep_mono (P' := ArbAt st5 (z + 40#64) vz.2) (fun _ h =>
              ArbAt.mono hExt25 h)
              (by framecalc using hGz1 : (ArbAt st2 (z + 40#64) vz.2 ⋆ _) mG)
            have hGzp := acbUnPre_to_fail (hrepackZ (m' := mG) (by
              have p := acbAt_pack (by framecalc using hGz2 : (ArbAt st5 z vz.1 ⋆
                ArbAt st5 (z + 40#64) vz.2 ⋆ _) mG)
              framecalc using p))
            unfold AcbUnFail at hGzp
            have hGrs := acbSlot_unpack (by framecalc using hGzp : (AcbSlot res ⋆ _) mG)
            have hGsa := sep_mono (P' := ArbAt st5 scr vsa) (fun _ h => ArbAt.mono hExt15 h)
              (by framecalc using hGrs : (ArbAt st1 scr vsa ⋆ _) mG)
            have hGca := sep_mono (P' := ArbAt st5 (scr + 40#64) vca) (fun _ h =>
              ArbAt.mono hExt15 h)
              (by framecalc using hGsa : (ArbAt st1 (scr + 40#64) vca ⋆ _) mG)
            have s3 := arbAt_to_slot_sep (by framecalc using hGca : (ArbAt st5 (scr + 80#64) veb ⋆
              _) mG)
            have s4 := arbAt_to_slot_sep (by framecalc using s3 : (ArbAt st5 (scr + 120#64) vemb ⋆
              _) mG)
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
                  acb_restore6_arb h240Le hcap (m := mX) (by framecalc using hm0)
                exact ⟨hok1, hok2, (hQ 0#64 stX vr _ (Or.inl rfl) hwfX hExtX).2 rfl
                  (by framecalc using hctx)⟩
              · obtain ⟨hvr, hmOk⟩ := h1X rfl
                obtain ⟨hok1, hok2, hctx⟩ :=
                  acb_restore6_arb h240Le hcap (m := mX) (by framecalc using hmOk)
                exact ⟨hok1, hok2, (hQ 1#64 stX vr _ (Or.inr rfl) hwfX hExtX).1 rfl
                  (fun w hw _ => hvr w hw) (by framecalc using hctx)⟩
            · refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, scr + 240#64, cap - 240, st5, vsa, vch, _, hwf5, hcapSub, hposSub,
                hfitSub,
                by framecalc using s4, fun _ st6 vr1 mH _ hwf6 hExt6 => ⟨fun h6 hvr1 hmH => ?_,
                  fun h0 hmH => ?_⟩⟩
              · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
                have hExt06 := PoolState.Extends.trans hExt05 hExt6
                have hHca := sep_mono (P' := ArbAt st6 (scr + 40#64) vca) (fun _ h =>
                  ArbAt.mono hExt6 h)
                  (by framecalc using hmH : (ArbAt st5 (scr + 40#64) vca ⋆ _) mH)
                have hHsh := sep_mono (P' := ArbAt st6 (scr + 200#64) vsh) (fun _ h =>
                  ArbAt.mono hExt6 h)
                  (by framecalc using hHca : (ArbAt st5 (scr + 200#64) vsh ⋆ _) mH)
                wp_unfold
                refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
                refine ⟨pool, scr + 240#64, cap - 240, st6, vca, vsh, _, hwf6, hcapSub, hposSub,
                  hfitSub,
                  by framecalc using hHsh, fun _ st7 vr2 mI _ hwf7 hExt7 => ⟨fun h7 hvr2 hmI => ?_,
                    fun h0 hmI => ?_⟩⟩
                · subst h7; fbranch hbad _h; · exact absurd hbad (by decide)
                  wp_unfold
                  have hExt07 := PoolState.Extends.trans hExt06 hExt7
                  have hI1 := sep_mono (P' := ArbAt st7 res vr1) (fun _ h => ArbAt.mono hExt7 h)
                    (by framecalc using hmI : (ArbAt st6 res vr1 ⋆ _) mI)
                  have hIrest := acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7)
                    (by framecalc using hI1 : (AcbUnRest mode st5 z vz ⋆ _) mI)
                  have hIresP := acbAt_pack (by framecalc using hIrest :
                    (ArbAt st7 res vr1 ⋆ ArbAt st7 (res + 40#64) vr2 ⋆ _) mI)
                  have u1 := arbAt_to_slot_sep (by framecalc using hIresP : (ArbAt st6 scr vsa ⋆
                    _) mI)
                  have u2 := arbAt_to_slot_sep (by framecalc using u1 :
                    (ArbAt st7 (scr + 40#64) vca ⋆ _) mI)
                  have u5 := arbAt_to_slot_sep (by framecalc using u2 :
                    (ArbAt st6 (scr + 160#64) vch ⋆ _) mI)
                  have u6 := arbAt_to_slot_sep (by framecalc using u5 :
                    (ArbAt st7 (scr + 200#64) vsh ⋆ _) mI)
                  refine hJ 1#64 mI ⟨st7, (vr1, vr2), Or.inr rfl, hwf7, hExt07,
                    fun _ => ⟨fun w hw => ?_, by unfold AcbUnPost; framecalc using u6⟩,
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
                    have hI1 := arbAt_to_slot_sep (by framecalc using hmI : (ArbAt st6 res vr1 ⋆
                      _) mI)
                    have hIrest := acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7)
                      (by framecalc using hI1 : (AcbUnRest mode st5 z vz ⋆ _) mI)
                    have hIresS := acbSlot_pack (by framecalc using hIrest : (ArbSlot res ⋆
                      ArbSlot (res + 40#64) ⋆ _) mI)
                    have u1 := arbAt_to_slot_sep (by framecalc using hIresS : (ArbAt st6 scr vsa ⋆
                      _) mI)
                    have u2 := arbAt_to_slot_sep (by framecalc using u1 :
                      (ArbAt st7 (scr + 40#64) vca ⋆ _) mI)
                    have u5 := arbAt_to_slot_sep (by framecalc using u2 :
                      (ArbAt st6 (scr + 160#64) vch ⋆ _) mI)
                    have u6 := arbAt_to_slot_sep (by framecalc using u5 :
                      (ArbAt st7 (scr + 200#64) vsh ⋆ _) mI)
                    exact hJ 0#64 mI ⟨st7, (.indet, .indet), Or.inl rfl, hwf7,
                      PoolState.Extends.trans hExt06 hExt7, fun h => absurd h (by decide),
                      fun _ => by unfold AcbUnFail; framecalc using u6⟩
                  · exact absurd rfl hbad
              · subst h0; fbranch _h hbad
                · wp_unfold
                  have hHrest := acbUnRest_mono hExt6 (by framecalc using hmH :
                    (AcbUnRest mode st5 z vz ⋆ _) mH)
                  have hHresS := acbSlot_pack (by framecalc using hHrest : (ArbSlot res ⋆
                    ArbSlot (res + 40#64) ⋆ _) mH)
                  have u1 := arbAt_to_slot_sep (by framecalc using hHresS : (ArbAt st6 scr vsa ⋆
                    _) mH)
                  have u2 := arbAt_to_slot_sep (by framecalc using u1 :
                    (ArbAt st5 (scr + 40#64) vca ⋆ _) mH)
                  have u5 := arbAt_to_slot_sep (by framecalc using u2 :
                    (ArbAt st6 (scr + 160#64) vch ⋆ _) mH)
                  have u6 := arbAt_to_slot_sep (by framecalc using u5 :
                    (ArbAt st5 (scr + 200#64) vsh ⋆ _) mH)
                  exact hJ 0#64 mH ⟨st6, (.indet, .indet), Or.inl rfl, hwf6,
                    PoolState.Extends.trans hExt05 hExt6,
                    fun h => absurd h (by decide), fun _ => by unfold AcbUnFail; framecalc using u6⟩
                · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hEzp := acb_trans_repack_z_fail
                (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
                  (PoolState.Extends.trans hExt4 hExt5)))
                (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5))
                hrepackZ (m := mE) (by framecalc using hmE)
              have u1 := arbAt_to_slot_sep (by framecalc using hEzp : (ArbAt st1 scr vsa ⋆ _) mE)
              have u2 := arbAt_to_slot_sep (by framecalc using u1 : (ArbAt st1 (scr + 40#64) vca ⋆
                _) mE)
              have u3 := arbAt_to_slot_sep (by framecalc using u2 : (ArbAt st5 (scr + 80#64) veb ⋆
                _) mE)
              have u4 := arbAt_to_slot_sep (by framecalc using u3 : (ArbAt st5 (scr + 120#64) vemb ⋆
                _) mE)
              have u5 := arbAt_to_slot_sep (by framecalc using u4 : (ArbAt st4 (scr + 160#64) vch0 ⋆
                _) mE)
              exact hJcf mE ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5, by framecalc using u5⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hDzp := acb_trans_repack_z_fail
              (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4))
              (PoolState.Extends.trans hExt3 hExt4) hrepackZ (m := mD) (by framecalc using hmD)
            have u1 := arbAt_to_slot_sep (by framecalc using hDzp : (ArbAt st1 scr vsa ⋆ _) mD)
            have u2 := arbAt_to_slot_sep (by framecalc using u1 : (ArbAt st1 (scr + 40#64) vca ⋆
              _) mD)
            have u3 := arbAt_to_slot_sep (by framecalc using u2 : (ArbAt st4 (scr + 80#64) veb ⋆
              _) mD)
            have u4 := arbAt_to_slot_sep (by framecalc using u3 : (ArbAt st4 (scr + 120#64) vemb ⋆
              _) mD)
            exact hJcf mD ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4, by framecalc using u4⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hCzp := acb_trans_repack_z_fail (PoolState.Extends.trans hExt2 hExt3) hExt3
            hrepackZ (m := mC) (by framecalc using hmC)
          have u1 := arbAt_to_slot_sep (by framecalc using hCzp : (ArbAt st1 scr vsa ⋆ _) mC)
          have u2 := arbAt_to_slot_sep (by framecalc using u1 : (ArbAt st1 (scr + 40#64) vca ⋆
            _) mC)
          have u3 := arbAt_to_slot_sep (by framecalc using u2 : (ArbAt st3 (scr + 80#64) veb ⋆
            _) mC)
          exact hJcf mC ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3, by framecalc using u3⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hBzp := acb_trans_repack_z_fail hExt2 (PoolState.Extends.refl st2)
          hrepackZ (m := mB) (by framecalc using hmB)
        have u1 := arbAt_to_slot_sep (by framecalc using hBzp : (ArbAt st1 scr vsa ⋆ _) mB)
        have u2 := arbAt_to_slot_sep (by framecalc using u1 : (ArbAt st1 (scr + 40#64) vca ⋆ _) mB)
        exact hJcf mB ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, by framecalc using u2⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have hAzp := acb_trans_repack_z_fail (PoolState.Extends.refl st1) hExt1
        hrepackZ (m := mA) (by framecalc using hmA)
      exact hJcf mA ⟨st1, hwf1, hExt1, by framecalc using hAzp⟩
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
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (by framecalc using hm :
    (AcbUnPre mode st res z vz ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · have hf := acbUnPre_to_fail (by framecalc using hm : (AcbUnPre mode st res z vz ⋆ _) m)
    unfold AcbUnFail at hf
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (by unfold AcbUnPost; framecalc using hm1)
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    refine wp_call_arbCosOnly_mode hArbSinCos (by omega) hresNz hwfM hwf hcap hpos hfit hm
      fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, by framecalc using hm1, fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      have hp := acbAt_pack (by framecalc using hm2 :
        (ArbAt st1 res vr1 ⋆ ArbAt st1 (res + 40#64) (.ball (RatBall.point 0)) ⋆ _) m2)
      refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun w hw _ => ?_) (by unfold AcbUnPost; framecalc using hp)
      rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
        cComplexCos_real_eq hT]
      exact ⟨hvr1 w.1 hw.1, arbVal_contains_zero_point⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
      · exact absurd rfl hbad
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (by unfold AcbCtxPtrs at hmz; framecalc using hmz)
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
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m7) (by framecalc using hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m7 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (by framecalc using hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hp)⟩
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
    have hc := acb_carve7_arb (by framecalc using hm7 : (region scr 280 ⋆ _) m7)
    have hz := acbAt_unpack (by framecalc using hc : (AcbAt st z vz ⋆ _) m7)
    unfold AcbCtxPtrs; framecalc using hz
  wp_unfold
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 280#64) (cap - 280) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆ ArbSlot (scr + 120#64) ⋆
        ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆ ArbSlot (scr + 240#64) ⋆
        AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore7_arb h280Le hcap (m := mF) (by framecalc using hmF)
    exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
      (by framecalc using hctx)⟩
  intro Jcf hJcf
  have hscrNz : scr ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0; change scr.toNat = 0 at this; omega
  refine wp_call_spec hArbSinCos ?_; dsimp only [vals, Arg.val]
  refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
    Or.inl ⟨pool, scr + 280#64, cap - 280, st, vz.1, _, hscrNz,
      scr_off_ne_zero hpos hfit (by omega),
      hwf, hcapSub, hposSub, hfitSub, by framecalc using hm7c,
      fun _ st1 vsa vca mA _ hwf1 hExt1 => ⟨fun h1 hsc hmA => ?_, fun h0 hmA => ?_⟩⟩⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    have hAz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
      (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
    wp_unfold
    refine wp_call_spec hArbExp ?_; dsimp only [vals, Arg.val]
    refine ⟨bv64_toNat_add_le (k := 16) (by omega) (by decide),
      Or.inl ⟨pool, scr + 280#64, cap - 280, st1, vz.2, _, hwf1, hcapSub, hposSub, hfitSub,
        by framecalc using hAz2, fun _ st2 veb mB _ hwf2 hExt2 => ⟨fun h2 heb hmB => ?_,
          fun h0 hmB => ?_⟩⟩⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      refine wp_call_spec hArbInv ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 280#64, cap - 280, st2, veb, _, hwf2, hcapSub, hposSub, hfitSub,
        by framecalc using hmB, fun _ st3 vemb mC _ hwf3 hExt3 => ⟨fun h3 hemb hmC => ?_,
          fun h0 hmC => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 280#64, cap - 280, st3, veb, vemb, _, hwf3, hcapSub, hposSub, hfitSub,
          by framecalc using hmC, fun _ st4 vch0 mD _ hwf4 hExt4 => ⟨fun h4 hch0 hmD => ?_,
            fun h0 hmD => ?_⟩⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          refine wp_call_spec hArbSub ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scr + 280#64, cap - 280, st4, veb, vemb, _, hwf4, hcapSub, hposSub, hfitSub,
            by framecalc using hmD, fun _ st5 vsh0 mE _ hwf5 hExt5 => ⟨fun h5 hsh0 hmE => ?_,
              fun h0 hmE => ?_⟩⟩
          · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt05 := PoolState.Extends.trans hExt04 hExt5
            have hExt15 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
              (PoolState.Extends.trans hExt4 hExt5))
            have hExt25 := PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5)
            have hEch := sep_mono (P' := ArbAt st5 (scr + 160#64) vch0) (fun _ h =>
              ArbAt.mono hExt5 h)
              (by framecalc using hmE : (ArbAt st4 (scr + 160#64) vch0 ⋆ _) mE)
            wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vch0, _, rfl, hwf5, by framecalc using hEch, fun vch mF hch hmF => ?_⟩
            dsimp only; wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vsh0, _, rfl, hwf5, by framecalc using hmF, fun vsh mG hsh hmG => ?_⟩
            dsimp only
            have hGz1 := sep_mono (P' := ArbAt st5 z vz.1) (fun _ h => ArbAt.mono hExt15 h)
              (by framecalc using hmG : (ArbAt st1 z vz.1 ⋆ _) mG)
            have hGz2 := sep_mono (P' := ArbAt st5 (z + 40#64) vz.2) (fun _ h =>
              ArbAt.mono hExt25 h)
              (by framecalc using hGz1 : (ArbAt st2 (z + 40#64) vz.2 ⋆ _) mG)
            have hGzp := acbUnPre_to_fail (hrepackZ (m' := mG) (by
              have p := acbAt_pack (by framecalc using hGz2 : (ArbAt st5 z vz.1 ⋆
                ArbAt st5 (z + 40#64) vz.2 ⋆ _) mG)
              framecalc using p))
            unfold AcbUnFail at hGzp
            have hGrs := acbSlot_unpack (by framecalc using hGzp : (AcbSlot res ⋆ _) mG)
            have hGsa := sep_mono (P' := ArbAt st5 scr vsa) (fun _ h => ArbAt.mono hExt15 h)
              (by framecalc using hGrs : (ArbAt st1 scr vsa ⋆ _) mG)
            have hGca := sep_mono (P' := ArbAt st5 (scr + 40#64) vca) (fun _ h =>
              ArbAt.mono hExt15 h)
              (by framecalc using hGsa : (ArbAt st1 (scr + 40#64) vca ⋆ _) mG)
            have s3 := arbAt_to_slot_sep (by framecalc using hGca : (ArbAt st5 (scr + 80#64) veb ⋆
              _) mG)
            have s4 := arbAt_to_slot_sep (by framecalc using s3 : (ArbAt st5 (scr + 120#64) vemb ⋆
              _) mG)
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
                  acb_restore7_arb h280Le hcap (m := mX) (by framecalc using hm0)
                exact ⟨hok1, hok2, (hQ 0#64 stX vr _ (Or.inl rfl) hwfX hExtX).2 rfl
                  (by framecalc using hctx)⟩
              · obtain ⟨hvr, hmOk⟩ := h1X rfl
                obtain ⟨hok1, hok2, hctx⟩ :=
                  acb_restore7_arb h280Le hcap (m := mX) (by framecalc using hmOk)
                exact ⟨hok1, hok2, (hQ 1#64 stX vr _ (Or.inr rfl) hwfX hExtX).1 rfl
                  (fun w hw _ => hvr w hw) (by framecalc using hctx)⟩
            · refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, scr + 280#64, cap - 280, st5, vca, vch, _, hwf5, hcapSub, hposSub,
                hfitSub,
                by framecalc using s4, fun _ st6 vr1 mH _ hwf6 hExt6 => ⟨fun h6 hvr1 hmH => ?_,
                  fun h0 hmH => ?_⟩⟩
              · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
                have hExt06 := PoolState.Extends.trans hExt05 hExt6
                have hHsa := sep_mono (P' := ArbAt st6 scr vsa) (fun _ h => ArbAt.mono hExt6 h)
                  (by framecalc using hmH : (ArbAt st5 scr vsa ⋆ _) mH)
                have hHsh := sep_mono (P' := ArbAt st6 (scr + 200#64) vsh) (fun _ h =>
                  ArbAt.mono hExt6 h)
                  (by framecalc using hHsa : (ArbAt st5 (scr + 200#64) vsh ⋆ _) mH)
                refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
                refine ⟨pool, scr + 280#64, cap - 280, st6, vsa, vsh, _, hwf6, hcapSub, hposSub,
                  hfitSub,
                  by framecalc using hHsh, fun _ st7 vim mI _ hwf7 hExt7 => ⟨fun h7 him hmI => ?_,
                    fun h0 hmI => ?_⟩⟩
                · subst h7; fbranch hbad _h; · exact absurd hbad (by decide)
                  have hExt07 := PoolState.Extends.trans hExt06 hExt7
                  wp_unfold
                  refine ⟨pool, acbCtxPtrs_load_pool (by framecalc using hmI), ?_⟩
                  refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
                  refine ⟨st7, vim, _, hwf7, by unfold AcbCtxPtrs at hmI; framecalc using hmI,
                    fun _ st8 vr2 mK _ hwf8 hExt8 =>
                      ⟨fun h8 ⟨_, hvr2⟩ hmK => ?_, fun h0 hmK => ?_⟩⟩
                  · subst h8; fbranch hbad _h; · exact absurd hbad (by decide)
                    wp_unfold
                    have hExt08 := PoolState.Extends.trans hExt07 hExt8
                    have hK1 := sep_mono (P' := ArbAt st8 res vr1)
                      (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt7 hExt8) h)
                      (by framecalc using hmK : (ArbAt st6 res vr1 ⋆ _) mK)
                    have hKrest := acbUnRest_mono
                      (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7 hExt8))
                      (by framecalc using hK1 : (AcbUnRest mode st5 z vz ⋆ _) mK)
                    have hKresP := acbAt_pack (by framecalc using hKrest :
                      (ArbAt st8 res vr1 ⋆ ArbAt st8 (res + 40#64) vr2 ⋆ _) mK)
                    have u1 := arbAt_to_slot_sep (by framecalc using hKresP : (ArbAt st7 scr vsa ⋆
                      _) mK)
                    have u2 := arbAt_to_slot_sep (by framecalc using u1 :
                      (ArbAt st6 (scr + 40#64) vca ⋆ _) mK)
                    have u5 := arbAt_to_slot_sep (by framecalc using u2 :
                      (ArbAt st6 (scr + 160#64) vch ⋆ _) mK)
                    have u6 := arbAt_to_slot_sep (by framecalc using u5 :
                      (ArbAt st7 (scr + 200#64) vsh ⋆ _) mK)
                    have u7 := arbAt_to_slot_sep (by framecalc using u6 :
                      (ArbAt st8 (scr + 240#64) vim ⋆ _) mK)
                    refine hJ 1#64 mK ⟨st8, (vr1, vr2), Or.inr rfl, hwf8, hExt08,
                      fun _ => ⟨fun w hw => ?_, by unfold AcbCtxPtrs AcbUnPost; framecalc using u7⟩,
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
                      have hK1 := arbAt_to_slot_sep (by framecalc using hmK : (ArbAt st6 res vr1 ⋆
                        _) mK)
                      have hKrest := acbUnRest_mono
                        (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7 hExt8))
                        (by framecalc using hK1 : (AcbUnRest mode st5 z vz ⋆ _) mK)
                      have hKresS := acbSlot_pack (by framecalc using hKrest : (ArbSlot res ⋆
                        ArbSlot (res + 40#64) ⋆ _) mK)
                      have u1 := arbAt_to_slot_sep (by framecalc using hKresS : (ArbAt st7 scr vsa ⋆
                        _) mK)
                      have u2 := arbAt_to_slot_sep (by framecalc using u1 :
                        (ArbAt st6 (scr + 40#64) vca ⋆ _) mK)
                      have u5 := arbAt_to_slot_sep (by framecalc using u2 :
                        (ArbAt st6 (scr + 160#64) vch ⋆ _) mK)
                      have u6 := arbAt_to_slot_sep (by framecalc using u5 :
                        (ArbAt st7 (scr + 200#64) vsh ⋆ _) mK)
                      have u7 := arbAt_to_slot_sep (by framecalc using u6 :
                        (ArbAt st8 (scr + 240#64) vim ⋆ _) mK)
                      exact hJ 0#64 mK ⟨st8, (.indet, .indet), Or.inl rfl, hwf8,
                        PoolState.Extends.trans hExt07 hExt8, fun h => absurd h (by decide),
                        fun _ => by unfold AcbCtxPtrs AcbUnFail; framecalc using u7⟩
                    · exact absurd rfl hbad
                · subst h0; fbranch _h hbad
                  · wp_unfold
                    have hI1 := arbAt_to_slot_sep (by framecalc using hmI : (ArbAt st6 res vr1 ⋆
                      _) mI)
                    have hIrest := acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7)
                      (by framecalc using hI1 : (AcbUnRest mode st5 z vz ⋆ _) mI)
                    have hIresS := acbSlot_pack (by framecalc using hIrest : (ArbSlot res ⋆
                      ArbSlot (res + 40#64) ⋆ _) mI)
                    have u1 := arbAt_to_slot_sep (by framecalc using hIresS : (ArbAt st7 scr vsa ⋆
                      _) mI)
                    have u2 := arbAt_to_slot_sep (by framecalc using u1 :
                      (ArbAt st6 (scr + 40#64) vca ⋆ _) mI)
                    have u5 := arbAt_to_slot_sep (by framecalc using u2 :
                      (ArbAt st6 (scr + 160#64) vch ⋆ _) mI)
                    have u6 := arbAt_to_slot_sep (by framecalc using u5 :
                      (ArbAt st7 (scr + 200#64) vsh ⋆ _) mI)
                    exact hJ 0#64 mI ⟨st7, (.indet, .indet), Or.inl rfl, hwf7,
                      PoolState.Extends.trans hExt06 hExt7, fun h => absurd h (by decide),
                      fun _ => by unfold AcbUnFail; framecalc using u6⟩
                  · exact absurd rfl hbad
              · subst h0; fbranch _h hbad
                · wp_unfold
                  have hHrest := acbUnRest_mono hExt6 (by framecalc using hmH :
                    (AcbUnRest mode st5 z vz ⋆ _) mH)
                  have hHresS := acbSlot_pack (by framecalc using hHrest : (ArbSlot res ⋆
                    ArbSlot (res + 40#64) ⋆ _) mH)
                  have u1 := arbAt_to_slot_sep (by framecalc using hHresS : (ArbAt st5 scr vsa ⋆
                    _) mH)
                  have u2 := arbAt_to_slot_sep (by framecalc using u1 :
                    (ArbAt st6 (scr + 40#64) vca ⋆ _) mH)
                  have u5 := arbAt_to_slot_sep (by framecalc using u2 :
                    (ArbAt st6 (scr + 160#64) vch ⋆ _) mH)
                  have u6 := arbAt_to_slot_sep (by framecalc using u5 :
                    (ArbAt st5 (scr + 200#64) vsh ⋆ _) mH)
                  exact hJ 0#64 mH ⟨st6, (.indet, .indet), Or.inl rfl, hwf6,
                    PoolState.Extends.trans hExt05 hExt6, fun h => absurd h (by decide),
                    fun _ => by unfold AcbUnFail; framecalc using u6⟩
                · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hEzp := acb_trans_repack_z_fail
                (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
                  (PoolState.Extends.trans hExt4 hExt5)))
                (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5))
                hrepackZ (m := mE) (by framecalc using hmE)
              have u1 := arbAt_to_slot_sep (by framecalc using hEzp : (ArbAt st1 scr vsa ⋆ _) mE)
              have u2 := arbAt_to_slot_sep (by framecalc using u1 : (ArbAt st1 (scr + 40#64) vca ⋆
                _) mE)
              have u3 := arbAt_to_slot_sep (by framecalc using u2 : (ArbAt st5 (scr + 80#64) veb ⋆
                _) mE)
              have u4 := arbAt_to_slot_sep (by framecalc using u3 : (ArbAt st5 (scr + 120#64) vemb ⋆
                _) mE)
              have u5 := arbAt_to_slot_sep (by framecalc using u4 : (ArbAt st4 (scr + 160#64) vch0 ⋆
                _) mE)
              exact hJcf mE ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5, by framecalc using u5⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hDzp := acb_trans_repack_z_fail
              (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4))
              (PoolState.Extends.trans hExt3 hExt4) hrepackZ (m := mD) (by framecalc using hmD)
            have u1 := arbAt_to_slot_sep (by framecalc using hDzp : (ArbAt st1 scr vsa ⋆ _) mD)
            have u2 := arbAt_to_slot_sep (by framecalc using u1 : (ArbAt st1 (scr + 40#64) vca ⋆
              _) mD)
            have u3 := arbAt_to_slot_sep (by framecalc using u2 : (ArbAt st4 (scr + 80#64) veb ⋆
              _) mD)
            have u4 := arbAt_to_slot_sep (by framecalc using u3 : (ArbAt st4 (scr + 120#64) vemb ⋆
              _) mD)
            exact hJcf mD ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4, by framecalc using u4⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hCzp := acb_trans_repack_z_fail (PoolState.Extends.trans hExt2 hExt3) hExt3
            hrepackZ (m := mC) (by framecalc using hmC)
          have u1 := arbAt_to_slot_sep (by framecalc using hCzp : (ArbAt st1 scr vsa ⋆ _) mC)
          have u2 := arbAt_to_slot_sep (by framecalc using u1 : (ArbAt st1 (scr + 40#64) vca ⋆
            _) mC)
          have u3 := arbAt_to_slot_sep (by framecalc using u2 : (ArbAt st3 (scr + 80#64) veb ⋆
            _) mC)
          exact hJcf mC ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3, by framecalc using u3⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hBzp := acb_trans_repack_z_fail hExt2 (PoolState.Extends.refl st2)
          hrepackZ (m := mB) (by framecalc using hmB)
        have u1 := arbAt_to_slot_sep (by framecalc using hBzp : (ArbAt st1 scr vsa ⋆ _) mB)
        have u2 := arbAt_to_slot_sep (by framecalc using u1 : (ArbAt st1 (scr + 40#64) vca ⋆ _) mB)
        exact hJcf mB ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, by framecalc using u2⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have hAzp := acb_trans_repack_z_fail (PoolState.Extends.refl st1) hExt1
        hrepackZ (m := mA) (by framecalc using hmA)
      exact hJcf mA ⟨st1, hwf1, hExt1, by framecalc using hAzp⟩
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
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (by framecalc using hm :
    (AcbUnPre mode st res z vz ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · have hf := acbUnPre_to_fail (by framecalc using hm : (AcbUnPre mode st res z vz ⋆ _) m)
    unfold AcbUnFail at hf
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (by unfold AcbUnPost; framecalc using hm1)
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    refine wp_call_arbUn_real_mode_prec hArbAtan (by omega) hwfM hwf hcap hpos hfit hm
      fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, by framecalc using hm1, fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      have hp := acbAt_pack (by framecalc using hm2 :
        (ArbAt st1 res vr1 ⋆ ArbAt st1 (res + 40#64) (.ball (RatBall.point 0)) ⋆ _) m2)
      refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun w hw _ => ?_) (by unfold AcbUnPost; framecalc using hp)
      rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
        cComplexAtan_real_eq hT]
      exact ⟨hvr1 w.1 hw.1 trivial, arbVal_contains_zero_point⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
      · exact absurd rfl hbad
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (by unfold AcbCtxPtrs at hmz; framecalc using hmz)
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
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m6) (by framecalc using hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m6 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (by framecalc using hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hp)⟩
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
    have hc := acb_carve6_acb (by framecalc using hm6 : (region scr 480 ⋆ _) m6)
    have hiz := acbSlot_unpack (by framecalc using hc : (AcbSlot scr ⋆ _) m6)
    have hz := acbAt_unpack (by framecalc using hiz : (AcbAt st z vz ⋆ _) m6)
    unfold AcbCtxPtrs; framecalc using hz
  wp_unfold
  refine ⟨pool, acbCtxPtrs_load_pool (by framecalc using hm6c), ?_⟩
  refine wp_call_spec (hArbNeg.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.2, _, hwf, by unfold AcbCtxPtrs at hm6c; framecalc using hm6c,
    fun _ st1 viz1 mA _ hwf1 hExt1 => ⟨fun h1 ⟨_, hiz1⟩ hmA => ?_, fun h0 hmA => ?_⟩⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    have hAz1 := sep_mono (P' := ArbAt st1 z vz.1) (fun _ h => ArbAt.mono hExt1 h)
      (by framecalc using hmA : (ArbAt st z vz.1 ⋆ _) mA)
    wp_unfold
    refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, vz.1, _, hwf1, by framecalc using hAz1, fun mB hmB => ?_⟩
    dsimp only
    have hBiz := acbAt_pack (by framecalc using hmB :
      (ArbAt st1 scr viz1 ⋆ ArbAt st1 (scr + 40#64) vz.1 ⋆ _) mB)
    have hBzp := acbUnPre_to_fail (hrepackZ (m' := mB) (by
      have p := acbAt_pack (by framecalc using hBiz : (ArbAt st1 z vz.1 ⋆
        ArbAt st1 (z + 40#64) vz.2 ⋆ _) mB)
      framecalc using p))
    refine wp_call_spec hAcbOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, by framecalc using hBzp, fun mC hmC => ?_⟩
    dsimp only
    refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
        (AcbCtxPtrs ctx pool stF (scr + 480#64) (cap - 480) ⋆
          AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆
          AcbSlot (scr + 240#64) ⋆ AcbSlot (scr + 320#64) ⋆ AcbSlot (scr + 400#64) ⋆
          AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
    · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
      obtain ⟨hok1, hok2, hctx⟩ := acb_restore6_acb h480Le hcap (m := mF) (by framecalc using hmF)
      exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
        (by framecalc using hctx)⟩
    intro Jcf hJcf
    refine wp_call_spec hAcbAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 480#64, cap - 480, st1,
      (.ball (RatBall.point 1), .ball (RatBall.point 0)), (viz1, vz.1), _,
      hwf1, hcapSub, hposSub, hfitSub, by unfold AcbCtxPtrs; framecalc using hmC,
      fun _ st2 vnum mD _ hwf2 hExt2 => ⟨fun h2 hnum hmD => ?_, fun h0 hmD => ?_⟩⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      refine wp_call_spec hAcbSub ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 480#64, cap - 480, st2,
        (.ball (RatBall.point 1), .ball (RatBall.point 0)), (viz1, vz.1), _,
        hwf2, hcapSub, hposSub, hfitSub, by framecalc using hmD,
        fun _ st3 vden mE _ hwf3 hExt3 => ⟨fun h3 hden hmE => ?_, fun h0 hmE => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        have hEnum := sep_mono (P' := AcbAt st3 (scr + 160#64) vnum) (fun _ h => AcbAt.mono hExt3 h)
          (by framecalc using hmE : (AcbAt st2 (scr + 160#64) vnum ⋆ _) mE)
        refine wp_call_spec hAcbDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 480#64, cap - 480, st3, vnum, vden, _,
          hwf3, hcapSub, hposSub, hfitSub, by framecalc using hEnum,
          fun _ st4 vq mF _ hwf4 hExt4 => ⟨fun h4 hq hmF => ?_, fun h0 hmF => ?_⟩⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          refine wp_call_spec hAcbLog ?_; dsimp only [vals, Arg.val]
          refine ⟨bv64_toNat_add_le (k := 20) (by omega) (by decide),
            Or.inl ⟨pool, scr + 480#64, cap - 480, st4, vq, _,
              hwf4, hcapSub, hposSub, hfitSub, by framecalc using hmF,
              fun _ st5 vlq mG _ hwf5 hExt5 => ⟨fun h5 hlq hmG => ?_, fun h0 hmG => ?_⟩⟩⟩
          · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt05 := PoolState.Extends.trans hExt04 hExt5
            have hExt15 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
              (PoolState.Extends.trans hExt4 hExt5))
            have hGlq := acbAt_unpack (by framecalc using hmG : (AcbAt st5 (scr + 400#64) vlq ⋆
              _) mG)
            wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vlq.1, _, rfl, hwf5, by framecalc using hGlq, fun vl1 mH hl1 hmH => ?_⟩
            dsimp only; wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st5, vlq.2, _, rfl, hwf5, by framecalc using hmH, fun vl2 mI hl2 hmI => ?_⟩
            dsimp only
            have hIrest := acbUnRest_mono hExt15 (by unfold AcbUnFail at hmI; framecalc using hmI :
              (AcbUnRest mode st1 z vz ⋆ _) mI)
            have hIrs := acbSlot_unpack (by framecalc using hIrest : (AcbSlot res ⋆ _) mI)
            have s1 := acbAt_to_slot_sep (by framecalc using hIrs : (AcbAt st3 scr (viz1, vz.1) ⋆
              _) mI)
            have s2 := acbAt_to_slot_sep (by framecalc using s1 : (AcbAt st3 (scr + 80#64) _ ⋆
              _) mI)
            have s3 := acbAt_to_slot_sep (by framecalc using s2 : (AcbAt st4 (scr + 160#64) vnum ⋆
              _) mI)
            have s4 := acbAt_to_slot_sep (by framecalc using s3 : (AcbAt st4 (scr + 240#64) vden ⋆
              _) mI)
            have s5 := acbAt_to_slot_sep (by framecalc using s4 : (AcbAt st5 (scr + 320#64) vq ⋆
              _) mI)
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
                  acb_restore6_acb h480Le hcap (m := mX) (by framecalc using hm0)
                exact ⟨hok1, hok2, (hQ 0#64 stX vr _ (Or.inl rfl) hwfX hExtX).2 rfl
                  (by framecalc using hctx)⟩
              · obtain ⟨hvr, hmOk⟩ := h1X rfl
                obtain ⟨hok1, hok2, hctx⟩ :=
                  acb_restore6_acb h480Le hcap (m := mX) (by framecalc using hmOk)
                exact ⟨hok1, hok2, (hQ 1#64 stX vr _ (Or.inr rfl) hwfX hExtX).1 rfl hvr
                  (by framecalc using hctx)⟩
            · wp_unfold
              refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, scr + 480#64, cap - 480, st5, vl2, _, hwf5, hcapSub, hposSub, hfitSub,
                by framecalc using s5, fun _ st6 vr1 mK _ hwf6 hExt6 => ⟨fun h6 hvr1 hmK => ?_,
                  fun h0 hmK => ?_⟩⟩
              · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
                have hExt06 := PoolState.Extends.trans hExt05 hExt6
                have hKl1 := sep_mono (P' := ArbAt st6 (scr + 400#64) vl1) (fun _ h =>
                  ArbAt.mono hExt6 h)
                  (by framecalc using hmK : (ArbAt st5 (scr + 400#64) vl1 ⋆ _) mK)
                wp_unfold
                refine ⟨pool, acbCtxPtrs_load_pool (by framecalc using hKl1), ?_⟩
                refine wp_call_spec (hArbNeg.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
                refine ⟨st6, vl1, _, rfl, hwf6, by unfold AcbCtxPtrs at hKl1; framecalc using hKl1,
                  fun _ st7 vnl1 mL _ hwf7 hExt7 =>
                    ⟨fun h7 ⟨_, hnl1⟩ hmL => ?_, fun h0 hmL => ?_⟩⟩
                · subst h7; fbranch hbad _h; · exact absurd hbad (by decide)
                  have hExt07 := PoolState.Extends.trans hExt06 hExt7
                  wp_unfold
                  refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, scr + 480#64, cap - 480, st7, vnl1, _, hwf7, hcapSub, hposSub,
                    hfitSub,
                    by unfold AcbCtxPtrs; framecalc using hmL,
                    fun _ st8 vr2 mM _ hwf8 hExt8 => ⟨fun h8 hvr2 hmM => ?_, fun h0 hmM => ?_⟩⟩
                  · subst h8; fbranch hbad _h; · exact absurd hbad (by decide)
                    wp_unfold
                    have hExt08 := PoolState.Extends.trans hExt07 hExt8
                    have hM1 := sep_mono (P' := ArbAt st8 res vr1)
                      (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt7 hExt8) h)
                      (by framecalc using hmM : (ArbAt st6 res vr1 ⋆ _) mM)
                    have hMrest := acbUnRest_mono
                      (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7 hExt8))
                      (by framecalc using hM1 : (AcbUnRest mode st5 z vz ⋆ _) mM)
                    have hMresP := acbAt_pack (by framecalc using hMrest :
                      (ArbAt st8 res vr1 ⋆ ArbAt st8 (res + 40#64) vr2 ⋆ _) mM)
                    have sl1 := arbAt_to_slot_sep (by framecalc using hMresP :
                      (ArbAt st8 (scr + 400#64) vnl1 ⋆ _) mM)
                    have sl2 := arbAt_to_slot_sep (by framecalc using sl1 :
                      (ArbAt st6 (scr + 400#64 + 40#64) vl2 ⋆ _) mM)
                    have s6 := acbSlot_pack (by framecalc using sl2 : (ArbSlot (scr + 400#64) ⋆
                      ArbSlot (scr + 400#64 + 40#64) ⋆ _) mM)
                    refine hJ 1#64 mM ⟨st8, (vr1, vr2), Or.inr rfl, hwf8, hExt08,
                      fun _ => ⟨fun w hw ⟨hw1, hw2⟩ => ?_, by unfold AcbUnPost; framecalc using s6⟩,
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
                      have hM1 := arbAt_to_slot_sep (by framecalc using hmM : (ArbAt st6 res vr1 ⋆
                        _) mM)
                      have hMrest := acbUnRest_mono
                        (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7 hExt8))
                        (by framecalc using hM1 : (AcbUnRest mode st5 z vz ⋆ _) mM)
                      have hMresS := acbSlot_pack (by framecalc using hMrest : (ArbSlot res ⋆
                        ArbSlot (res + 40#64) ⋆ _) mM)
                      have sl1 := arbAt_to_slot_sep (by framecalc using hMresS :
                        (ArbAt st8 (scr + 400#64) vnl1 ⋆ _) mM)
                      have sl2 := arbAt_to_slot_sep (by framecalc using sl1 :
                        (ArbAt st6 (scr + 400#64 + 40#64) vl2 ⋆ _) mM)
                      have s6 := acbSlot_pack (by framecalc using sl2 : (ArbSlot (scr + 400#64) ⋆
                        ArbSlot (scr + 400#64 + 40#64) ⋆ _) mM)
                      exact hJ 0#64 mM ⟨st8, (.indet, .indet), Or.inl rfl, hwf8,
                        PoolState.Extends.trans hExt07 hExt8, fun h => absurd h (by decide),
                        fun _ => by unfold AcbUnFail; framecalc using s6⟩
                    · exact absurd rfl hbad
                · subst h0; fbranch _h hbad
                  · wp_unfold
                    have hL1 := arbAt_to_slot_sep (by framecalc using hmL : (ArbAt st6 res vr1 ⋆
                      _) mL)
                    have hLrest := acbUnRest_mono (PoolState.Extends.trans hExt6 hExt7)
                      (by framecalc using hL1 : (AcbUnRest mode st5 z vz ⋆ _) mL)
                    have hLresS := acbSlot_pack (by framecalc using hLrest : (ArbSlot res ⋆
                      ArbSlot (res + 40#64) ⋆ _) mL)
                    have sl2 := arbAt_to_slot_sep (by framecalc using hLresS :
                      (ArbAt st6 (scr + 400#64 + 40#64) vl2 ⋆ _) mL)
                    have s6 := acbSlot_pack (by framecalc using sl2 : (ArbSlot (scr + 400#64) ⋆
                      ArbSlot (scr + 400#64 + 40#64) ⋆ _) mL)
                    exact hJ 0#64 mL ⟨st7, (.indet, .indet), Or.inl rfl, hwf7,
                      PoolState.Extends.trans hExt06 hExt7, fun h => absurd h (by decide),
                      fun _ => by unfold AcbCtxPtrs AcbUnFail; framecalc using s6⟩
                  · exact absurd rfl hbad
              · subst h0; fbranch _h hbad
                · wp_unfold
                  have hKrest := acbUnRest_mono hExt6 (by framecalc using hmK :
                    (AcbUnRest mode st5 z vz ⋆ _) mK)
                  have hKresS := acbSlot_pack (by framecalc using hKrest : (ArbSlot res ⋆
                    ArbSlot (res + 40#64) ⋆ _) mK)
                  have sl1 := arbAt_to_slot_sep (by framecalc using hKresS :
                    (ArbAt st5 (scr + 400#64) vl1 ⋆ _) mK)
                  have sl2 := arbAt_to_slot_sep (by framecalc using sl1 :
                    (ArbAt st6 (scr + 400#64 + 40#64) vl2 ⋆ _) mK)
                  have s6 := acbSlot_pack (by framecalc using sl2 : (ArbSlot (scr + 400#64) ⋆
                    ArbSlot (scr + 400#64 + 40#64) ⋆ _) mK)
                  exact hJ 0#64 mK ⟨st6, (.indet, .indet), Or.inl rfl, hwf6,
                    PoolState.Extends.trans hExt05 hExt6, fun h => absurd h (by decide),
                    fun _ => by unfold AcbUnFail; framecalc using s6⟩
                · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hExt15 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
                (PoolState.Extends.trans hExt4 hExt5))
              have hGrest := acbUnRest_mono hExt15
                (by unfold AcbUnFail at hmG; framecalc using hmG : (AcbUnRest mode st1 z vz ⋆ _) mG)
              have s1 := acbAt_to_slot_sep (by framecalc using hGrest : (AcbAt st3 scr (viz1,
                vz.1) ⋆ _) mG)
              have s2 := acbAt_to_slot_sep (by framecalc using s1 : (AcbAt st3 (scr + 80#64) _ ⋆
                _) mG)
              have s3 := acbAt_to_slot_sep (by framecalc using s2 : (AcbAt st4 (scr + 160#64) vnum ⋆
                _) mG)
              have s4 := acbAt_to_slot_sep (by framecalc using s3 : (AcbAt st4 (scr + 240#64) vden ⋆
                _) mG)
              have s5 := acbAt_to_slot_sep (by framecalc using s4 : (AcbAt st5 (scr + 320#64) vq ⋆
                _) mG)
              exact hJcf mG ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5,
                by unfold AcbUnFail; framecalc using s5⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hExt14 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)
            have hFrest := acbUnRest_mono hExt14 (by unfold AcbUnFail at hmF; framecalc using hmF :
              (AcbUnRest mode st1 z vz ⋆ _) mF)
            have s1 := acbAt_to_slot_sep (by framecalc using hFrest : (AcbAt st3 scr (viz1, vz.1) ⋆
              _) mF)
            have s2 := acbAt_to_slot_sep (by framecalc using s1 : (AcbAt st3 (scr + 80#64) _ ⋆
              _) mF)
            have s3 := acbAt_to_slot_sep (by framecalc using s2 : (AcbAt st4 (scr + 160#64) vnum ⋆
              _) mF)
            have s4 := acbAt_to_slot_sep (by framecalc using s3 : (AcbAt st4 (scr + 240#64) vden ⋆
              _) mF)
            exact hJcf mF ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4,
              by unfold AcbUnFail; framecalc using s4⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hErest := acbUnRest_mono (PoolState.Extends.trans hExt2 hExt3)
            (by unfold AcbUnFail at hmE; framecalc using hmE : (AcbUnRest mode st1 z vz ⋆ _) mE)
          have s1 := acbAt_to_slot_sep (by framecalc using hErest : (AcbAt st3 scr (viz1, vz.1) ⋆
            _) mE)
          have s2 := acbAt_to_slot_sep (by framecalc using s1 : (AcbAt st3 (scr + 80#64) _ ⋆ _) mE)
          have s3 := acbAt_to_slot_sep (by framecalc using s2 : (AcbAt st2 (scr + 160#64) vnum ⋆
            _) mE)
          exact hJcf mE ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3,
            by unfold AcbUnFail; framecalc using s3⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hDrest := acbUnRest_mono hExt2
          (by unfold AcbUnFail at hmD; framecalc using hmD : (AcbUnRest mode st1 z vz ⋆ _) mD)
        have s1 := acbAt_to_slot_sep (by framecalc using hDrest : (AcbAt st2 scr (viz1, vz.1) ⋆
          _) mD)
        have s2 := acbAt_to_slot_sep (by framecalc using s1 : (AcbAt st2 (scr + 80#64) _ ⋆ _) mD)
        exact hJcf mD ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2,
          by unfold AcbUnFail; framecalc using s2⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have hAz1 := sep_mono (P' := ArbAt st1 z vz.1) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hmA : (ArbAt st z vz.1 ⋆ _) mA)
      have hAzp := acbUnPre_to_fail (hrepackZ (m' := mA) (by
        have p := acbAt_pack (by framecalc using hAz1 : (ArbAt st1 z vz.1 ⋆
          ArbAt st1 (z + 40#64) vz.2 ⋆ _) mA)
        framecalc using p))
      have s1 := acbSlot_pack (by framecalc using hAzp : (ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆
        _) mA)
      obtain ⟨hok1, hok2, hctx⟩ := acb_restore6_acb h480Le hcap (m := mA)
        (by unfold AcbCtxPtrs; framecalc using s1)
      exact ⟨hok1, hok2, (hQ 0#64 st1 (.indet, .indet) _ (Or.inl rfl) hwf1 hExt1).2 rfl
        (by framecalc using hctx)⟩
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
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (by framecalc using hm :
    (AcbUnPre mode st res z vz ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · have hf := acbUnPre_to_fail (by framecalc using hm : (AcbUnPre mode st res z vz ⋆ _) m)
    unfold AcbUnFail at hf
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (by unfold AcbUnPost; framecalc using hm1)
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (by unfold AcbCtxPtrs at hmz; framecalc using hmz)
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
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m5) (by framecalc using hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m5 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (by framecalc using hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hp)⟩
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
    have hc := acb_carve5_acb (by framecalc using hm5 : (region scr 400 ⋆ _) m5)
    unfold AcbCtxPtrs; framecalc using hc
  -- Join point after optional real fast path: general `(1/2) * log((1 + z) / (1 - z))`
  refine wp_join0 (fun mG => ∃ stG : PoolState, stG.Wf ∧ st.Extends stG ∧
      (AcbCtxPtrs ctx pool stG (scr + 400#64) (cap - 400) ⋆
        AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆
        AcbSlot (scr + 240#64) ⋆ AcbSlot (scr + 320#64) ⋆
        AcbAt stG z vz ⋆ Rz ⋆ R) mG) ?_ ?_
  · intro _ mG ⟨stG, hwfG, hExtG, hmG⟩; dsimp only [Blocks.get_here]; wp_unfold
    refine wp_call_spec hAcbOne ?_; dsimp only [vals, Arg.val]
    refine ⟨stG, _, hwfG, by framecalc using hmG, fun mA hmA => ?_⟩
    dsimp only
    refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
        (AcbCtxPtrs ctx pool stF (scr + 400#64) (cap - 400) ⋆
          AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆
          AcbSlot (scr + 240#64) ⋆ AcbSlot (scr + 320#64) ⋆
          AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
    · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
      obtain ⟨hok1, hok2, hctx⟩ := acb_restore5_acb h400Le hcap (m := mF) (by framecalc using hmF)
      exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
        (by framecalc using hctx)⟩
    intro Jcf hJcf
    refine wp_call_spec hAcbAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 400#64, cap - 400, stG,
      (.ball (RatBall.point 1), .ball (RatBall.point 0)), vz, _,
      hwfG, hcapSub, hposSub, hfitSub, by framecalc using hmA,
      fun _ st1 vnum mB _ hwf1 hExt1 => ⟨fun h1 hnum hmB => ?_, fun h0 hmB => ?_⟩⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt01 := PoolState.Extends.trans hExtG hExt1
      refine wp_call_spec hAcbSub ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 400#64, cap - 400, st1,
        (.ball (RatBall.point 1), .ball (RatBall.point 0)), vz, _,
        hwf1, hcapSub, hposSub, hfitSub, by framecalc using hmB,
        fun _ st2 vden mC _ hwf2 hExt2 => ⟨fun h2 hden hmC => ?_, fun h0 hmC => ?_⟩⟩
      · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt02 := PoolState.Extends.trans hExt01 hExt2
        have hCnum := sep_mono (P' := AcbAt st2 (scr + 80#64) vnum) (fun _ h => AcbAt.mono hExt2 h)
          (by framecalc using hmC : (AcbAt st1 (scr + 80#64) vnum ⋆ _) mC)
        refine wp_call_spec hAcbDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 400#64, cap - 400, st2, vnum, vden, _,
          hwf2, hcapSub, hposSub, hfitSub, by framecalc using hCnum,
          fun _ st3 vq mD _ hwf3 hExt3 => ⟨fun h3 hq hmD => ?_, fun h0 hmD => ?_⟩⟩
        · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt03 := PoolState.Extends.trans hExt02 hExt3
          refine wp_call_spec hAcbLog ?_; dsimp only [vals, Arg.val]
          refine ⟨bv64_toNat_add_le (k := 20) (by omega) (by decide),
            Or.inl ⟨pool, scr + 400#64, cap - 400, st3, vq, _,
              hwf3, hcapSub, hposSub, hfitSub, by framecalc using hmD,
              fun _ st4 vlq mE _ hwf4 hExt4 => ⟨fun h4 hlq hmE => ?_, fun h0 hmE => ?_⟩⟩⟩
          · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt04 := PoolState.Extends.trans hExt03 hExt4
            have hElq := acbAt_unpack (by framecalc using hmE : (AcbAt st4 (scr + 320#64) vlq ⋆
              _) mE)
            wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st4, vlq.1, _, rfl, hwf4, by framecalc using hElq, fun vl1 mF hl1 hmF => ?_⟩
            dsimp only; wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st4, vlq.2, _, rfl, hwf4, by framecalc using hmF, fun vl2 mH hl2 hmH => ?_⟩
            dsimp only
            have hHz := sep_mono (P' := AcbAt st4 z vz)
              (fun _ h => AcbAt.mono (PoolState.Extends.trans hExt3 hExt4) h)
              (by framecalc using hmH : (AcbAt st2 z vz ⋆ _) mH)
            have hHzp := acbUnPre_to_fail (hrepackZ (m' := mH) (by framecalc using hHz))
            unfold AcbUnFail at hHzp
            have hHlq := acbAt_pack (by framecalc using hHzp :
              (ArbAt st4 (scr + 320#64) vl1 ⋆ ArbAt st4 (scr + 320#64 + 40#64) vl2 ⋆ _) mH)
            refine wp_call_spec hAcbRnd ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scr + 400#64, cap - 400, st4, (vl1, vl2), _,
              hwf4, hcapSub, hposSub, hfitSub, by framecalc using hHlq,
              fun _ st5 vr mI _ hwf5 hExt5 => ⟨fun h5 hvr hmI => ?_, fun h0 hmI => ?_⟩⟩
            · subst h5; wp_unfold
              have hExt05 := PoolState.Extends.trans hExt04 hExt5
              have hIrest := acbUnRest_mono hExt5 (by framecalc using hmI :
                (AcbUnRest mode st4 z vz ⋆ _) mI)
              have s1 := acbAt_to_slot_sep (by framecalc using hIrest : (AcbAt st2 scr _ ⋆ _) mI)
              have s2 := acbAt_to_slot_sep (by framecalc using s1 : (AcbAt st3 (scr + 80#64) vnum ⋆
                _) mI)
              have s3 := acbAt_to_slot_sep (by framecalc using s2 : (AcbAt st3 (scr + 160#64) vden ⋆
                _) mI)
              have s4 := acbAt_to_slot_sep (by framecalc using s3 : (AcbAt st4 (scr + 240#64) vq ⋆
                _) mI)
              have s5 := acbAt_to_slot_sep (by framecalc using s4 : (AcbAt st5 (scr + 320#64) (vl1,
                vl2) ⋆ _) mI)
              obtain ⟨hok1, hok2, hctx⟩ :=
                acb_restore5_acb h400Le hcap (m := mI) (by framecalc using s5)
              refine ⟨hok1, hok2, (hQ 1#64 st5 vr _ (Or.inr rfl) hwf5 hExt05).1 rfl
                (fun w hw ⟨hw1, hw2⟩ => ?_) (by unfold AcbUnPost; framecalc using hctx)⟩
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
              have hIrest := acbUnRest_mono hExt5 (by framecalc using hmI :
                (AcbUnRest mode st4 z vz ⋆ _) mI)
              have s1 := acbAt_to_slot_sep (by framecalc using hIrest : (AcbAt st2 scr _ ⋆ _) mI)
              have s2 := acbAt_to_slot_sep (by framecalc using s1 : (AcbAt st3 (scr + 80#64) vnum ⋆
                _) mI)
              have s3 := acbAt_to_slot_sep (by framecalc using s2 : (AcbAt st3 (scr + 160#64) vden ⋆
                _) mI)
              have s4 := acbAt_to_slot_sep (by framecalc using s3 : (AcbAt st4 (scr + 240#64) vq ⋆
                _) mI)
              have s5 := acbAt_to_slot_sep (by framecalc using s4 : (AcbAt st5 (scr + 320#64) (vl1,
                vl2) ⋆ _) mI)
              obtain ⟨hok1, hok2, hctx⟩ :=
                acb_restore5_acb h400Le hcap (m := mI) (by framecalc using s5)
              exact ⟨hok1, hok2, (hQ 0#64 st5 (.indet, .indet) _ (Or.inl rfl) hwf5 hExt05).2 rfl
                (by unfold AcbUnFail; framecalc using hctx)⟩
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hEz := sep_mono (P' := AcbAt st4 z vz)
                (fun _ h => AcbAt.mono (PoolState.Extends.trans hExt3 hExt4) h)
                (by framecalc using hmE : (AcbAt st2 z vz ⋆ _) mE)
              have hEzp := acbUnPre_to_fail (hrepackZ (m' := mE) (by framecalc using hEz))
              have s1 := acbAt_to_slot_sep (by framecalc using hEzp : (AcbAt st2 scr _ ⋆ _) mE)
              have s2 := acbAt_to_slot_sep (by framecalc using s1 : (AcbAt st3 (scr + 80#64) vnum ⋆
                _) mE)
              have s3 := acbAt_to_slot_sep (by framecalc using s2 : (AcbAt st3 (scr + 160#64) vden ⋆
                _) mE)
              have s4 := acbAt_to_slot_sep (by framecalc using s3 : (AcbAt st4 (scr + 240#64) vq ⋆
                _) mE)
              exact hJcf mE ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4, by framecalc using s4⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hDz := sep_mono (P' := AcbAt st3 z vz) (fun _ h => AcbAt.mono hExt3 h)
              (by framecalc using hmD : (AcbAt st2 z vz ⋆ _) mD)
            have hDzp := acbUnPre_to_fail (hrepackZ (m' := mD) (by framecalc using hDz))
            have s1 := acbAt_to_slot_sep (by framecalc using hDzp : (AcbAt st2 scr _ ⋆ _) mD)
            have s2 := acbAt_to_slot_sep (by framecalc using s1 : (AcbAt st3 (scr + 80#64) vnum ⋆
              _) mD)
            have s3 := acbAt_to_slot_sep (by framecalc using s2 : (AcbAt st3 (scr + 160#64) vden ⋆
              _) mD)
            exact hJcf mD ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3, by framecalc using s3⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hCzp := acbUnPre_to_fail (hrepackZ (m' := mC) (by framecalc using hmC))
          have s1 := acbAt_to_slot_sep (by framecalc using hCzp : (AcbAt st2 scr _ ⋆ _) mC)
          have s2 := acbAt_to_slot_sep (by framecalc using s1 : (AcbAt st1 (scr + 80#64) vnum ⋆
            _) mC)
          exact hJcf mC ⟨st2, hwf2, PoolState.Extends.trans hExt01 hExt2, by framecalc using s2⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hBzp := acbUnPre_to_fail (hrepackZ (m' := mB) (by framecalc using hmB))
        have s1 := acbAt_to_slot_sep (by framecalc using hBzp : (AcbAt st1 scr _ ⋆ _) mB)
        exact hJcf mB ⟨st1, hwf1, PoolState.Extends.trans hExtG hExt1, by framecalc using s1⟩
      · exact absurd rfl hbad
  -- Optional real fast path (`if (acb_is_real(z) != 0)`)
  intro Jgen hJgen
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, _, hwf, by framecalc using hm5c, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    have hm5u : (AcbCtxPtrs ctx pool st (scr + 400#64) (cap - 400) ⋆
        ArbSlot (scr + 320#64) ⋆ ArbSlot (scr + 320#64 + 40#64) ⋆
        ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆
        AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbSlot (scr + 160#64) ⋆ AcbSlot (scr + 240#64) ⋆
        Rz ⋆ R) m5 := by
      have a := acbSlot_unpack (by framecalc using hm5c : (AcbSlot (scr + 320#64) ⋆ _) m5)
      have b := acbAt_unpack (by framecalc using a : (AcbAt st z vz ⋆ _) m5)
      framecalc using b
    refine wp_call_spec hArbAtanh ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 400#64, cap - 400, st, vz.1, _, hwf, by omega, hcapSub, hposSub, hfitSub,
      by framecalc using hm5u, fun _ st1 vlq1 mA _ hwf1 hExt1 => ⟨fun h1 hatanh hfinDom hmA => ?_,
        fun h0 hmA => ?_⟩⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, vlq1, _, hwf1, by framecalc using hmA, ?_⟩
      dsimp only
      fbranch hfinNz _hfinZ
      · have hfinT : vlq1.isFinite = true := bool_true_of_ite64_ne_zero hfinNz
        have hAz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
          (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
        have hAzp := acbUnPre_to_fail (hrepackZ (m' := mA) (by
          have p := acbAt_pack (by framecalc using hAz2 : (ArbAt st1 z vz.1 ⋆
            ArbAt st1 (z + 40#64) vz.2 ⋆ _) mA)
          framecalc using p))
        unfold AcbUnFail at hAzp
        have hArs := acbSlot_unpack (by framecalc using hAzp : (AcbSlot res ⋆ _) mA)
        refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, vlq1, _, hwf1, by framecalc using hArs, fun mB hmB => ?_⟩
        dsimp only; wp_unfold
        refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, _, hwf1, by framecalc using hmB, fun mC hmC => ?_⟩
        dsimp only; wp_unfold
        have hresP := acbAt_pack (by framecalc using hmC :
          (ArbAt st1 res vlq1 ⋆ ArbAt st1 (res + 40#64) (.ball (RatBall.point 0)) ⋆ _) mC)
        have sl1 := arbAt_to_slot_sep (by framecalc using hresP : (ArbAt st1 (scr + 320#64) vlq1 ⋆
          _) mC)
        have s5 := acbSlot_pack (by framecalc using sl1 :
          (ArbSlot (scr + 320#64) ⋆ ArbSlot (scr + 320#64 + 40#64) ⋆ _) mC)
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore5_acb h400Le hcap (m := mC) (by framecalc using s5)
        refine ⟨hok1, hok2, (hQ 1#64 st1 (vlq1,
          .ball (RatBall.point 0)) _ (Or.inr rfl) hwf1 hExt1).1 rfl
          (fun w hw _ => ?_) (by unfold AcbUnPost; framecalc using hctx)⟩
        obtain ⟨hlo, hhi⟩ := hfinDom hfinT w.1 hw.1
        rw [show w = (w.1, 0) from Prod.ext rfl (acbVal_im_eq_zero_of_isReal hreal hw),
          cComplexAtanh_real_eq hT hlo hhi]
        exact ⟨hatanh w.1 hw.1 hlo hhi, arbVal_contains_zero_point⟩
      · wp_unfold
        have hAz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
          (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
        have hAzp := acbAt_pack (by framecalc using hAz2 :
          (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) mA)
        have sl1 := arbAt_to_slot_sep (by framecalc using hAzp : (ArbAt st1 (scr + 320#64) vlq1 ⋆
          _) mA)
        have s5 := acbSlot_pack (by framecalc using sl1 :
          (ArbSlot (scr + 320#64) ⋆ ArbSlot (scr + 320#64 + 40#64) ⋆ _) mA)
        exact hJgen mA ⟨st1, hwf1, hExt1, by framecalc using s5⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hAz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
          (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
        have hAzp := acbUnPre_to_fail (hrepackZ (m' := mA) (by
          have p := acbAt_pack (by framecalc using hAz2 : (ArbAt st1 z vz.1 ⋆
            ArbAt st1 (z + 40#64) vz.2 ⋆ _) mA)
          framecalc using p))
        have s5 := acbSlot_pack (by framecalc using hAzp :
          (ArbSlot (scr + 320#64) ⋆ ArbSlot (scr + 320#64 + 40#64) ⋆ _) mA)
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore5_acb h400Le hcap (m := mA) (by framecalc using s5)
        exact ⟨hok1, hok2, (hQ 0#64 st1 (.indet, .indet) _ (Or.inl rfl) hwf1 hExt1).2 rfl
          (by framecalc using hctx)⟩
      · exact absurd rfl hbad
  · wp_unfold; exact hJgen m5 ⟨st, hwf, PoolState.Extends.refl st, hm5c⟩

end

end LeanQbe.T.Examples.Flint.Proofs
