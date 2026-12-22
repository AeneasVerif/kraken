/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpSc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdDeps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Stage-4 V3 Nested-Inductive Canonical `List`/`Array` Container Gate WPs

Arch-free (`0` ISA imports), `<= std3`, total-memory-safety (`XPost := False`, `0` leaks,
read-only `m' = m`) compiled FrameCalc WPs for:
- `lk_v3n_env_has_canon_list`: sound WP, exact-iff WP, and anti-spoofing rejection (`0#32`).
- `lk_v3n_env_has_canon_array`: sound WP, exact-iff WP, and anti-spoofing rejection (`0#32`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpCanon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgCommon
open Env.Spec Env.Decl Env.Std3CleanCacheC0 Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase
open Accel.Hook.ProofGateSpec
open Kernel KernelV2 SimpleInductV3Nested Wp FullWpCanon FullWpL1Env
open UnivHeapDen UnivCanonAxiomsWpBase UnivTcCicRuntimeWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivModeVTotalSafeRo
open UnivLeafUpdQuotSafeUpdRo UnivLeafUpdQuotSafeUpdDeps UnivArenaTotalSafetyWpBase
open UnivAddDeclLeafTotalSafeBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpEnv
open UnivV3NestedIndSem UnivV3NestedIndWpGates
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let arch := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.Riscv64"
  if !arch.isEmpty then
    throwError "UnivV3NestedIndWpCanon must be arch-free, found ISA imports: {arch}"
public section
/-! ## 1. CPS Combinators & Compiled WPs for `lk_v3n_env_has_canon_list` -/
private def v3cFind (SFind : Spec [i64, i64, i64] [i64]) (pool envRaw nm : BitVec 64)
    (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  SFind (pool, envRaw, nm, ()) m (fun v m' => K v.1 m') (fun _ _ _ _ => False)
private def v3cGet (SGet : Spec [i64, i32] [i64]) (p : BitVec 64) (idx : BitVec 32)
    (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  SGet (p, idx, ()) m (fun v m' => K v.1 m') (fun _ _ _ _ => False)
private def v3cPtr (SSc : Spec [i64] [i32]) (p : BitVec 64)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  if p = 0#64 then Q0 m
  else SSc (p, ()) m (fun v m' => if v.1 = 0#32 then K m' else Q0 m') (fun _ _ _ _ => False)
private def v3cTag (SSc STag : Spec [i64] [i32]) (p : BitVec 64) (t : BitVec 32)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  v3cPtr SSc p Q0
    (fun m' => STag (p, ()) m' (fun v m'' => if v.1 = t then K m'' else Q0 m'')
      (fun _ _ _ _ => False)) m
private def v3cU8Z (SU8 : Spec [i64, i32] [i32]) (p : BitVec 64) (off : BitVec 32)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  SU8 (p, off, ()) m (fun v m' => if v.1 = 0#32 then K m' else Q0 m') (fun _ _ _ _ => False)
private def v3cNz {as : List Ty} (S : Spec as [i32]) (xs : Tup Val as)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  S xs m (fun v m' => if v.1 = 0#32 then Q0 m' else K m') (fun _ _ _ _ => False)
private def v3cCall {as : List Ty} (S : Spec as [i32]) (xs : Tup Val as)
    (Q : Post [i32]) (m : Mem 64) : Prop :=
  S xs m Q (fun _ _ _ _ => False)
private def v3cList1 (SSc : Spec [i64] [i32]) (SGet : Spec [i64, i32] [i64]) (p : BitVec 64)
    (Q0 : Mem 64 → Prop) (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  v3cPtr SSc p Q0 (v3cGet SGet p 1#32 fun tl m1 =>
    if tl = 1#64 then v3cGet SGet p 0#32 K m1 else Q0 m1) m
private theorem v3m_sc : V3nSpecMono lkIsScalarSpec := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkIsScalarSpec] at h ⊢
  by_cases hs : isTaggedScalar p = true
  · rw [ite_eq_left hs] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hs] at h ⊢; exact hi _ _ h
private theorem v3m_tag : V3nSpecMono lkObjTagSpec := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkObjTagSpec] at h ⊢
  by_cases hs : isTaggedScalar p = true
  · rw [ite_eq_left hs] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨hd, F, hm, hk⟩; exact ⟨hd, F, hm, hi _ _ hk⟩
private theorem v3m_get : V3nSpecMono lkCtorGetSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, F, hm, hk⟩ hi; exact ⟨v, F, hm, hi _ _ hk⟩
private theorem v3m_u8 : V3nSpecMono lkCtorGetU8Spec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, F, hm, hk⟩ hi; exact ⟨v, F, hm, hi _ _ hk⟩
private theorem v3m_s1 : V3nSpecMono lkScNameIsStr1SoundSpec := by
  rintro ⟨_, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, nm, R, hR, hn, hm, hk⟩ hi
  exact ⟨H, mO, nm, R, hR, hn, hm, hi _ _ hk⟩
private theorem v3m_s2 : V3nSpecMono lkScNameIsStr2SoundSpec := by
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, nm, R, hR, hn, hm, hk⟩ hi
  exact ⟨H, mO, nm, R, hR, hn, hm, hi _ _ hk⟩
private theorem v3m_bvar : V3nSpecMono lkScExprIsBvarSoundSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, mO, e, R, hR, he, hm, hk⟩ hi
  exact ⟨H, mO, e, R, hR, he, hm, hi _ _ hk⟩
private theorem v3_ite_elim {c : Prop} [Decidable c] {A B P : Prop} (h : if c then A else B)
    (ht : c → A → P) (hf : ¬c → B → P) : P := by
  by_cases hc : c
  · exact ht hc (by simpa [hc] using h)
  · exact hf hc (by simpa [hc] using h)
private theorem v3_wp_find {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SFind : Spec [i64, i64, i64] [i64]}
    (hFind : Γ.Has "lk_sc_env_find_local" SFind) (mFind : V3nSpecMono SFind)
    {pool envRaw nm : BitVec 64} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : v3cFind SFind pool envRaw nm K m)
    (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_sc_env_find_local"
      (Arg.var pool, Arg.var envRaw, Arg.var nm, ()) k) m := by
  apply wp_call_of_spec; apply hFind
  exact mFind _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hv => hk v m' hv
private theorem v3_wp_get {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SGet : Spec [i64, i32] [i64]}
    (hGet : Γ.Has "lk_ctor_get" SGet) (mGet : V3nSpecMono SGet)
    {p : BitVec 64} {idx : BitVec 32} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : v3cGet SGet p idx K m)
    (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
      (Arg.var p, Arg.imm idx, ()) k) m := by
  apply wp_call_of_spec; apply hGet
  exact mGet _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hv => hk v m' hv
private theorem v3_wp_ptr {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc : Spec [i64] [i32]}
    (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : V3nSpecMono SSc)
    {p : BitVec 64} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : v3cPtr SSc p (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ())) e)) m := by
  refine v3_ite_elim h (fun hp h0 => by subst hp; c0_hsteps; exact h0) fun hne hs => ?_
  c0_hsteps; c0_hcall hSc
  exact mSc _ _ _ _ _ _ hs fun ⟨tv, ⟨⟩⟩ m' hv =>
    v3_ite_elim hv (fun he hK => by dsimp only at he; subst he; c0_hsteps; exact hk m' hK)
      (fun hne' h0 => by dsimp only at hne'; c0_hsteps; exact h0)
private theorem v3_wp_tag {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc STag : Spec [i64] [i32]}
    (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : V3nSpecMono SSc)
    (hTag : Γ.Has "lk_obj_tag" STag) (mTag : V3nSpecMono STag)
    {p : BitVec 64} {t : BitVec 32} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : v3cTag SSc STag p t (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ()))
                (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, ()) fun p4 =>
                  .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                          args := (Arg.var p4.fst, Arg.imm t, ()) } fun p5 =>
                    .jnz (Arg.var p5.fst) (.ret (Arg.imm 0#32, ())) e))) m := by
  refine v3_wp_ptr hSc mSc h fun m' ht => ?_
  c0_hcall hTag
  exact mTag _ _ _ _ _ _ ht fun ⟨tv, ⟨⟩⟩ m'' hv =>
    v3_ite_elim hv (fun he hK => by dsimp only at he; subst he; c0_hsteps; exact hk m'' hK)
      (fun hne h0 => by dsimp only at hne; c0_hsteps; exact h0)
private theorem v3_wp_u8z {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SU8 : Spec [i64, i32] [i32]}
    (hU8 : Γ.Has "lk_ctor_get_uint8" SU8) (mU8 : V3nSpecMono SU8)
    {p : BitVec 64} {off : BitVec 32} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : v3cU8Z SU8 p off (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.call (as := [i64, i32]) (bs := [i32]) "lk_ctor_get_uint8"
        (Arg.var p, Arg.imm off, ()) fun p1 =>
        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var p1.fst, Arg.imm 0#32, ()) } fun p2 =>
          .jnz (Arg.var p2.fst) (.ret (Arg.imm 0#32, ())) e) m := by
  c0_hcall hU8
  exact mU8 _ _ _ _ _ _ h fun ⟨b, ⟨⟩⟩ m' hv =>
    v3_ite_elim hv (fun he hK => by dsimp only at he; subst he; c0_hsteps; exact hk m' hK)
      (fun hne h0 => by dsimp only at hne; c0_hsteps; exact h0)
private theorem v3_wp_nz {Γ : Env} {Q : Post [i32]} {X : XPost}
    {fn : String} {as : List Ty} {S : Spec as [i32]}
    (hF : Γ.Has fn S) (mF : V3nSpecMono S) {args : Tup (Arg Val) as}
    {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : v3cNz S (vals args) (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.call (as := as) (bs := [i32]) fn args fun p =>
        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.imm 0#32, ()) } fun p1 =>
          .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ())) e) m := by
  c0_hcall hF
  exact mF _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ m' hv =>
    v3_ite_elim hv (fun he h0 => by dsimp only at he; subst he; c0_hsteps; exact h0)
      (fun hne hK => by dsimp only at hne; c0_hsteps; exact hk m' hK)
private theorem v3_wp_eq64 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {v c : BitVec 64} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : (if v = c then K else fun m' => Q (0#32, ()) m') m)
    (hk : v = c → K m → wp Γ Q X e m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               args := (Arg.var v, Arg.imm c, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ())) e) m := by
  by_cases hv : v = c
  · subst hv; c0_hsteps; exact hk rfl (by simpa using h)
  · c0_hsteps; simpa [hv] using h
private theorem v3_wp_list1 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc : Spec [i64] [i32]} {SGet : Spec [i64, i32] [i64]}
    (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : V3nSpecMono SSc)
    (hGet : Γ.Has "lk_ctor_get" SGet) (mGet : V3nSpecMono SGet)
    {p : BitVec 64} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : v3cList1 SSc SGet p (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ()))
                (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                  (Arg.var p, Arg.imm 1#32, ()) fun p4 =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (Arg.var p4.fst, Arg.imm 1#64, ()) } fun p5 =>
                    .jnz (Arg.var p5.fst) (.ret (Arg.imm 0#32, ()))
                      (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                        (Arg.var p, Arg.imm 0#32, ()) k)))) m := by
  refine v3_wp_ptr hSc mSc h fun m1 ht => v3_wp_get hGet mGet ht fun tl m2 htl => ?_
  by_cases he : tl = 1#64
  · subst he; c0_hsteps; exact v3_wp_get hGet mGet (by simpa using htl) hk
  · c0_hsteps; simpa [he] using htl
local macro "v3Get" hGet:ident mGet:ident v:ident h:ident : tactic =>
  `(tactic| (
    first | refine v3_wp_get $hGet $mGet $h fun $v _ _ => ?_
          | refine v3_wp_find $hGet $mGet $h fun $v _ _ => ?_
    clear $h:ident; rename_i $h:ident))
local macro "v3Ptr" hSc:ident mSc:ident h:ident : tactic =>
  `(tactic| (refine v3_wp_ptr $hSc $mSc $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "v3Tag" hSc:ident mSc:ident hTag:ident mTag:ident h:ident : tactic =>
  `(tactic| (
    refine v3_wp_tag $hSc $mSc $hTag $mTag $h fun _ _ => ?_
    clear $h:ident; rename_i $h:ident))
local macro "v3U8Z" hU8:ident mU8:ident h:ident : tactic =>
  `(tactic| (refine v3_wp_u8z $hU8 $mU8 $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "v3Nz" hF:ident mF:ident h:ident : tactic =>
  `(tactic| (refine v3_wp_nz $hF $mF $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "v3Eq" h:ident : tactic =>
  `(tactic| (refine v3_wp_eq64 $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "v3L1" hSc:ident mSc:ident hGet:ident mGet:ident v:ident h:ident : tactic =>
  `(tactic| (
    refine v3_wp_list1 $hSc $mSc $hGet $mGet $h fun $v _ _ => ?_
    clear $h:ident; rename_i $h:ident))
private theorem v3_ro_g3 {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {v0 v1 v2 v3 : BitVec 64} {rest : List (BitVec 64)} {sc : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: v3 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v3, ()) m) : lkCtorGetSpec (p, 3#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 3 (by simp) (by decide) hQ
private theorem v3_ro_g4 {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {v0 v1 v2 v3 v4 : BitVec 64} {rest : List (BitVec 64)} {sc : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: v3 :: v4 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v4, ()) m) : lkCtorGetSpec (p, 4#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 4 (by simp) (by decide) hQ
private theorem v3_ro_g5 {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {v0 v1 v2 v3 v4 v5 : BitVec 64} {rest : List (BitVec 64)} {sc : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v5, ()) m) : lkCtorGetSpec (p, 5#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 5 (by simp) (by decide) hQ
private theorem v3_u8Ind {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64}
    {objs : List (BitVec 64)} {b0 : UInt8} {iu : Bool} {rest : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hl : objs.length = 6) (hr : rest.length = 5)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p 0 objs (b0 :: (if iu then 1 else 0) :: rest))
    (hm : (Eq mObj ⋆ R) m)
    (h1 : iu = true → Q (1#32, ()) m) (h0 : iu = false → Q (0#32, ()) m) :
    lkCtorGetU8Spec (p, 49#32, ()) m Q X := by
  have hoff : BitVec.ofNat 32 (objs.length * 8 + 1) = 49#32 := by rw [hl]
  rw [← hoff]
  refine ro_ctor_get_u8 hRo hC hm 1 (by simp) (by simp [hr]) (by rw [hl]; decide) ?_
  cases iu with | true => exact h1 rfl | false => exact h0 rfl
private theorem v3_u8Ctor {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64}
    {objs : List (BitVec 64)} {iu : Bool} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hl : objs.length = 5)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p 0 objs [if iu then 1 else 0])
    (hm : (Eq mObj ⋆ R) m)
    (h1 : iu = true → Q (1#32, ()) m) (h0 : iu = false → Q (0#32, ()) m) :
    lkCtorGetU8Spec (p, 40#32, ()) m Q X := by
  have hoff : BitVec.ofNat 32 (objs.length * 8 + 0) = 40#32 := by rw [hl]
  rw [← hoff]
  refine ro_ctor_get_u8 hRo hC hm 0 (by simp) (by simp) (by rw [hl]; decide) ?_
  cases iu with | true => exact h1 rfl | false => exact h0 rfl
private theorem v3_cPtr_ctor {H : LkHeapMap} {m : Mem 64} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {Q0 K : Mem 64 → Prop}
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hK : K m) :
    v3cPtr lkIsScalarSpec p Q0 K m := by
  obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
  simp only [v3cPtr, lkIsScalarSpec, hne, hns, Bool.false_eq_true, ↓reduceIte]; exact hK
private theorem v3_cTag_forallE {H : LkHeapMap} {mO m : Mem 64} {e : BitVec 64} {eV : LkExpr}
    {R : Mem 64 → Prop} {Q0 K : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO) (he : LiveExprIn H e eV) (hm : (Eq mO ⋆ R) m)
    (h0 : (∀ n d b bi, eV ≠ .forallE n d b bi) → Q0 m)
    (hK : ∀ n d b bi np dp bp, eV = .forallE n d b bi →
      LkTwoZoneCtor H LkPersistMap.empty e 7 [np, dp, bp]
        (scalarToBytes i64 eV.data ++ [bi.toU8.toNat.toUInt8]) →
      LiveExprIn H dp d → LiveExprIn H bp b → K m) :
    v3cTag lkIsScalarSpec lkObjTagSpec e 7#32 Q0 K m := by
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even he
  have hns : isTaggedScalar e = false := by unfold isTaggedScalar; simp [hev]
  simp only [v3cTag, v3cPtr, lkIsScalarSpec, hne, hns, Bool.false_eq_true, ↓reduceIte]
  rcases (sc_expr_is_forallE_or_ne7 he).symm with
    hne7 | ⟨n, d, b, bi, np, dp, bp, rfl, hC, _, hd, hb⟩
  · refine ro_liveExpr_tag_spec hRo he hm ?_
    dsimp only; rw [ite_eq_right hne7]; refine h0 ?_
    intro n d b bi hEq; subst hEq; exact hne7 rfl
  · refine ro_ctor_tag hRo hC hm ?_
    dsimp only; rw [ite_eq_left rfl]; exact hK n d b bi np dp bp rfl hC hd hb
private theorem v3_lNilIff {α : Type} {H : LkHeapMap} {R : α → BitVec 64 → Prop}
    {xs : List α} {p : BitVec 64}
    (hl : LkListRealizes H LkPersistMap.empty R xs p) : p = 1#64 ↔ xs = [] := by
  cases xs with
  | nil => exact ⟨fun _ => rfl, fun _ => hl⟩
  | cons a rest =>
    rcases hl with ⟨_, _, hC, _, _⟩; obtain ⟨_, hns, _⟩ := liveCtor_extract_lt hC
    exact ⟨fun h => by rw [h] at hns; simp [isTaggedScalar] at hns, fun h => by cases h⟩
private theorem v3_cList1_names {H : LkHeapMap} {mO m : Mem 64} {p : BitVec 64} {xs : List LkName}
    {R : Mem 64 → Prop} {Q0 : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO)
    (hl : LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) xs p)
    (hm : (Eq mO ⋆ R) m) (h0 : (∀ a, xs ≠ [a]) → Q0 m)
    (hK : ∀ a ap, xs = [a] → LiveNameIn H ap a → K ap m) :
    v3cList1 lkIsScalarSpec lkCtorGetSpec p Q0 K m := by
  cases xs with
  | nil =>
    rw [hl]; dsimp only [v3cList1, v3cPtr, lkIsScalarSpec]
    have h1 : isTaggedScalar 1#64 = true := by decide
    simp only [h1, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide,
      show (1#32 : BitVec 32) ≠ 0#32 by decide]
    exact h0 (fun _ h => by cases h)
  | cons a rest =>
    rcases hl with ⟨ap, tp, hC, ha, ht⟩
    refine v3_cPtr_ctor hC (ro_ctor_get1 hRo hC hm ?_); dsimp only
    by_cases htp : tp = 1#64
    · rw [ite_eq_left htp]
      exact ro_ctor_get0 hRo hC hm (hK a ap (by rw [(v3_lNilIff ht).mp htp]) ha)
    · rw [ite_eq_right htp]
      exact h0 (fun a' heq => by injection heq with _ hr; exact htp ((v3_lNilIff ht).mpr hr))
private theorem v3_nEq1 {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {n : Nat}
    (hRo : LkDecodeObjsRo H mObj) (hn : LiveNatIn H p n) : p = 1#64 ↔ n = 0 := by
  simpa [roBvarIdx] using sc_liveNat_eq_box_iff hRo hn (idx := 0#64)
private theorem v3_nEq3 {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {n : Nat}
    (hRo : LkDecodeObjsRo H mObj) (hn : LiveNatIn H p n) : p = 3#64 ↔ n = 1 := by
  simpa [roBvarIdx] using sc_liveNat_eq_box_iff hRo hn (idx := 1#64)
private theorem v3_nEq5 {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {n : Nat}
    (hRo : LkDecodeObjsRo H mObj) (hn : LiveNatIn H p n) : p = 5#64 ↔ n = 2 := by
  simpa [roBvarIdx] using sc_liveNat_eq_box_iff hRo hn (idx := 2#64)
private theorem v3_ciNe5 {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) :
    ∃ (tag : Nat) (vp : BitVec 64), LkTwoZoneCtor H LkPersistMap.empty p tag [vp] [] ∧
      ((BitVec.ofNat 32 tag ≠ 5#32 ∧ ∀ iv, ci ≠ .inductInfo iv) ∨
       (tag = 5 ∧ ∃ iv, ci = .inductInfo iv ∧ iv.Realizes H LkPersistMap.empty vp)) := by
  cases ci with
  | inductInfo iv => rcases h with ⟨vp, hC, hv⟩; exact ⟨5, vp, hC, Or.inr ⟨rfl, iv, rfl, hv⟩⟩
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | ctorInfo _ | recInfo _ =>
    rcases h with ⟨vp, hC, _⟩; exact ⟨_, vp, hC, Or.inl ⟨by decide, fun _ h => by cases h⟩⟩
private theorem v3_ciNe6 {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) :
    ∃ (tag : Nat) (vp : BitVec 64), LkTwoZoneCtor H LkPersistMap.empty p tag [vp] [] ∧
      ((BitVec.ofNat 32 tag ≠ 6#32 ∧ ∀ cv, ci ≠ .ctorInfo cv) ∨
       (tag = 6 ∧ ∃ cv, ci = .ctorInfo cv ∧ cv.Realizes H LkPersistMap.empty vp)) := by
  cases ci with
  | ctorInfo cv => rcases h with ⟨vp, hC, hv⟩; exact ⟨6, vp, hC, Or.inr ⟨rfl, cv, rfl, hv⟩⟩
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | recInfo _ =>
    rcases h with ⟨vp, hC, _⟩; exact ⟨_, vp, hC, Or.inl ⟨by decide, fun _ h => by cases h⟩⟩
private theorem v3_eTp {H : LkHeapMap} {mO m : Mem 64} {pool e uNm : BitVec 64}
    {eV : LkExpr} {unV : LkName} {R : Mem 64 → Prop} {Q0 K : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO) (he : LiveExprIn H e eV) (hu : LiveNameIn H uNm unV)
    (hm : (Eq mO ⋆ R) m)
    (h0 : eV ≠ .sort (.succ (.param unV)) → Q0 m)
    (h1 : eV = .sort (.succ (.param unV)) → K m) :
    v3cNz lkV3nIsTypeParamSpec (pool, e, uNm, ()) Q0 K m :=
  ⟨H, mO, eV, unV, R, hRo, he, hu, hm, by
    by_cases h : eV = .sort (.succ (.param unV))
    · rw [ite_eq_left h]; dsimp only; rw [ite_eq_right (by decide)]; exact h1 h
    · rw [ite_eq_right h]; dsimp only; rw [ite_eq_left rfl]; exact h0 h⟩
private theorem v3_eS1 {H : LkHeapMap} {mO m : Mem 64} {nm sz w0 w1 : BitVec 64}
    {nmV : LkName} {R : Mem 64 → Prop} {Q0 K : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO) (hn : LiveNameIn H nm nmV) (hm : (Eq mO ⋆ R) m)
    (h0 : roNameIsStr1Pure (lkNameToRo nmV) sz w0 w1 ≠ true → Q0 m)
    (h1 : roNameIsStr1Pure (lkNameToRo nmV) sz w0 w1 = true → K m) :
    v3cNz lkScNameIsStr1SoundSpec (nm, sz, w0, w1, ()) Q0 K m :=
  ⟨H, mO, nmV, R, hRo, hn, hm, by
    by_cases h : roNameIsStr1Pure (lkNameToRo nmV) sz w0 w1 = true
    · rw [ite_eq_left h]; dsimp only; rw [ite_eq_right (by decide)]; exact h1 h
    · rw [ite_eq_right h]; dsimp only; rw [ite_eq_left rfl]; exact h0 h⟩
private theorem v3_eS2 {H : LkHeapMap} {mO m : Mem 64} {nm pSz pW0 pW1 sSz sW0 : BitVec 64}
    {nmV : LkName} {R : Mem 64 → Prop} {Q0 K : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO) (hn : LiveNameIn H nm nmV) (hm : (Eq mO ⋆ R) m)
    (h0 : roNameIsStr2Pure (lkNameToRo nmV) pSz pW0 pW1 sSz sW0 ≠ true → Q0 m)
    (h1 : roNameIsStr2Pure (lkNameToRo nmV) pSz pW0 pW1 sSz sW0 = true → K m) :
    v3cNz lkScNameIsStr2SoundSpec (nm, pSz, pW0, pW1, sSz, sW0, ()) Q0 K m :=
  ⟨H, mO, nmV, R, hRo, hn, hm, by
    by_cases h : roNameIsStr2Pure (lkNameToRo nmV) pSz pW0 pW1 sSz sW0 = true
    · rw [ite_eq_left h]; dsimp only; rw [ite_eq_right (by decide)]; exact h1 h
    · rw [ite_eq_right h]; dsimp only; rw [ite_eq_left rfl]; exact h0 h⟩
private theorem v3_eBvar {H : LkHeapMap} {mO m : Mem 64} {e idx : BitVec 64} {eV : LkExpr}
    {R : Mem 64 → Prop} {Q0 K : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO) (he : LiveExprIn H e eV) (hm : (Eq mO ⋆ R) m)
    (h0 : eV ≠ .bvar (roBvarIdx idx) → Q0 m)
    (h1 : eV = .bvar (roBvarIdx idx) → K m) :
    v3cNz lkScExprIsBvarSoundSpec (e, idx, ()) Q0 K m :=
  ⟨H, mO, eV, R, hRo, he, hm, by
    by_cases h : eV = .bvar (roBvarIdx idx)
    · rw [ite_eq_left h]; dsimp only; rw [ite_eq_right (by decide)]; exact h1 h
    · rw [ite_eq_right h]; dsimp only; rw [ite_eq_left rfl]; exact h0 h⟩
private theorem v3_eC1BvarNz {H : LkHeapMap} {mO m : Mem 64} {pool e sz w0 uNm bv : BitVec 64}
    {eV : LkExpr} {unV : LkName} {R : Mem 64 → Prop} {Q0 K : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mO) (he : LiveExprIn H e eV) (hu : LiveNameIn H uNm unV)
    (hm : (Eq mO ⋆ R) m)
    (h0 : ¬ LkExprIsC1Bvar eV sz w0 unV bv → Q0 m)
    (h1 : LkExprIsC1Bvar eV sz w0 unV bv → K m) :
    v3cNz lkV3nIsC1BvarSpec (pool, e, sz, w0, uNm, bv, ()) Q0 K m :=
  ⟨H, mO, eV, unV, R, hRo, he, hu, hm, fun r hr hiff => by
    rcases hr with rfl | rfl
    · rw [ite_eq_left rfl]; exact h0 fun hc => by cases hiff.mpr hc
    · rw [ite_eq_right (by decide)]; exact h1 (hiff.mp rfl)⟩
private def v3nListCpsCons (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (SBvar : Spec [i64, i64] [i32]) (STp : Spec [i64, i64, i64] [i32])
    (SC1B : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (pool envRaw consNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  v3cFind SFind pool envRaw consNm (fun cci =>
    v3cTag SSc STag cci 6#32 Q0 (v3cGet SGet cci 0#32 fun kv =>
      v3cPtr SSc kv Q0 (v3cU8Z SU8 kv 40#32 Q0 (v3cGet SGet kv 2#32 fun kcidx =>
        if kcidx = 3#64 then v3cGet SGet kv 3#32 fun knp =>
          if knp = 3#64 then v3cGet SGet kv 4#32 fun knf =>
            if knf = 5#64 then v3cGet SGet kv 0#32 fun kcv =>
              v3cGet SGet kcv 1#32 fun klps =>
                v3cList1 SSc SGet klps Q0 fun ku => v3cGet SGet kcv 2#32 fun kty =>
                  v3cTag SSc STag kty 7#32 Q0 (v3cGet SGet kty 1#32 fun kd0 =>
                    v3cNz STp (pool, kd0, ku, ()) Q0 (v3cGet SGet kty 2#32 fun b1 =>
                      v3cTag SSc STag b1 7#32 Q0 (v3cGet SGet b1 1#32 fun bd1 =>
                        v3cNz SBvar (bd1, 0#64, ()) Q0 (v3cGet SGet b1 2#32 fun b2 =>
                          v3cTag SSc STag b2 7#32 Q0 (v3cGet SGet b2 1#32 fun bd2 =>
                            v3cNz SC1B (pool, bd2, 5#64, 0x000000007473694C#64, ku, 1#64, ()) Q0
                              (v3cGet SGet b2 2#32 fun ret =>
                                v3cCall SC1B
                                  (pool, ret, 5#64, 0x000000007473694C#64, ku, 2#64, ()) Q))))))
            else Q0
          else Q0
        else Q0)))) m
private def v3nListCpsNil (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (SBvar : Spec [i64, i64] [i32]) (STp : Spec [i64, i64, i64] [i32])
    (SC1B : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (pool envRaw nilNm consNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  v3cFind SFind pool envRaw nilNm (fun nci =>
    v3cTag SSc STag nci 6#32 Q0 (v3cGet SGet nci 0#32 fun nv =>
      v3cPtr SSc nv Q0 (v3cU8Z SU8 nv 40#32 Q0 (v3cGet SGet nv 2#32 fun ncidx =>
        if ncidx = 1#64 then v3cGet SGet nv 3#32 fun nnp =>
          if nnp = 3#64 then v3cGet SGet nv 4#32 fun nnf =>
            if nnf = 1#64 then v3cGet SGet nv 0#32 fun ncv =>
              v3cGet SGet ncv 1#32 fun nlps =>
                v3cList1 SSc SGet nlps Q0 fun nu => v3cGet SGet ncv 2#32 fun nty =>
                  v3cTag SSc STag nty 7#32 Q0 (v3cGet SGet nty 1#32 fun nd0 =>
                    v3cNz STp (pool, nd0, nu, ()) Q0 (v3cGet SGet nty 2#32 fun nb0 =>
                      v3cNz SC1B (pool, nb0, 5#64, 0x000000007473694C#64, nu, 0#64, ()) Q0
                        (v3nListCpsCons SFind SSc STag SGet SU8 SBvar STp SC1B
                          pool envRaw consNm Q)))
            else Q0
          else Q0
        else Q0)))) m
private def v3nListCpsInd (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (SS1 : Spec [i64, i64, i64, i64] [i32]) (SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (SBvar : Spec [i64, i64] [i32]) (STp : Spec [i64, i64, i64] [i32])
    (SC1B : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (pool envRaw listNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  v3cFind SFind pool envRaw listNm (fun ci =>
    v3cTag SSc STag ci 5#32 Q0 (v3cGet SGet ci 0#32 fun iv =>
      v3cPtr SSc iv Q0 (v3cU8Z SU8 iv 49#32 Q0 (v3cGet SGet iv 1#32 fun np =>
        if np = 3#64 then v3cGet SGet iv 2#32 fun ni =>
          if ni = 1#64 then v3cGet SGet iv 5#32 fun nn =>
            if nn = 1#64 then v3cGet SGet iv 3#32 fun all =>
              v3cList1 SSc SGet all Q0 fun a0 =>
                v3cNz SS1 (a0, 5#64, 0x000000007473694C#64, 0#64, ()) Q0
                  (v3cGet SGet iv 4#32 fun cs =>
                    v3cPtr SSc cs Q0 (v3cGet SGet cs 0#32 fun nilNm =>
                      v3cGet SGet cs 1#32 fun cs1 =>
                        v3cList1 SSc SGet cs1 Q0 fun consNm =>
                          v3cNz SS2
                            (nilNm, 5#64, 0x000000007473694C#64, 0#64, 4#64, 0x6C696E#64, ()) Q0
                            (v3cNz SS2
                              (consNm, 5#64, 0x000000007473694C#64, 0#64, 5#64, 0x736E6F63#64, ())
                              Q0 (v3cGet SGet iv 0#32 fun cv =>
                                v3cPtr SSc cv Q0 (v3cGet SGet cv 1#32 fun lps =>
                                  v3cList1 SSc SGet lps Q0 fun uNm =>
                                    v3cGet SGet cv 2#32 fun ty =>
                                      v3cTag SSc STag ty 7#32 Q0 (v3cGet SGet ty 1#32 fun d0 =>
                                        v3cNz STp (pool, d0, uNm, ()) Q0
                                          (v3cGet SGet ty 2#32 fun b0 =>
                                            v3cNz STp (pool, b0, uNm, ()) Q0
                                              (v3nListCpsNil SFind SSc STag SGet SU8 SBvar STp SC1B
                                                pool envRaw nilNm consNm Q))))))))
            else Q0
          else Q0
        else Q0)))) m
private theorem v3nListCps_wp (Γ : Env)
    {SFind : Spec [i64, i64, i64] [i64]} {SSc STag : Spec [i64] [i32]}
    {SGet : Spec [i64, i32] [i64]} {SU8 : Spec [i64, i32] [i32]}
    {SS1 : Spec [i64, i64, i64, i64] [i32]} {SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {SBvar : Spec [i64, i64] [i32]} {STp : Spec [i64, i64, i64] [i32]}
    {SC1B : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (mFind : V3nSpecMono SFind) (mSc : V3nSpecMono SSc) (mTag : V3nSpecMono STag)
    (mGet : V3nSpecMono SGet) (mU8 : V3nSpecMono SU8) (mS1 : V3nSpecMono SS1)
    (mS2 : V3nSpecMono SS2) (mBvar : V3nSpecMono SBvar) (mTp : V3nSpecMono STp)
    (mC1B : V3nSpecMono SC1B)
    (hFind : Γ.Has "lk_sc_env_find_local" SFind) (hSc : Γ.Has "lk_is_scalar" SSc)
    (hTag : Γ.Has "lk_obj_tag" STag) (hGet : Γ.Has "lk_ctor_get" SGet)
    (hU8 : Γ.Has "lk_ctor_get_uint8" SU8) (hS1 : Γ.Has "lk_sc_name_is_str1" SS1)
    (hS2 : Γ.Has "lk_sc_name_is_str2" SS2) (hBvar : Γ.Has "lk_sc_expr_is_bvar" SBvar)
    (hTp : Γ.Has "lk_v3n_is_type_param" STp) (hC1B : Γ.Has "lk_v3n_is_c1_bvar" SC1B)
    {pool envRaw listNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : v3nListCpsInd SFind SSc STag SGet SU8 SS1 SS2 SBvar STp SC1B pool envRaw listNm Q m) :
    Func.wp Γ lk_v3n_env_has_canon_list.body (pool, envRaw, listNm, ()) m Q X := by
  dsimp [lk_v3n_env_has_canon_list]; unfold Func.wp lk_v3n_env_has_canon_list_body
  unfold v3nListCpsInd at h; extract_lets at h
  v3Get hFind mFind ci h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet iv h
  v3Ptr hSc mSc h; v3U8Z hU8 mU8 h; v3Get hGet mGet np h; v3Eq h
  v3Get hGet mGet ni h; v3Eq h; v3Get hGet mGet nn h; v3Eq h
  v3Get hGet mGet all h; v3L1 hSc mSc hGet mGet a0 h; v3Nz hS1 mS1 h
  v3Get hGet mGet cs h; v3Ptr hSc mSc h; v3Get hGet mGet nilNm h
  v3Get hGet mGet cs1 h; v3L1 hSc mSc hGet mGet consNm h
  v3Nz hS2 mS2 h; v3Nz hS2 mS2 h
  v3Get hGet mGet cv h; v3Ptr hSc mSc h; v3Get hGet mGet lps h
  v3L1 hSc mSc hGet mGet uNm h; v3Get hGet mGet ty h
  v3Tag hSc mSc hTag mTag h; v3Get hGet mGet d0 h; v3Nz hTp mTp h
  v3Get hGet mGet b0 h; v3Nz hTp mTp h
  unfold v3nListCpsNil at h; extract_lets at h
  v3Get hFind mFind nci h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet nv h
  v3Ptr hSc mSc h; v3U8Z hU8 mU8 h; v3Get hGet mGet ncidx h; v3Eq h
  v3Get hGet mGet nnp h; v3Eq h; v3Get hGet mGet nnf h; v3Eq h
  v3Get hGet mGet ncv h; v3Get hGet mGet nlps h; v3L1 hSc mSc hGet mGet nu h
  v3Get hGet mGet nty h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet nd0 h; v3Nz hTp mTp h
  v3Get hGet mGet nb0 h; v3Nz hC1B mC1B h
  unfold v3nListCpsCons at h; extract_lets at h
  v3Get hFind mFind cci h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet kv h
  v3Ptr hSc mSc h; v3U8Z hU8 mU8 h; v3Get hGet mGet kcidx h; v3Eq h
  v3Get hGet mGet knp h; v3Eq h; v3Get hGet mGet knf h; v3Eq h
  v3Get hGet mGet kcv h; v3Get hGet mGet klps h; v3L1 hSc mSc hGet mGet ku h
  v3Get hGet mGet kty h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet kd0 h; v3Nz hTp mTp h
  v3Get hGet mGet b1 h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet bd1 h; v3Nz hBvar mBvar h
  v3Get hGet mGet b2 h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet bd2 h; v3Nz hC1B mC1B h
  v3Get hGet mGet ret h; c0_hcall hC1B
  exact mC1B _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h
private theorem v3_env_ro_objs {rt envRaw : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m) :
    ∃ mO Robj, LkDecodeObjsRo st.1 mO ∧ (Eq mO ⋆ Robj) m := by
  obtain ⟨_, mO, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj (by framecalc using hm :
    (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m)
  exact ⟨mO, _, hRo, by framecalc using hmSp⟩
private theorem v3nListCps_cons_core {SFind : Spec [i64, i64, i64] [i64]} {Req : Prop}
    {pool envRaw consP : BitVec 64} {st : DecodeSt} {d : LkDecodeEnvData}
    {Robj : Mem 64 → Prop} {mO m : Mem 64} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo st.1 mO) (hM : (Eq mO ⋆ Robj) m)
    (hCons : LiveNameIn st.1 consP (lkStrName2 "List" "cons"))
    (hReqCons : Req → ∃ kv, LkEnvHasEntry st.1 d (lkStrName2 "List" "cons") (.ctorInfo kv) ∧
      LkCtorIsCanonListCons kv)
    (hFind : ∀ nmPtr nmV K, LiveNameIn st.1 nmPtr nmV →
      (∀ ci, ((ci = 0#64 ∧ (Req → ∀ ciV, ¬ LkEnvHasEntry st.1 d nmV ciV)) ∨
        ∃ ciV, LiveCInfoIn st.1 ci ciV ∧ LkEnvHasEntry st.1 d nmV ciV ∧
          (Req → ∀ ciV', LkEnvHasEntry st.1 d nmV ciV' → ciV' = ciV)) → K ci m) →
      v3cFind SFind pool envRaw nmPtr K m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ kv, LkEnvHasEntry st.1 d (lkStrName2 "List" "cons") (.ctorInfo kv) ∧
        LkCtorIsCanonListCons kv) →
      (Req → r = 1#32) → Q (r, ()) m) :
    v3nListCpsCons SFind lkIsScalarSpec lkObjTagSpec lkCtorGetSpec lkCtorGetU8Spec
      lkScExprIsBvarSoundSpec lkV3nIsTypeParamSpec lkV3nIsC1BvarSpec pool envRaw consP Q m := by
  have hZ : ¬ Req → Q (0#32, ()) m := fun hnr =>
    hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun hr => absurd hr hnr)
  unfold v3nListCpsCons
  refine hFind consP (lkStrName2 "List" "cons") _ hCons fun cci hcci => ?_
  rcases hcci with ⟨rfl, hNone⟩ | ⟨cciV, hCciL, hCciE, hUniq⟩
  · dsimp only [v3cTag, v3cPtr]; rw [ite_eq_left rfl]
    exact hZ fun hr => by obtain ⟨kv, hkE, _⟩ := hReqCons hr; exact hNone hr _ hkE
  have hEqKv : ∀ hr : Req, ∃ kv, cciV = .ctorInfo kv ∧ LkCtorIsCanonListCons kv := fun hr => by
    obtain ⟨kv, hkE, hkC⟩ := hReqCons hr; exact ⟨kv, (hUniq hr _ hkE).symm, hkC⟩
  rcases v3_ciNe6 hCciL with ⟨kTag, kvp, hCcci, hCciC⟩
  refine v3_cPtr_ctor hCcci (ro_ctor_tag hRo hCcci hM ?_); dsimp only
  rcases hCciC with ⟨hne6, hNotC⟩ | ⟨rfl, ⟨⟨kNm, kLps, kTy⟩, kInd, kCidx, kNp, kNf, kIu⟩, rfl,
    kcvp, kindp, kcidxp, knpp, knfp, hCkv, hKcvR, _, hKcidxR, hKnpR, hKnfR⟩
  · rw [ite_eq_right hne6]
    exact hZ fun hr => by obtain ⟨kv, heq, _⟩ := hEqKv hr; exact hNotC kv heq
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCcci hM (v3_cPtr_ctor hCkv ?_)
  have hReqC : Req → LkCtorIsCanonListCons ⟨⟨kNm, kLps, kTy⟩, kInd, kCidx, kNp, kNf, kIu⟩ :=
    fun hr => by obtain ⟨kv, heq, hkC⟩ := hEqKv hr; injection heq with h'; subst h'; exact hkC
  refine v3_u8Ctor hRo rfl hCkv hM
    (fun hiu => by
      dsimp only; rw [ite_eq_right (by decide)]
      exact hZ fun hr => by have h := (hReqC hr).1; simp [hiu] at h)
    fun hKiu => ?_
  dsimp only; rw [ite_eq_left rfl]; refine ro_ctor_get2 hRo hCkv hM ?_; dsimp only
  by_cases hKcidx : kcidxp = 3#64
  · rw [ite_eq_left hKcidx]; have hKcidx1 := (v3_nEq3 hRo hKcidxR).mp hKcidx
    refine v3_ro_g3 hRo hCkv hM ?_; dsimp only
    by_cases hKnp : knpp = 3#64
    · rw [ite_eq_left hKnp]; have hKnp1 := (v3_nEq3 hRo hKnpR).mp hKnp
      refine v3_ro_g4 hRo hCkv hM ?_; dsimp only
      by_cases hKnf : knfp = 5#64
      · rw [ite_eq_left hKnf]; have hKnf2 := (v3_nEq5 hRo hKnfR).mp hKnf
        refine ro_ctor_get0 hRo hCkv hM ?_
        rcases hKcvR with ⟨_, klpp, ktyp, hCkcv, _, hKlpsR, hKtyR⟩
        refine ro_ctor_get1 hRo hCkcv hM ?_
        refine v3_cList1_names hRo hKlpsR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u, _, _, _, _, _, _, hlps, _⟩ := (hReqC hr).2.2.2.2.2; exact hne u hlps)
          fun ku kup hKlpsEq hKuR => ?_
        refine ro_ctor_get2 hRo hCkcv hM ?_
        refine v3_cTag_forallE hRo hKtyR hM
          (fun hne => hZ fun hr => by
            obtain ⟨_, n0, _, _, bi0, _, _, _, hty⟩ := (hReqC hr).2.2.2.2.2
            exact hne n0 _ _ bi0 hty)
          fun n0 d0 b1 bi0 _ d0p b1p hKtyEq hCkty hD0R hB1R => ?_
        refine ro_ctor_get1 hRo hCkty hM ?_
        refine v3_eTp hRo hD0R hKuR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u, _, _, _, _, _, _, hlps, hty⟩ := (hReqC hr).2.2.2.2.2
            rw [hKlpsEq] at hlps; injection hlps with hu; subst hu
            rw [hKtyEq] at hty; injection hty with _ hd _ _; exact hne hd)
          fun hD0Eq => ?_
        refine ro_ctor_get2 hRo hCkty hM ?_
        refine v3_cTag_forallE hRo hB1R hM
          (fun hne => hZ fun hr => by
            obtain ⟨_, _, n1, _, _, bi1, _, _, hty⟩ := (hReqC hr).2.2.2.2.2
            rw [hKtyEq] at hty; injection hty with _ _ hb _; exact hne n1 _ _ bi1 hb)
          fun n1 d1 b2 bi1 _ d1p b2p hB1Eq hCb1 hD1R hB2R => ?_
        refine ro_ctor_get1 hRo hCb1 hM ?_
        refine v3_eBvar hRo hD1R hM
          (fun hne => hZ fun hr => by
            obtain ⟨_, _, _, _, _, _, _, _, hty⟩ := (hReqC hr).2.2.2.2.2
            rw [hKtyEq, hB1Eq] at hty; injection hty with _ _ hb _; injection hb with _ hd _ _
            exact hne hd)
          fun hD1Eq => ?_
        refine ro_ctor_get2 hRo hCb1 hM ?_
        refine v3_cTag_forallE hRo hB2R hM
          (fun hne => hZ fun hr => by
            obtain ⟨_, _, _, n2, _, _, bi2, _, hty⟩ := (hReqC hr).2.2.2.2.2
            rw [hKtyEq, hB1Eq] at hty; injection hty with _ _ hb _; injection hb with _ _ hb2 _
            exact hne n2 _ _ bi2 hb2)
          fun n2 d2 ret bi2 _ d2p retp hB2Eq hCb2 hD2R hRetR => ?_
        refine ro_ctor_get1 hRo hCb2 hM ?_
        refine v3_eC1BvarNz hRo hD2R hKuR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u, _, _, _, _, _, _, hlps, hty⟩ := (hReqC hr).2.2.2.2.2
            rw [hKlpsEq] at hlps; injection hlps with hu; subst hu
            rw [hKtyEq, hB1Eq, hB2Eq] at hty
            injection hty with _ _ hb _; injection hb with _ _ hb2 _; injection hb2 with _ hd2 _ _
            exact hne ⟨lkStrName1 "List", hd2, v3n_nmListIff.mpr rfl⟩)
          fun hD2C1 => ?_
        rcases hD2C1 with ⟨d2Nm, hD2Eq, hD2Nm⟩; have hD2NmEq := v3n_nmListIff.mp hD2Nm
        refine ro_ctor_get2 hRo hCb2 hM ?_
        refine ⟨st.1, mO, ret, ku, Robj, hRo, hRetR, hKuR, hM, fun r hr hIff => ?_⟩
        refine hQ r hr (fun hr1 => ?_) (fun hReq => hIff.mpr ?_)
        · rcases hIff.mp hr1 with ⟨rNm, hRetEq, hRNm⟩
          have hRNmEq := v3n_nmListIff.mp hRNm
          have hKNmEq : kNm = lkStrName2 "List" "cons" := by
            rcases hCciE with ⟨_, _, _, _, _, hnm⟩; exact hnm
          exact ⟨_, hCciE, hKiu, hKcidx1, hKnp1, hKnf2, hKNmEq, ku, n0, n1, n2, bi0, bi1, bi2,
            hKlpsEq,
            by rw [hKtyEq, hD0Eq, hB1Eq, hD1Eq, hB2Eq, hD2Eq, hD2NmEq, hRetEq, hRNmEq]; rfl⟩
        · obtain ⟨u, _, _, _, _, _, _, hlps, hty⟩ := (hReqC hReq).2.2.2.2.2
          rw [hKlpsEq] at hlps; injection hlps with hu; subst hu
          rw [hKtyEq, hB1Eq, hB2Eq] at hty
          injection hty with _ _ hb _; injection hb with _ _ hb2 _; injection hb2 with _ _ hret _
          exact ⟨lkStrName1 "List", hret, v3n_nmListIff.mpr rfl⟩
      · rw [ite_eq_right hKnf]
        exact hZ fun hr => hKnf ((v3_nEq5 hRo hKnfR).mpr (hReqC hr).2.2.2.1)
    · rw [ite_eq_right hKnp]
      exact hZ fun hr => hKnp ((v3_nEq3 hRo hKnpR).mpr (hReqC hr).2.2.1)
  · rw [ite_eq_right hKcidx]
    exact hZ fun hr => hKcidx ((v3_nEq3 hRo hKcidxR).mpr (hReqC hr).2.1)
private theorem v3nListCps_nil_core {SFind : Spec [i64, i64, i64] [i64]} {Req : Prop}
    {pool envRaw nilP consP : BitVec 64} {st : DecodeSt} {d : LkDecodeEnvData}
    {Robj : Mem 64 → Prop} {mO m : Mem 64} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo st.1 mO) (hM : (Eq mO ⋆ Robj) m)
    (hNil : LiveNameIn st.1 nilP (lkStrName2 "List" "nil"))
    (hCons : LiveNameIn st.1 consP (lkStrName2 "List" "cons"))
    (hReqNil : Req →
      (∃ nv, LkEnvHasEntry st.1 d (lkStrName2 "List" "nil") (.ctorInfo nv) ∧
        LkCtorIsCanonListNil nv) ∧
      (∃ kv, LkEnvHasEntry st.1 d (lkStrName2 "List" "cons") (.ctorInfo kv) ∧
        LkCtorIsCanonListCons kv))
    (hFind : ∀ nmPtr nmV K, LiveNameIn st.1 nmPtr nmV →
      (∀ ci, ((ci = 0#64 ∧ (Req → ∀ ciV, ¬ LkEnvHasEntry st.1 d nmV ciV)) ∨
        ∃ ciV, LiveCInfoIn st.1 ci ciV ∧ LkEnvHasEntry st.1 d nmV ciV ∧
          (Req → ∀ ciV', LkEnvHasEntry st.1 d nmV ciV' → ciV' = ciV)) → K ci m) →
      v3cFind SFind pool envRaw nmPtr K m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 →
        (∃ nv, LkEnvHasEntry st.1 d (lkStrName2 "List" "nil") (.ctorInfo nv) ∧
          LkCtorIsCanonListNil nv) ∧
        (∃ kv, LkEnvHasEntry st.1 d (lkStrName2 "List" "cons") (.ctorInfo kv) ∧
          LkCtorIsCanonListCons kv)) →
      (Req → r = 1#32) → Q (r, ()) m) :
    v3nListCpsNil SFind lkIsScalarSpec lkObjTagSpec lkCtorGetSpec lkCtorGetU8Spec
      lkScExprIsBvarSoundSpec lkV3nIsTypeParamSpec lkV3nIsC1BvarSpec
      pool envRaw nilP consP Q m := by
  have hZ : ¬ Req → Q (0#32, ()) m := fun hnr =>
    hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun hr => absurd hr hnr)
  unfold v3nListCpsNil
  refine hFind nilP (lkStrName2 "List" "nil") _ hNil fun nci hnci => ?_
  rcases hnci with ⟨rfl, hNone⟩ | ⟨nciV, hNciL, hNciE, hUniq⟩
  · dsimp only [v3cTag, v3cPtr]; rw [ite_eq_left rfl]
    exact hZ fun hr => by obtain ⟨⟨nv, hnE, _⟩, _⟩ := hReqNil hr; exact hNone hr _ hnE
  have hEqNv : ∀ hr : Req, ∃ nv, nciV = .ctorInfo nv ∧ LkCtorIsCanonListNil nv := fun hr => by
    obtain ⟨⟨nv, hnE, hnC⟩, _⟩ := hReqNil hr; exact ⟨nv, (hUniq hr _ hnE).symm, hnC⟩
  rcases v3_ciNe6 hNciL with ⟨nTag, nvp, hCnci, hNciC⟩
  refine v3_cPtr_ctor hCnci (ro_ctor_tag hRo hCnci hM ?_); dsimp only
  rcases hNciC with ⟨hne6, hNotC⟩ | ⟨rfl, ⟨⟨nNm, nLps, nTy⟩, nInd, nCidx, nNp, nNf, nIu⟩, rfl,
    ncvp, nindp, ncidxp, nnpp, nnfp, hCnv, hNcvR, _, hNcidxR, hNnpR, hNnfR⟩
  · rw [ite_eq_right hne6]
    exact hZ fun hr => by obtain ⟨nv, heq, _⟩ := hEqNv hr; exact hNotC nv heq
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCnci hM (v3_cPtr_ctor hCnv ?_)
  have hReqN : Req → LkCtorIsCanonListNil ⟨⟨nNm, nLps, nTy⟩, nInd, nCidx, nNp, nNf, nIu⟩ :=
    fun hr => by obtain ⟨nv, heq, hnC⟩ := hEqNv hr; injection heq with h'; subst h'; exact hnC
  refine v3_u8Ctor hRo rfl hCnv hM
    (fun hiu => by
      dsimp only; rw [ite_eq_right (by decide)]
      exact hZ fun hr => by have h := (hReqN hr).1; simp [hiu] at h)
    fun hNiu => ?_
  dsimp only; rw [ite_eq_left rfl]; refine ro_ctor_get2 hRo hCnv hM ?_; dsimp only
  by_cases hNcidx : ncidxp = 1#64
  · rw [ite_eq_left hNcidx]; have hNcidx0 := (v3_nEq1 hRo hNcidxR).mp hNcidx
    refine v3_ro_g3 hRo hCnv hM ?_; dsimp only
    by_cases hNnp : nnpp = 3#64
    · rw [ite_eq_left hNnp]; have hNnp1 := (v3_nEq3 hRo hNnpR).mp hNnp
      refine v3_ro_g4 hRo hCnv hM ?_; dsimp only
      by_cases hNnf : nnfp = 1#64
      · rw [ite_eq_left hNnf]; have hNnf0 := (v3_nEq1 hRo hNnfR).mp hNnf
        refine ro_ctor_get0 hRo hCnv hM ?_
        rcases hNcvR with ⟨_, nlpp, ntyp, hCncv, _, hNlpsR, hNtyR⟩
        refine ro_ctor_get1 hRo hCncv hM ?_
        refine v3_cList1_names hRo hNlpsR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u, _, _, hlps, _⟩ := (hReqN hr).2.2.2.2.2; exact hne u hlps)
          fun nu nup hNlpsEq hNuR => ?_
        refine ro_ctor_get2 hRo hCncv hM ?_
        refine v3_cTag_forallE hRo hNtyR hM
          (fun hne => hZ fun hr => by
            obtain ⟨_, n0, bi0, _, hty⟩ := (hReqN hr).2.2.2.2.2; exact hne n0 _ _ bi0 hty)
          fun n0 d0 b0 bi0 _ d0p b0p hNtyEq hCnty hD0R hB0R => ?_
        refine ro_ctor_get1 hRo hCnty hM ?_
        refine v3_eTp hRo hD0R hNuR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u, _, _, hlps, hty⟩ := (hReqN hr).2.2.2.2.2
            rw [hNlpsEq] at hlps; injection hlps with hu; subst hu
            rw [hNtyEq] at hty; injection hty with _ hd _ _; exact hne hd)
          fun hD0Eq => ?_
        refine ro_ctor_get2 hRo hCnty hM ?_
        refine v3_eC1BvarNz hRo hB0R hNuR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u, _, _, hlps, hty⟩ := (hReqN hr).2.2.2.2.2
            rw [hNlpsEq] at hlps; injection hlps with hu; subst hu
            rw [hNtyEq] at hty; injection hty with _ _ hb _
            exact hne ⟨lkStrName1 "List", hb, v3n_nmListIff.mpr rfl⟩)
          fun hB0C1 => ?_
        rcases hB0C1 with ⟨b0Nm, hB0Eq, hB0Nm⟩; have hB0NmEq := v3n_nmListIff.mp hB0Nm
        have hNNmEq : nNm = lkStrName2 "List" "nil" := by
          rcases hNciE with ⟨_, _, _, _, _, hnm⟩; exact hnm
        have hNilOk : LkCtorIsCanonListNil ⟨⟨nNm, nLps, nTy⟩, nInd, nCidx, nNp, nNf, nIu⟩ :=
          ⟨hNiu, hNcidx0, hNnp1, hNnf0, hNNmEq, nu, n0, bi0, hNlpsEq,
            by rw [hNtyEq, hD0Eq, hB0Eq, hB0NmEq]; rfl⟩
        exact v3nListCps_cons_core hRo hM hCons (fun hr => (hReqNil hr).2) hFind
          fun r hr hConsOk hReq1 => hQ r hr (fun hr1 => ⟨⟨_, hNciE, hNilOk⟩, hConsOk hr1⟩) hReq1
      · rw [ite_eq_right hNnf]
        exact hZ fun hr => hNnf ((v3_nEq1 hRo hNnfR).mpr (hReqN hr).2.2.2.1)
    · rw [ite_eq_right hNnp]
      exact hZ fun hr => hNnp ((v3_nEq3 hRo hNnpR).mpr (hReqN hr).2.2.1)
  · rw [ite_eq_right hNcidx]
    exact hZ fun hr => hNcidx ((v3_nEq1 hRo hNcidxR).mpr (hReqN hr).2.1)
private theorem v3nListCps_ind_core {SFind : Spec [i64, i64, i64] [i64]} {Req : Prop}
    {rt pool envRaw listP : BitVec 64} {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData}
    {listNm : LkName} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hNm : LiveNameIn st.1 listP listNm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hReqList : Req → LkEnvHasCanonList st.1 d listNm)
    (hFind : ∀ nmPtr nmV K, LiveNameIn st.1 nmPtr nmV →
      (∀ ci, ((ci = 0#64 ∧ (Req → ∀ ciV, ¬ LkEnvHasEntry st.1 d nmV ciV)) ∨
        ∃ ciV, LiveCInfoIn st.1 ci ciV ∧ LkEnvHasEntry st.1 d nmV ciV ∧
          (Req → ∀ ciV', LkEnvHasEntry st.1 d nmV ciV' → ciV' = ciV)) → K ci m) →
      v3cFind SFind pool envRaw nmPtr K m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → LkEnvHasCanonList st.1 d listNm) → (Req → r = 1#32) → Q (r, ()) m) :
    v3nListCpsInd SFind lkIsScalarSpec lkObjTagSpec lkCtorGetSpec lkCtorGetU8Spec
      lkScNameIsStr1SoundSpec lkScNameIsStr2SoundSpec lkScExprIsBvarSoundSpec
      lkV3nIsTypeParamSpec lkV3nIsC1BvarSpec pool envRaw listP Q m := by
  obtain ⟨mO, Robj, hRo, hM⟩ := v3_env_ro_objs hm
  have hZ : ¬ Req → Q (0#32, ()) m := fun hnr =>
    hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun hr => absurd hr hnr)
  unfold v3nListCpsInd
  refine hFind listP listNm _ hNm fun ci hci => ?_
  rcases hci with ⟨rfl, hNone⟩ | ⟨ciV, hCiL, hCiE, hUniq⟩
  · dsimp only [v3cTag, v3cPtr]; rw [ite_eq_left rfl]
    exact hZ fun hr => by obtain ⟨⟨iv, hiE, _⟩, _, _⟩ := hReqList hr; exact hNone hr _ hiE
  have hEqIv : ∀ hr : Req, ∃ iv, ciV = .inductInfo iv ∧ LkInductIsCanonList iv := fun hr => by
    obtain ⟨⟨iv, hiE, hiC⟩, _, _⟩ := hReqList hr; exact ⟨iv, (hUniq hr _ hiE).symm, hiC⟩
  rcases v3_ciNe5 hCiL with ⟨tag, ivp, hCci, hCiC⟩
  refine v3_cPtr_ctor hCci (ro_ctor_tag hRo hCci hM ?_); dsimp only
  rcases hCiC with ⟨hne5, hNotI⟩ |
    ⟨rfl, ⟨⟨cNm, cLps, cTy⟩, iNp, iNi, iAll, iCtors, iNn,
      iIr, iIu, iImp, iIk, iHp, iHe, iHle, iIrefl⟩,
     rfl, _, cvp, npp, nip, allp, csp, nnp, hCiv, hCvR, hNpR, hNiR, hAllR, hCsR, hNnR⟩
  · rw [ite_eq_right hne5]
    exact hZ fun hr => by obtain ⟨iv, heq, _⟩ := hEqIv hr; exact hNotI iv heq
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCci hM (v3_cPtr_ctor hCiv ?_)
  have hReqI : Req → LkInductIsCanonList
      ⟨⟨cNm, cLps, cTy⟩, iNp, iNi, iAll, iCtors, iNn,
        iIr, iIu, iImp, iIk, iHp, iHe, iHle, iIrefl⟩ :=
    fun hr => by obtain ⟨iv, heq, hiC⟩ := hEqIv hr; injection heq with h'; subst h'; exact hiC
  refine v3_u8Ind hRo rfl rfl hCiv hM
    (fun hiu => by
      dsimp only; rw [ite_eq_right (by decide)]
      exact hZ fun hr => by have h := (hReqI hr).1; simp [hiu] at h)
    fun hIiu => ?_
  dsimp only; rw [ite_eq_left rfl]; refine ro_ctor_get1 hRo hCiv hM ?_; dsimp only
  by_cases hNp : npp = 3#64
  · rw [ite_eq_left hNp]; have hNp1 := (v3_nEq3 hRo hNpR).mp hNp
    refine ro_ctor_get2 hRo hCiv hM ?_; dsimp only
    by_cases hNi : nip = 1#64
    · rw [ite_eq_left hNi]; have hNi0 := (v3_nEq1 hRo hNiR).mp hNi
      refine v3_ro_g5 hRo hCiv hM ?_; dsimp only
      by_cases hNn : nnp = 1#64
      · rw [ite_eq_left hNn]; have hNn0 := (v3_nEq1 hRo hNnR).mp hNn
        refine v3_ro_g3 hRo hCiv hM ?_
        refine v3_cList1_names hRo hAllR hM
          (fun hne => hZ fun hr => hne (lkStrName1 "List") (hReqI hr).2.2.2.2.1)
          fun a0 a0p hAllEq hA0R => ?_
        refine v3_eS1 hRo hA0R hM
          (fun hne => hZ fun hr => by
            have ha := (hReqI hr).2.2.2.2.1; rw [hAllEq] at ha; injection ha with ha0; subst ha0
            exact hne (v3n_nmListIff.mpr rfl))
          fun hA0Ok => ?_
        have hA0Eq := v3n_nmListIff.mp hA0Ok
        refine v3_ro_g4 hRo hCiv hM ?_
        cases iCtors with
        | nil =>
          rw [hCsR]; dsimp only [v3cPtr, lkIsScalarSpec]
          have h1 : isTaggedScalar 1#64 = true := by decide
          simp only [h1, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide,
            show (1#32 : BitVec 32) ≠ 0#32 by decide]
          exact hZ fun hr => by have hc := (hReqI hr).2.2.2.2.2.1; cases hc
        | cons c0 csRest =>
          rcases hCsR with ⟨c0p, cs1p, hCcs, hC0R, hCs1R⟩
          refine v3_cPtr_ctor hCcs (ro_ctor_get0 hRo hCcs hM (ro_ctor_get1 hRo hCcs hM ?_))
          refine v3_cList1_names hRo hCs1R hM
            (fun hne => hZ fun hr => by
              have hc := (hReqI hr).2.2.2.2.2.1; injection hc with _ hr1
              exact hne (lkStrName2 "List" "cons") hr1)
            fun c1 c1p hCs1Eq hC1R => ?_
          refine v3_eS2 hRo hC0R hM
            (fun hne => hZ fun hr => by
              have hc := (hReqI hr).2.2.2.2.2.1; injection hc with hc0 _; subst hc0
              exact hne (v3n_nmListNilIff.mpr rfl))
            fun hC0Ok => ?_
          have hC0Eq := v3n_nmListNilIff.mp hC0Ok
          refine v3_eS2 hRo hC1R hM
            (fun hne => hZ fun hr => by
              have hc := (hReqI hr).2.2.2.2.2.1; rw [hCs1Eq] at hc
              injection hc with _ hr1; injection hr1 with hc1; subst hc1
              exact hne (v3n_nmListConsIff.mpr rfl))
            fun hC1Ok => ?_
          have hC1Eq := v3n_nmListConsIff.mp hC1Ok
          refine ro_ctor_get0 hRo hCiv hM ?_
          rcases hCvR with ⟨_, lpsp, typ, hCcv, _, hLpsR, hTyR⟩
          refine v3_cPtr_ctor hCcv (ro_ctor_get1 hRo hCcv hM ?_)
          refine v3_cList1_names hRo hLpsR hM
            (fun hne => hZ fun hr => by
              obtain ⟨u, _, _, hlps, _⟩ := (hReqI hr).2.2.2.2.2.2; exact hne u hlps)
            fun u up hLpsEq hUR => ?_
          refine ro_ctor_get2 hRo hCcv hM ?_
          refine v3_cTag_forallE hRo hTyR hM
            (fun hne => hZ fun hr => by
              obtain ⟨_, n0, bi0, _, hty⟩ := (hReqI hr).2.2.2.2.2.2; exact hne n0 _ _ bi0 hty)
            fun n0 d0 b0 bi0 _ d0p b0p hTyEq hCty hD0R hB0R => ?_
          refine ro_ctor_get1 hRo hCty hM ?_
          refine v3_eTp hRo hD0R hUR hM
            (fun hne => hZ fun hr => by
              obtain ⟨u', _, _, hlps, hty⟩ := (hReqI hr).2.2.2.2.2.2
              rw [hLpsEq] at hlps; injection hlps with hu; subst hu
              rw [hTyEq] at hty; injection hty with _ hd _ _; exact hne hd)
            fun hD0Eq => ?_
          refine ro_ctor_get2 hRo hCty hM ?_
          refine v3_eTp hRo hB0R hUR hM
            (fun hne => hZ fun hr => by
              obtain ⟨u', _, _, hlps, hty⟩ := (hReqI hr).2.2.2.2.2.2
              rw [hLpsEq] at hlps; injection hlps with hu; subst hu
              rw [hTyEq] at hty; injection hty with _ _ hb _; exact hne hb)
            fun hB0Eq => ?_
          have hIndOk : LkInductIsCanonList
              ⟨⟨cNm, cLps, cTy⟩, iNp, iNi, iAll, c0 :: csRest, iNn,
               iIr, iIu, iImp, iIk, iHp, iHe, iHle, iIrefl⟩ :=
            ⟨hIiu, hNp1, hNi0, hNn0, by rw [hAllEq, hA0Eq],
              by rw [hCs1Eq, hC0Eq, hC1Eq], u, n0, bi0, hLpsEq,
              by rw [hTyEq, hD0Eq, hB0Eq]⟩
          exact v3nListCps_nil_core hRo hM (hC0Eq ▸ hC0R) (hC1Eq ▸ hC1R)
            (fun hr => ⟨(hReqList hr).2.1, (hReqList hr).2.2⟩) hFind
            fun r hr hCtorsOk hReq1 =>
              hQ r hr (fun hr1 => ⟨⟨_, hCiE, hIndOk⟩, (hCtorsOk hr1).1, (hCtorsOk hr1).2⟩) hReq1
      · rw [ite_eq_right hNn]; exact hZ fun hr => hNn ((v3_nEq1 hRo hNnR).mpr (hReqI hr).2.2.2.1)
    · rw [ite_eq_right hNi]; exact hZ fun hr => hNi ((v3_nEq1 hRo hNiR).mpr (hReqI hr).2.2.1)
  · rw [ite_eq_right hNp]; exact hZ fun hr => hNp ((v3_nEq3 hRo hNpR).mpr (hReqI hr).2.1)
/-- Sound total-safety WP spec for `lk_v3n_env_has_canon_list(pool, env, list_nm)` (`X := False`,
`0` leaks, read-only `m' = m`): returns `0#32` or `1#32`, and `1#32` implies `LkEnvHasCanonList`. -/
@[expose] def lkV3nEnvHasCanonListSoundSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, listNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData) (listNm : LkName)
      (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 listNmPtr listNm ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → LkEnvHasCanonList st.1 d listNm) → Q (r, ()) m
/-- `lkV3nEnvHasCanonListSoundSpec` is monotone in its postcondition and ignores exceptions. -/
theorem lkV3nEnvHasCanonListSoundSpec_mono : V3nSpecMono lkV3nEnvHasCanonListSoundSpec := by
  rintro ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨rt, st, roots, d, nm, R, hE, hN, hm, hQ⟩ hi
  exact ⟨rt, st, roots, d, nm, R, hE, hN, hm, fun r hr hs => hi _ _ (hQ r hr hs)⟩
/-- Exact-iff total-safety WP spec for `lk_v3n_env_has_canon_list(pool, env, list_nm)`: returns
`1#32` iff `LkEnvHasCanonList st.1 d listNm`. -/
@[expose] def lkV3nEnvHasCanonListExactSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, listNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData) (listNm : LkName)
      (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 listNmPtr listNm ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 ↔ LkEnvHasCanonList st.1 d listNm) → Q (r, ()) m
/-- `lkV3nEnvHasCanonListExactSpec` is monotone in its postcondition and ignores exceptions. -/
theorem lkV3nEnvHasCanonListExactSpec_mono : V3nSpecMono lkV3nEnvHasCanonListExactSpec := by
  rintro ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨rt, st, roots, d, nm, R, hE, hN, hm, hQ⟩ hi
  exact ⟨rt, st, roots, d, nm, R, hE, hN, hm, fun r hr hs => hi _ _ (hQ r hr hs)⟩
/-- Sound compiled FrameCalc WP for `lk_v3n_env_has_canon_list` (`XPost := False`, `0` leaks,
read-only `m' = m`): returning `1#32` guarantees canonical `List.{u}` + `List.nil` + `List.cons`. -/
theorem lk_v3n_env_has_canon_list_sound_wp (Γ : Env)
    (hFind : Γ.Has "lk_sc_env_find_local" lkScEnvFindLocalSoundSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hTp : Γ.Has "lk_v3n_is_type_param" lkV3nIsTypeParamSpec)
    (hC1B : Γ.Has "lk_v3n_is_c1_bvar" lkV3nIsC1BvarSpec) :
    ∀ xs m Q X, lkV3nEnvHasCanonListSoundSpec xs m Q X →
      Func.wp Γ lk_v3n_env_has_canon_list.body xs m Q X := by
  rintro ⟨pool, envRaw, listP, ⟨⟩⟩ m Q X ⟨rt, st, roots, d, listNm, R, hEnv, hNm, hm, hQ⟩
  refine v3nListCps_wp Γ lkScEnvFindLocalSoundSpec_mono v3m_sc v3m_tag v3m_get v3m_u8 v3m_s1 v3m_s2
    v3m_bvar lkV3nIsTypeParamSpec_mono lkV3nIsC1BvarSpec_mono
    hFind hSc hTag hGet hU8 hS1 hS2 hBvar hTp hC1B ?_
  refine v3nListCps_ind_core (Req := False) hNm hm (fun h => h.elim) (fun nmP nmV K hN hK =>
    ⟨rt, st, roots, d, nmV, R, hEnv, hN, hm, fun ci hc => by
      rcases hc with rfl | ⟨ciV, hL, hE⟩
      · exact hK 0#64 (Or.inl ⟨rfl, fun h => h.elim⟩)
      · exact hK ci (Or.inr ⟨ciV, hL, hE, fun h => h.elim⟩)⟩)
    fun r hr hs _ => hQ r hr hs
/-- Exact-iff compiled FrameCalc WP for `lk_v3n_env_has_canon_list` (`XPost := False`, `0` leaks,
read-only `m' = m`): returns `1#32` iff `LkEnvHasCanonList st.1 d listNm`. -/
theorem lk_v3n_env_has_canon_list_exact_wp (Γ : Env)
    (hFind : Γ.Has "lk_sc_env_find_local" lkScEnvFindLocalExactSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hTp : Γ.Has "lk_v3n_is_type_param" lkV3nIsTypeParamSpec)
    (hC1B : Γ.Has "lk_v3n_is_c1_bvar" lkV3nIsC1BvarSpec) :
    ∀ xs m Q X, lkV3nEnvHasCanonListExactSpec xs m Q X →
      Func.wp Γ lk_v3n_env_has_canon_list.body xs m Q X := by
  rintro ⟨pool, envRaw, listP, ⟨⟩⟩ m Q X ⟨rt, st, roots, d, listNm, R, hEnv, hNm, hm, hQ⟩
  refine v3nListCps_wp Γ lkScEnvFindLocalExactSpec_mono v3m_sc v3m_tag v3m_get v3m_u8 v3m_s1 v3m_s2
    v3m_bvar lkV3nIsTypeParamSpec_mono lkV3nIsC1BvarSpec_mono
    hFind hSc hTag hGet hU8 hS1 hS2 hBvar hTp hC1B ?_
  refine v3nListCps_ind_core (Req := LkEnvHasCanonList st.1 d listNm) hNm hm id
    (fun nmP nmV K hN hK =>
      ⟨rt, st, roots, d, nmV, R, hEnv, hN, hm, fun ci hc => by
        rcases hc with ⟨rfl, hNone⟩ | ⟨ciV, hL, hE, hU⟩
        · exact hK 0#64 (Or.inl ⟨rfl, fun _ => hNone⟩)
        · exact hK ci (Or.inr ⟨ciV, hL, hE, fun _ => hU⟩)⟩)
    fun r hr h1 h2 => hQ r hr ⟨h1, h2⟩
/-- Anti-spoofing soundness for `lk_v3n_env_has_canon_list`: any environment violating
`LkEnvHasCanonList` (missing/unsafe/wrong-arity/wrong-ctor-type spoofed `List`) is rejected with
exact return value `0#32` (`XPost := False`, `m' = m`). -/
theorem lk_v3n_env_has_canon_list_rejects_spoof (Γ : Env)
    (hFind : Γ.Has "lk_sc_env_find_local" lkScEnvFindLocalSoundSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hTp : Γ.Has "lk_v3n_is_type_param" lkV3nIsTypeParamSpec)
    (hC1B : Γ.Has "lk_v3n_is_c1_bvar" lkV3nIsC1BvarSpec)
    {rt pool envRaw listP : BitVec 64} {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData}
    {listNm : LkName} {R : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv st envRaw d) (hNm : LiveNameIn st.1 listP listNm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hSpoof : ¬ LkEnvHasCanonList st.1 d listNm) :
    Func.wp Γ lk_v3n_env_has_canon_list.body (pool, envRaw, listP, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_v3n_env_has_canon_list_sound_wp Γ hFind hSc hTag hGet hU8 hS1 hS2 hBvar hTp hC1B _ _ _ _
    ⟨rt, st, roots, d, listNm, R, hEnv, hNm, hm, fun r hr h1 => by
      rcases hr with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact absurd (h1 rfl) hSpoof⟩
/-! ## 2. `lk_v3n_env_has_canon_array` (Sound + Exact-Iff + Anti-Spoofing) -/
private def v3nArrCpsMk (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (STp : Spec [i64, i64, i64] [i32]) (SC1B : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (pool envRaw mkNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  v3cFind SFind pool envRaw mkNm (fun mci =>
    v3cTag SSc STag mci 6#32 Q0 (v3cGet SGet mci 0#32 fun mv =>
      v3cPtr SSc mv Q0 (v3cU8Z SU8 mv 40#32 Q0 (v3cGet SGet mv 2#32 fun mcidx =>
        if mcidx = 1#64 then v3cGet SGet mv 3#32 fun mnp =>
          if mnp = 3#64 then v3cGet SGet mv 4#32 fun mnf =>
            if mnf = 3#64 then v3cGet SGet mv 0#32 fun mcv =>
              v3cGet SGet mcv 1#32 fun mlps =>
                v3cList1 SSc SGet mlps Q0 fun mu => v3cGet SGet mcv 2#32 fun mty =>
                  v3cTag SSc STag mty 7#32 Q0 (v3cGet SGet mty 1#32 fun md0 =>
                    v3cNz STp (pool, md0, mu, ()) Q0 (v3cGet SGet mty 2#32 fun b1 =>
                      v3cTag SSc STag b1 7#32 Q0 (v3cGet SGet b1 1#32 fun bd1 =>
                        v3cNz SC1B (pool, bd1, 5#64, 0x000000007473694C#64, mu, 0#64, ()) Q0
                          (v3cGet SGet b1 2#32 fun ret =>
                            v3cCall SC1B
                              (pool, ret, 6#64, 0x0000007961727241#64, mu, 1#64, ()) Q))))
            else Q0
          else Q0
        else Q0)))) m
private def v3nArrCpsInd (SList : Spec [i64, i64, i64] [i32])
    (SFind : Spec [i64, i64, i64] [i64]) (SSc STag : Spec [i64] [i32])
    (SGet : Spec [i64, i32] [i64]) (SU8 : Spec [i64, i32] [i32])
    (SS1 : Spec [i64, i64, i64, i64] [i32]) (SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (STp : Spec [i64, i64, i64] [i32]) (SC1B : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (pool envRaw arrNm listNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  v3cNz SList (pool, envRaw, listNm, ()) Q0
    (v3cFind SFind pool envRaw arrNm (fun ci =>
      v3cTag SSc STag ci 5#32 Q0 (v3cGet SGet ci 0#32 fun iv =>
        v3cPtr SSc iv Q0 (v3cU8Z SU8 iv 49#32 Q0 (v3cGet SGet iv 1#32 fun np =>
          if np = 3#64 then v3cGet SGet iv 2#32 fun ni =>
            if ni = 1#64 then v3cGet SGet iv 5#32 fun nn =>
              if nn = 1#64 then v3cGet SGet iv 3#32 fun all =>
                v3cList1 SSc SGet all Q0 fun a0 =>
                  v3cNz SS1 (a0, 6#64, 0x0000007961727241#64, 0#64, ()) Q0
                    (v3cGet SGet iv 4#32 fun cs =>
                      v3cList1 SSc SGet cs Q0 fun mkNm =>
                        v3cNz SS2
                          (mkNm, 6#64, 0x0000007961727241#64, 0#64, 3#64, 0x6B6D#64, ()) Q0
                          (v3cGet SGet iv 0#32 fun cv =>
                            v3cPtr SSc cv Q0 (v3cGet SGet cv 1#32 fun lps =>
                              v3cList1 SSc SGet lps Q0 fun uNm =>
                                v3cGet SGet cv 2#32 fun ty =>
                                  v3cTag SSc STag ty 7#32 Q0 (v3cGet SGet ty 1#32 fun d0 =>
                                    v3cNz STp (pool, d0, uNm, ()) Q0
                                      (v3cGet SGet ty 2#32 fun b0 =>
                                        v3cNz STp (pool, b0, uNm, ()) Q0
                                          (v3nArrCpsMk SFind SSc STag SGet SU8 STp SC1B
                                            pool envRaw mkNm Q))))))
              else Q0
            else Q0
          else Q0))))) m
private theorem v3nArrCps_wp (Γ : Env)
    {SList : Spec [i64, i64, i64] [i32]} {SFind : Spec [i64, i64, i64] [i64]}
    {SSc STag : Spec [i64] [i32]} {SGet : Spec [i64, i32] [i64]} {SU8 : Spec [i64, i32] [i32]}
    {SS1 : Spec [i64, i64, i64, i64] [i32]} {SS2 : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {STp : Spec [i64, i64, i64] [i32]} {SC1B : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (mList : V3nSpecMono SList) (mFind : V3nSpecMono SFind) (mSc : V3nSpecMono SSc)
    (mTag : V3nSpecMono STag) (mGet : V3nSpecMono SGet) (mU8 : V3nSpecMono SU8)
    (mS1 : V3nSpecMono SS1) (mS2 : V3nSpecMono SS2) (mTp : V3nSpecMono STp)
    (mC1B : V3nSpecMono SC1B)
    (hList : Γ.Has "lk_v3n_env_has_canon_list" SList)
    (hFind : Γ.Has "lk_sc_env_find_local" SFind) (hSc : Γ.Has "lk_is_scalar" SSc)
    (hTag : Γ.Has "lk_obj_tag" STag) (hGet : Γ.Has "lk_ctor_get" SGet)
    (hU8 : Γ.Has "lk_ctor_get_uint8" SU8) (hS1 : Γ.Has "lk_sc_name_is_str1" SS1)
    (hS2 : Γ.Has "lk_sc_name_is_str2" SS2) (hTp : Γ.Has "lk_v3n_is_type_param" STp)
    (hC1B : Γ.Has "lk_v3n_is_c1_bvar" SC1B)
    {pool envRaw arrNm listNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : v3nArrCpsInd SList SFind SSc STag SGet SU8 SS1 SS2 STp SC1B pool envRaw arrNm listNm Q m) :
    Func.wp Γ lk_v3n_env_has_canon_array.body (pool, envRaw, arrNm, listNm, ()) m Q X := by
  dsimp [lk_v3n_env_has_canon_array]; unfold Func.wp lk_v3n_env_has_canon_array_body
  unfold v3nArrCpsInd at h; extract_lets at h
  v3Nz hList mList h
  v3Get hFind mFind ci h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet iv h
  v3Ptr hSc mSc h; v3U8Z hU8 mU8 h; v3Get hGet mGet np h; v3Eq h
  v3Get hGet mGet ni h; v3Eq h; v3Get hGet mGet nn h; v3Eq h
  v3Get hGet mGet all h; v3L1 hSc mSc hGet mGet a0 h; v3Nz hS1 mS1 h
  v3Get hGet mGet cs h; v3L1 hSc mSc hGet mGet mkNm h; v3Nz hS2 mS2 h
  v3Get hGet mGet cv h; v3Ptr hSc mSc h; v3Get hGet mGet lps h
  v3L1 hSc mSc hGet mGet uNm h; v3Get hGet mGet ty h
  v3Tag hSc mSc hTag mTag h; v3Get hGet mGet d0 h; v3Nz hTp mTp h
  v3Get hGet mGet b0 h; v3Nz hTp mTp h
  unfold v3nArrCpsMk at h; extract_lets at h
  v3Get hFind mFind mci h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet mv h
  v3Ptr hSc mSc h; v3U8Z hU8 mU8 h; v3Get hGet mGet mcidx h; v3Eq h
  v3Get hGet mGet mnp h; v3Eq h; v3Get hGet mGet mnf h; v3Eq h
  v3Get hGet mGet mcv h; v3Get hGet mGet mlps h; v3L1 hSc mSc hGet mGet mu h
  v3Get hGet mGet mty h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet md0 h; v3Nz hTp mTp h
  v3Get hGet mGet b1 h; v3Tag hSc mSc hTag mTag h; v3Get hGet mGet bd1 h; v3Nz hC1B mC1B h
  v3Get hGet mGet ret h; c0_hcall hC1B
  exact mC1B _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h
private theorem v3nArrCps_mk_core {SFind : Spec [i64, i64, i64] [i64]} {Req : Prop}
    {pool envRaw mkP : BitVec 64} {st : DecodeSt} {d : LkDecodeEnvData}
    {Robj : Mem 64 → Prop} {mO m : Mem 64} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo st.1 mO) (hM : (Eq mO ⋆ Robj) m)
    (hMk : LiveNameIn st.1 mkP (lkStrName2 "Array" "mk"))
    (hReqMk : Req → ∃ mv, LkEnvHasEntry st.1 d (lkStrName2 "Array" "mk") (.ctorInfo mv) ∧
      LkCtorIsCanonArrayMk mv)
    (hFind : ∀ nmPtr nmV K, LiveNameIn st.1 nmPtr nmV →
      (∀ ci, ((ci = 0#64 ∧ (Req → ∀ ciV, ¬ LkEnvHasEntry st.1 d nmV ciV)) ∨
        ∃ ciV, LiveCInfoIn st.1 ci ciV ∧ LkEnvHasEntry st.1 d nmV ciV ∧
          (Req → ∀ ciV', LkEnvHasEntry st.1 d nmV ciV' → ciV' = ciV)) → K ci m) →
      v3cFind SFind pool envRaw nmPtr K m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ mv, LkEnvHasEntry st.1 d (lkStrName2 "Array" "mk") (.ctorInfo mv) ∧
        LkCtorIsCanonArrayMk mv) →
      (Req → r = 1#32) → Q (r, ()) m) :
    v3nArrCpsMk SFind lkIsScalarSpec lkObjTagSpec lkCtorGetSpec lkCtorGetU8Spec
      lkV3nIsTypeParamSpec lkV3nIsC1BvarSpec pool envRaw mkP Q m := by
  have hZ : ¬ Req → Q (0#32, ()) m := fun hnr =>
    hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun hr => absurd hr hnr)
  unfold v3nArrCpsMk
  refine hFind mkP (lkStrName2 "Array" "mk") _ hMk fun mci hmci => ?_
  rcases hmci with ⟨rfl, hNone⟩ | ⟨mciV, hMciL, hMciE, hUniq⟩
  · dsimp only [v3cTag, v3cPtr]; rw [ite_eq_left rfl]
    exact hZ fun hr => by obtain ⟨mv, hmE, _⟩ := hReqMk hr; exact hNone hr _ hmE
  have hEqMv : ∀ hr : Req, ∃ mv, mciV = .ctorInfo mv ∧ LkCtorIsCanonArrayMk mv := fun hr => by
    obtain ⟨mv, hmE, hmC⟩ := hReqMk hr; exact ⟨mv, (hUniq hr _ hmE).symm, hmC⟩
  rcases v3_ciNe6 hMciL with ⟨mTag, mvp, hCmci, hMciC⟩
  refine v3_cPtr_ctor hCmci (ro_ctor_tag hRo hCmci hM ?_); dsimp only
  rcases hMciC with ⟨hne6, hNotC⟩ | ⟨rfl, ⟨⟨mNm, mLps, mTy⟩, mInd, mCidx, mNp, mNf, mIu⟩, rfl,
    mcvp, mindp, mcidxp, mnpp, mnfp, hCmv, hMcvR, _, hMcidxR, hMnpR, hMnfR⟩
  · rw [ite_eq_right hne6]
    exact hZ fun hr => by obtain ⟨mv, heq, _⟩ := hEqMv hr; exact hNotC mv heq
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCmci hM (v3_cPtr_ctor hCmv ?_)
  have hReqM : Req → LkCtorIsCanonArrayMk ⟨⟨mNm, mLps, mTy⟩, mInd, mCidx, mNp, mNf, mIu⟩ :=
    fun hr => by obtain ⟨mv, heq, hmC⟩ := hEqMv hr; injection heq with h'; subst h'; exact hmC
  refine v3_u8Ctor hRo rfl hCmv hM
    (fun hiu => by
      dsimp only; rw [ite_eq_right (by decide)]
      exact hZ fun hr => by have h := (hReqM hr).1; simp [hiu] at h)
    fun hMiu => ?_
  dsimp only; rw [ite_eq_left rfl]; refine ro_ctor_get2 hRo hCmv hM ?_; dsimp only
  by_cases hMcidx : mcidxp = 1#64
  · rw [ite_eq_left hMcidx]; have hMcidx0 := (v3_nEq1 hRo hMcidxR).mp hMcidx
    refine v3_ro_g3 hRo hCmv hM ?_; dsimp only
    by_cases hMnp : mnpp = 3#64
    · rw [ite_eq_left hMnp]; have hMnp1 := (v3_nEq3 hRo hMnpR).mp hMnp
      refine v3_ro_g4 hRo hCmv hM ?_; dsimp only
      by_cases hMnf : mnfp = 3#64
      · rw [ite_eq_left hMnf]; have hMnf1 := (v3_nEq3 hRo hMnfR).mp hMnf
        refine ro_ctor_get0 hRo hCmv hM ?_
        rcases hMcvR with ⟨_, mlpp, mtyp, hCmcv, _, hMlpsR, hMtyR⟩
        refine ro_ctor_get1 hRo hCmcv hM ?_
        refine v3_cList1_names hRo hMlpsR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u, _, _, _, _, hlps, _⟩ := (hReqM hr).2.2.2.2.2; exact hne u hlps)
          fun mu mup hMlpsEq hMuR => ?_
        refine ro_ctor_get2 hRo hCmcv hM ?_
        refine v3_cTag_forallE hRo hMtyR hM
          (fun hne => hZ fun hr => by
            obtain ⟨_, n0, _, bi0, _, _, hty⟩ := (hReqM hr).2.2.2.2.2; exact hne n0 _ _ bi0 hty)
          fun n0 d0 b1 bi0 _ d0p b1p hMtyEq hCmty hD0R hB1R => ?_
        refine ro_ctor_get1 hRo hCmty hM ?_
        refine v3_eTp hRo hD0R hMuR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u, _, _, _, _, hlps, hty⟩ := (hReqM hr).2.2.2.2.2
            rw [hMlpsEq] at hlps; injection hlps with hu; subst hu
            rw [hMtyEq] at hty; injection hty with _ hd _ _; exact hne hd)
          fun hD0Eq => ?_
        refine ro_ctor_get2 hRo hCmty hM ?_
        refine v3_cTag_forallE hRo hB1R hM
          (fun hne => hZ fun hr => by
            obtain ⟨_, _, n1, _, bi1, _, hty⟩ := (hReqM hr).2.2.2.2.2
            rw [hMtyEq] at hty; injection hty with _ _ hb _; exact hne n1 _ _ bi1 hb)
          fun n1 d1 ret bi1 _ d1p retp hB1Eq hCb1 hD1R hRetR => ?_
        refine ro_ctor_get1 hRo hCb1 hM ?_
        refine v3_eC1BvarNz hRo hD1R hMuR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u, _, _, _, _, hlps, hty⟩ := (hReqM hr).2.2.2.2.2
            rw [hMlpsEq] at hlps; injection hlps with hu; subst hu
            rw [hMtyEq, hB1Eq] at hty; injection hty with _ _ hb _; injection hb with _ hd1 _ _
            exact hne ⟨lkStrName1 "List", hd1, v3n_nmListIff.mpr rfl⟩)
          fun hD1C1 => ?_
        rcases hD1C1 with ⟨d1Nm, hD1Eq, hD1Nm⟩; have hD1NmEq := v3n_nmListIff.mp hD1Nm
        refine ro_ctor_get2 hRo hCb1 hM ?_
        refine ⟨st.1, mO, ret, mu, Robj, hRo, hRetR, hMuR, hM, fun r hr hIff => ?_⟩
        refine hQ r hr (fun hr1 => ?_) (fun hReq => hIff.mpr ?_)
        · rcases hIff.mp hr1 with ⟨rNm, hRetEq, hRNm⟩
          have hRNmEq := v3n_nmArrayIff.mp hRNm
          have hMNmEq : mNm = lkStrName2 "Array" "mk" := by
            rcases hMciE with ⟨_, _, _, _, _, hnm⟩; exact hnm
          exact ⟨_, hMciE, hMiu, hMcidx0, hMnp1, hMnf1, hMNmEq, mu, n0, n1, bi0, bi1,
            hMlpsEq, by rw [hMtyEq, hD0Eq, hB1Eq, hD1Eq, hD1NmEq, hRetEq, hRNmEq]; rfl⟩
        · obtain ⟨u, _, _, _, _, hlps, hty⟩ := (hReqM hReq).2.2.2.2.2
          rw [hMlpsEq] at hlps; injection hlps with hu; subst hu
          rw [hMtyEq, hB1Eq] at hty; injection hty with _ _ hb _; injection hb with _ _ hret _
          exact ⟨lkStrName1 "Array", hret, v3n_nmArrayIff.mpr rfl⟩
      · rw [ite_eq_right hMnf]
        exact hZ fun hr => hMnf ((v3_nEq3 hRo hMnfR).mpr (hReqM hr).2.2.2.1)
    · rw [ite_eq_right hMnp]
      exact hZ fun hr => hMnp ((v3_nEq3 hRo hMnpR).mpr (hReqM hr).2.2.1)
  · rw [ite_eq_right hMcidx]
    exact hZ fun hr => hMcidx ((v3_nEq1 hRo hMcidxR).mpr (hReqM hr).2.1)
private theorem v3nArrCps_ind_core {SList : Spec [i64, i64, i64] [i32]}
    {SFind : Spec [i64, i64, i64] [i64]} {Req : Prop}
    {rt pool envRaw arrP listP : BitVec 64} {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData}
    {arrNm listNm : LkName} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hArrNm : LiveNameIn st.1 arrP arrNm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hReqArr : Req → LkEnvHasCanonArray st.1 d arrNm listNm)
    (hListStep : ∀ Q0 K,
      (¬ Req → Q0 m) → (LkEnvHasCanonList st.1 d listNm → K m) →
      v3cNz SList (pool, envRaw, listP, ()) Q0 K m)
    (hFind : ∀ nmPtr nmV K, LiveNameIn st.1 nmPtr nmV →
      (∀ ci, ((ci = 0#64 ∧ (Req → ∀ ciV, ¬ LkEnvHasEntry st.1 d nmV ciV)) ∨
        ∃ ciV, LiveCInfoIn st.1 ci ciV ∧ LkEnvHasEntry st.1 d nmV ciV ∧
          (Req → ∀ ciV', LkEnvHasEntry st.1 d nmV ciV' → ciV' = ciV)) → K ci m) →
      v3cFind SFind pool envRaw nmPtr K m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → LkEnvHasCanonArray st.1 d arrNm listNm) → (Req → r = 1#32) → Q (r, ()) m) :
    v3nArrCpsInd SList SFind lkIsScalarSpec lkObjTagSpec lkCtorGetSpec lkCtorGetU8Spec
      lkScNameIsStr1SoundSpec lkScNameIsStr2SoundSpec lkV3nIsTypeParamSpec lkV3nIsC1BvarSpec
      pool envRaw arrP listP Q m := by
  obtain ⟨mO, Robj, hRo, hM⟩ := v3_env_ro_objs hm
  have hZ : ¬ Req → Q (0#32, ()) m := fun hnr =>
    hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun hr => absurd hr hnr)
  unfold v3nArrCpsInd
  refine hListStep _ _ hZ fun hHasList => ?_
  refine hFind arrP arrNm _ hArrNm fun ci hci => ?_
  rcases hci with ⟨rfl, hNone⟩ | ⟨ciV, hCiL, hCiE, hUniq⟩
  · dsimp only [v3cTag, v3cPtr]; rw [ite_eq_left rfl]
    exact hZ fun hr => by obtain ⟨_, ⟨iv, hiE, _⟩, _⟩ := hReqArr hr; exact hNone hr _ hiE
  have hEqIv : ∀ hr : Req, ∃ iv, ciV = .inductInfo iv ∧ LkInductIsCanonArray iv := fun hr => by
    obtain ⟨_, ⟨iv, hiE, hiC⟩, _⟩ := hReqArr hr; exact ⟨iv, (hUniq hr _ hiE).symm, hiC⟩
  rcases v3_ciNe5 hCiL with ⟨tag, ivp, hCci, hCiC⟩
  refine v3_cPtr_ctor hCci (ro_ctor_tag hRo hCci hM ?_); dsimp only
  rcases hCiC with ⟨hne5, hNotI⟩ |
    ⟨rfl, ⟨⟨cNm, cLps, cTy⟩, iNp, iNi, iAll, iCtors, iNn,
      iIr, iIu, iImp, iIk, iHp, iHe, iHle, iIrefl⟩,
     rfl, _, cvp, npp, nip, allp, csp, nnp, hCiv, hCvR, hNpR, hNiR, hAllR, hCsR, hNnR⟩
  · rw [ite_eq_right hne5]
    exact hZ fun hr => by obtain ⟨iv, heq, _⟩ := hEqIv hr; exact hNotI iv heq
  rw [ite_eq_left rfl]; refine ro_ctor_get0 hRo hCci hM (v3_cPtr_ctor hCiv ?_)
  have hReqI : Req → LkInductIsCanonArray
      ⟨⟨cNm, cLps, cTy⟩, iNp, iNi, iAll, iCtors, iNn,
        iIr, iIu, iImp, iIk, iHp, iHe, iHle, iIrefl⟩ :=
    fun hr => by obtain ⟨iv, heq, hiC⟩ := hEqIv hr; injection heq with h'; subst h'; exact hiC
  refine v3_u8Ind hRo rfl rfl hCiv hM
    (fun hiu => by
      dsimp only; rw [ite_eq_right (by decide)]
      exact hZ fun hr => by have h := (hReqI hr).1; simp [hiu] at h)
    fun hIiu => ?_
  dsimp only; rw [ite_eq_left rfl]; refine ro_ctor_get1 hRo hCiv hM ?_; dsimp only
  by_cases hNp : npp = 3#64
  · rw [ite_eq_left hNp]; have hNp1 := (v3_nEq3 hRo hNpR).mp hNp
    refine ro_ctor_get2 hRo hCiv hM ?_; dsimp only
    by_cases hNi : nip = 1#64
    · rw [ite_eq_left hNi]; have hNi0 := (v3_nEq1 hRo hNiR).mp hNi
      refine v3_ro_g5 hRo hCiv hM ?_; dsimp only
      by_cases hNn : nnp = 1#64
      · rw [ite_eq_left hNn]; have hNn0 := (v3_nEq1 hRo hNnR).mp hNn
        refine v3_ro_g3 hRo hCiv hM ?_
        refine v3_cList1_names hRo hAllR hM
          (fun hne => hZ fun hr => hne (lkStrName1 "Array") (hReqI hr).2.2.2.2.1)
          fun a0 a0p hAllEq hA0R => ?_
        refine v3_eS1 hRo hA0R hM
          (fun hne => hZ fun hr => by
            have ha := (hReqI hr).2.2.2.2.1; rw [hAllEq] at ha; injection ha with ha0; subst ha0
            exact hne (v3n_nmArrayIff.mpr rfl))
          fun hA0Ok => ?_
        have hA0Eq := v3n_nmArrayIff.mp hA0Ok
        refine v3_ro_g4 hRo hCiv hM ?_
        refine v3_cList1_names hRo hCsR hM
          (fun hne => hZ fun hr => hne (lkStrName2 "Array" "mk") (hReqI hr).2.2.2.2.2.1)
          fun mkNm mkP hCsEq hMkR => ?_
        refine v3_eS2 hRo hMkR hM
          (fun hne => hZ fun hr => by
            have hc := (hReqI hr).2.2.2.2.2.1; rw [hCsEq] at hc; injection hc with hm0; subst hm0
            exact hne (v3n_nmArrayMkIff.mpr rfl))
          fun hMkOk => ?_
        have hMkEq := v3n_nmArrayMkIff.mp hMkOk
        refine ro_ctor_get0 hRo hCiv hM ?_
        rcases hCvR with ⟨_, lpsp, typ, hCcv, _, hLpsR, hTyR⟩
        refine v3_cPtr_ctor hCcv (ro_ctor_get1 hRo hCcv hM ?_)
        refine v3_cList1_names hRo hLpsR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u, _, _, hlps, _⟩ := (hReqI hr).2.2.2.2.2.2; exact hne u hlps)
          fun u up hLpsEq hUR => ?_
        refine ro_ctor_get2 hRo hCcv hM ?_
        refine v3_cTag_forallE hRo hTyR hM
          (fun hne => hZ fun hr => by
            obtain ⟨_, n0, bi0, _, hty⟩ := (hReqI hr).2.2.2.2.2.2; exact hne n0 _ _ bi0 hty)
          fun n0 d0 b0 bi0 _ d0p b0p hTyEq hCty hD0R hB0R => ?_
        refine ro_ctor_get1 hRo hCty hM ?_
        refine v3_eTp hRo hD0R hUR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u', _, _, hlps, hty⟩ := (hReqI hr).2.2.2.2.2.2
            rw [hLpsEq] at hlps; injection hlps with hu; subst hu
            rw [hTyEq] at hty; injection hty with _ hd _ _; exact hne hd)
          fun hD0Eq => ?_
        refine ro_ctor_get2 hRo hCty hM ?_
        refine v3_eTp hRo hB0R hUR hM
          (fun hne => hZ fun hr => by
            obtain ⟨u', _, _, hlps, hty⟩ := (hReqI hr).2.2.2.2.2.2
            rw [hLpsEq] at hlps; injection hlps with hu; subst hu
            rw [hTyEq] at hty; injection hty with _ _ hb _; exact hne hb)
          fun hB0Eq => ?_
        have hIndOk : LkInductIsCanonArray
            ⟨⟨cNm, cLps, cTy⟩, iNp, iNi, iAll, iCtors, iNn,
             iIr, iIu, iImp, iIk, iHp, iHe, iHle, iIrefl⟩ :=
          ⟨hIiu, hNp1, hNi0, hNn0, by rw [hAllEq, hA0Eq], by rw [hCsEq, hMkEq],
            u, n0, bi0, hLpsEq, by rw [hTyEq, hD0Eq, hB0Eq]⟩
        exact v3nArrCps_mk_core hRo hM (hMkEq ▸ hMkR) (fun hr => (hReqArr hr).2.2) hFind
          fun r hr hMkOk' hReq1 =>
            hQ r hr (fun hr1 => ⟨hHasList, ⟨_, hCiE, hIndOk⟩, hMkOk' hr1⟩) hReq1
      · rw [ite_eq_right hNn]; exact hZ fun hr => hNn ((v3_nEq1 hRo hNnR).mpr (hReqI hr).2.2.2.1)
    · rw [ite_eq_right hNi]; exact hZ fun hr => hNi ((v3_nEq1 hRo hNiR).mpr (hReqI hr).2.2.1)
  · rw [ite_eq_right hNp]; exact hZ fun hr => hNp ((v3_nEq3 hRo hNpR).mpr (hReqI hr).2.1)
/-- Sound total-safety WP spec for `lk_v3n_env_has_canon_array(pool, env, array_nm, list_nm)`
(`XPost := False`, `0` leaks, read-only `m' = m`): `1#32` implies `LkEnvHasCanonArray`. -/
@[expose] def lkV3nEnvHasCanonArraySoundSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, arrNmPtr, listNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData)
      (arrNm listNm : LkName) (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 arrNmPtr arrNm ∧
      LiveNameIn st.1 listNmPtr listNm ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → LkEnvHasCanonArray st.1 d arrNm listNm) → Q (r, ()) m
/-- `lkV3nEnvHasCanonArraySoundSpec` is monotone in its postcondition and ignores exceptions. -/
theorem lkV3nEnvHasCanonArraySoundSpec_mono : V3nSpecMono lkV3nEnvHasCanonArraySoundSpec := by
  rintro ⟨_, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨rt, st, roots, d, aNm, lNm, R, hE, hA, hL, hm, hQ⟩ hi
  exact ⟨rt, st, roots, d, aNm, lNm, R, hE, hA, hL, hm, fun r hr hs => hi _ _ (hQ r hr hs)⟩
/-- Exact-iff total-safety WP spec for `lk_v3n_env_has_canon_array(pool, env, array_nm, list_nm)`:
returns `1#32` iff `LkEnvHasCanonArray st.1 d arrNm listNm`. -/
@[expose] def lkV3nEnvHasCanonArrayExactSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, arrNmPtr, listNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData)
      (arrNm listNm : LkName) (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 arrNmPtr arrNm ∧
      LiveNameIn st.1 listNmPtr listNm ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 ↔ LkEnvHasCanonArray st.1 d arrNm listNm) → Q (r, ()) m
/-- `lkV3nEnvHasCanonArrayExactSpec` is monotone in its postcondition and ignores exceptions. -/
theorem lkV3nEnvHasCanonArrayExactSpec_mono : V3nSpecMono lkV3nEnvHasCanonArrayExactSpec := by
  rintro ⟨_, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨rt, st, roots, d, aNm, lNm, R, hE, hA, hL, hm, hQ⟩ hi
  exact ⟨rt, st, roots, d, aNm, lNm, R, hE, hA, hL, hm, fun r hr hs => hi _ _ (hQ r hr hs)⟩
/-- Sound compiled FrameCalc WP for `lk_v3n_env_has_canon_array` (`XPost := False`, `0` leaks,
read-only `m' = m`): returning `1#32` guarantees canonical `List.{u}` AND canonical `Array.{u}` +
`Array.mk`. -/
theorem lk_v3n_env_has_canon_array_sound_wp (Γ : Env)
    (hList : Γ.Has "lk_v3n_env_has_canon_list" lkV3nEnvHasCanonListSoundSpec)
    (hFind : Γ.Has "lk_sc_env_find_local" lkScEnvFindLocalSoundSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hTp : Γ.Has "lk_v3n_is_type_param" lkV3nIsTypeParamSpec)
    (hC1B : Γ.Has "lk_v3n_is_c1_bvar" lkV3nIsC1BvarSpec) :
    ∀ xs m Q X, lkV3nEnvHasCanonArraySoundSpec xs m Q X →
      Func.wp Γ lk_v3n_env_has_canon_array.body xs m Q X := by
  rintro ⟨pool, envRaw, arrP, listP, ⟨⟩⟩ m Q X
    ⟨rt, st, roots, d, arrNm, listNm, R, hEnv, hArrNm, hListNm, hm, hQ⟩
  refine v3nArrCps_wp Γ lkV3nEnvHasCanonListSoundSpec_mono lkScEnvFindLocalSoundSpec_mono
    v3m_sc v3m_tag v3m_get v3m_u8 v3m_s1 v3m_s2 lkV3nIsTypeParamSpec_mono lkV3nIsC1BvarSpec_mono
    hList hFind hSc hTag hGet hU8 hS1 hS2 hTp hC1B ?_
  refine v3nArrCps_ind_core (Req := False) hArrNm hm (fun h => h.elim)
    (fun Q0 K hQ0 hK => ⟨rt, st, roots, d, listNm, R, hEnv, hListNm, hm, fun r hr h1 => by
      rcases hr with rfl | rfl
      · dsimp only; rw [ite_eq_left rfl]; exact hQ0 (fun h => h.elim)
      · dsimp only; rw [ite_eq_right (by decide)]; exact hK (h1 rfl)⟩)
    (fun nmP nmV K hN hK => ⟨rt, st, roots, d, nmV, R, hEnv, hN, hm, fun ci hc => by
      rcases hc with rfl | ⟨ciV, hL, hE⟩
      · exact hK 0#64 (Or.inl ⟨rfl, fun h => h.elim⟩)
      · exact hK ci (Or.inr ⟨ciV, hL, hE, fun h => h.elim⟩)⟩)
    fun r hr hs _ => hQ r hr hs
/-- Exact-iff compiled FrameCalc WP for `lk_v3n_env_has_canon_array` (`XPost := False`, `0` leaks,
read-only `m' = m`): returns `1#32` iff `LkEnvHasCanonArray st.1 d arrNm listNm`. -/
theorem lk_v3n_env_has_canon_array_exact_wp (Γ : Env)
    (hList : Γ.Has "lk_v3n_env_has_canon_list" lkV3nEnvHasCanonListExactSpec)
    (hFind : Γ.Has "lk_sc_env_find_local" lkScEnvFindLocalExactSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hTp : Γ.Has "lk_v3n_is_type_param" lkV3nIsTypeParamSpec)
    (hC1B : Γ.Has "lk_v3n_is_c1_bvar" lkV3nIsC1BvarSpec) :
    ∀ xs m Q X, lkV3nEnvHasCanonArrayExactSpec xs m Q X →
      Func.wp Γ lk_v3n_env_has_canon_array.body xs m Q X := by
  rintro ⟨pool, envRaw, arrP, listP, ⟨⟩⟩ m Q X
    ⟨rt, st, roots, d, arrNm, listNm, R, hEnv, hArrNm, hListNm, hm, hQ⟩
  refine v3nArrCps_wp Γ lkV3nEnvHasCanonListExactSpec_mono lkScEnvFindLocalExactSpec_mono
    v3m_sc v3m_tag v3m_get v3m_u8 v3m_s1 v3m_s2 lkV3nIsTypeParamSpec_mono lkV3nIsC1BvarSpec_mono
    hList hFind hSc hTag hGet hU8 hS1 hS2 hTp hC1B ?_
  refine v3nArrCps_ind_core (Req := LkEnvHasCanonArray st.1 d arrNm listNm) hArrNm hm id
    (fun Q0 K hQ0 hK => ⟨rt, st, roots, d, listNm, R, hEnv, hListNm, hm, fun r hr hIff => by
      rcases hr with rfl | rfl
      · dsimp only; rw [ite_eq_left rfl]
        exact hQ0 (fun hArr => by have := hIff.mpr hArr.1; cases this)
      · dsimp only; rw [ite_eq_right (by decide)]; exact hK (hIff.mp rfl)⟩)
    (fun nmP nmV K hN hK => ⟨rt, st, roots, d, nmV, R, hEnv, hN, hm, fun ci hc => by
      rcases hc with ⟨rfl, hNone⟩ | ⟨ciV, hL, hE, hU⟩
      · exact hK 0#64 (Or.inl ⟨rfl, fun _ => hNone⟩)
      · exact hK ci (Or.inr ⟨ciV, hL, hE, fun _ => hU⟩)⟩)
    fun r hr h1 h2 => hQ r hr ⟨h1, h2⟩
/-- Anti-spoofing soundness for `lk_v3n_env_has_canon_array`: any environment violating
`LkEnvHasCanonArray` (missing/spoofed `List` OR missing/unsafe/wrong-shape `Array`/`Array.mk`) is
rejected with exact return value `0#32` (`XPost := False`, `m' = m`). -/
theorem lk_v3n_env_has_canon_array_rejects_spoof (Γ : Env)
    (hList : Γ.Has "lk_v3n_env_has_canon_list" lkV3nEnvHasCanonListSoundSpec)
    (hFind : Γ.Has "lk_sc_env_find_local" lkScEnvFindLocalSoundSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hTp : Γ.Has "lk_v3n_is_type_param" lkV3nIsTypeParamSpec)
    (hC1B : Γ.Has "lk_v3n_is_c1_bvar" lkV3nIsC1BvarSpec)
    {rt pool envRaw arrP listP : BitVec 64} {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData}
    {arrNm listNm : LkName} {R : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv st envRaw d) (hArrNm : LiveNameIn st.1 arrP arrNm)
    (hListNm : LiveNameIn st.1 listP listNm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hSpoof : ¬ LkEnvHasCanonArray st.1 d arrNm listNm) :
    Func.wp Γ lk_v3n_env_has_canon_array.body (pool, envRaw, arrP, listP, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_v3n_env_has_canon_array_sound_wp Γ hList hFind hSc hTag hGet hU8 hS1 hS2 hTp hC1B _ _ _ _
    ⟨rt, st, roots, d, arrNm, listNm, R, hEnv, hArrNm, hListNm, hm, fun r hr h1 => by
      rcases hr with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact absurd (h1 rfl) hSpoof⟩
end
#assert_std3 lkV3nEnvHasCanonListSoundSpec
#assert_std3 lkV3nEnvHasCanonListSoundSpec_mono
#assert_std3 lkV3nEnvHasCanonListExactSpec
#assert_std3 lkV3nEnvHasCanonListExactSpec_mono
#assert_std3 lk_v3n_env_has_canon_list_sound_wp
#assert_std3 lk_v3n_env_has_canon_list_exact_wp
#assert_std3 lk_v3n_env_has_canon_list_rejects_spoof
#assert_std3 lkV3nEnvHasCanonArraySoundSpec
#assert_std3 lkV3nEnvHasCanonArraySoundSpec_mono
#assert_std3 lkV3nEnvHasCanonArrayExactSpec
#assert_std3 lkV3nEnvHasCanonArrayExactSpec_mono
#assert_std3 lk_v3n_env_has_canon_array_sound_wp
#assert_std3 lk_v3n_env_has_canon_array_exact_wp
#assert_std3 lk_v3n_env_has_canon_array_rejects_spoof
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpCanon
