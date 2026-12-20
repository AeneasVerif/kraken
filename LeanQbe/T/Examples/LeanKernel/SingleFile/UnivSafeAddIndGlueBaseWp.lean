/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled WPs for Reachability-Preserving Builders & Fast-Path Proof Gate
(`SingleFile/UnivSafeAddIndGlueBaseWp`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 compiled
WP module backing `SingleFile/UnivSafeAddIndGlueBase`:

1. **Compiled Reachability-Preserving Expression Builders (`LkDecodePreservesReach`):**
   - `lk_lit_mk_nat_reach_wp`, `lk_expr_mk_lit_reach_wp`, `lk_expr_mk_app_reach_wp`,
     `lk_cpp0_mk_nat_lit_expr_reach_wp`.
2. **Compiled Zero-Alloc Fast-Path Structural Equality (`lk_sc_fast_app_lit_eq_wp`):**
   - Bounded 16-iteration read-only WP directly on compiled `lk_sc_fast_app_lit_eq.body` over
     arbitrary live `LiveExprIn st.1 a ea` and `LiveExprIn st.1 b eb` under `lkDecodeModel.inv`.
3. **Compiled `lk_env_const_proof_fastpath_compiled_total_safe`:**
   - Direct compiled `Func.wp` theorem for `lk_env_const_proof_fastpath.body` over
     `lkDecodeModel.inv` + `sfSafeEnvInv`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBaseWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone Core.ProofsData Core.ProofsExpr
open Core.ProofsReplaceUpdaters
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsDecl Env.ProofsUpstreamBase
open Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.AccelHook TypeChecker.Spec TypeChecker.Proofs
open Kernel Wp Wp2 FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL1Clean FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeBridgeWpCore
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivSafeAddIndGlueBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeAddIndGlueBaseWp leaked arch imports: {arch.toList}"

private theorem add_off0_wp (p : BitVec 64) :
    p + 8#64 + (BitVec.setWidth 64 (0 : BitVec 32) <<< 3) = p + 8#64 := by
  rw [show (BitVec.setWidth 64 (0 : BitVec 32) <<< 3) = 0#64 by decide, BitVec.add_zero]

private theorem add_off1_wp (p : BitVec 64) :
    p + 8#64 + (BitVec.setWidth 64 (1 : BitVec 32) <<< 3) = p + 16#64 := by
  rw [show (BitVec.setWidth 64 (1 : BitVec 32) <<< 3) = 8#64 by decide, BitVec.add_assoc]; rfl

private theorem add_sc_wp (p : BitVec 64) (off : BitVec 32) :
    p + 8#64 + BitVec.setWidth 64 off = p + (8#64 + BitVec.setWidth 64 off) :=
  BitVec.add_assoc p 8#64 _

private theorem bytes_scalarToBytes_i64_wp (p v : BitVec 64) :
    bytes p (scalarToBytes i64 v) = cell64 p v := by
  unfold bytes cell64 scalarToBytes toBits; rfl

private theorem ctor_region_split8_wp {p : BitVec 64} {off cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hoff : off + 8 ≤ cap) (hcap : cap ≤ 2 ^ 64)
    (hm : (region (p + BitVec.ofNat 64 off) (cap - off) ⋆ R) m) :
    ∃ w : BitVec 64,
      (cell64 (p + BitVec.ofNat 64 off) w ⋆
       region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) ⋆ R) m := by
  have h1 : (region (p + BitVec.ofNat 64 off) (8 + (cap - (off + 8))) ⋆ R) m := by
    rwa [show 8 + (cap - (off + 8)) = cap - off by omega]
  rw [region_split (a := p + BitVec.ofNat 64 off) (n1 := 8) (n2 := cap - (off + 8))
    (by omega)] at h1
  have ha : p + BitVec.ofNat 64 off + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 (off + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [ha] at h1
  obtain ⟨m8, mR, hu, hd, h8, hR'⟩ := sep_iff.mp (by fperm h1 :
    (region (p + BitVec.ofNat 64 off) 8 ⋆
      (region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) ⋆ R)) m)
  obtain ⟨w, hw⟩ := region_to_cell_bits (b := 8) (a := p + BitVec.ofNat 64 off) h8
  have hw64 : cell64 (p + BitVec.ofNat 64 off) w m8 := hw
  exact ⟨w, by have t := sep_iff.mpr ⟨m8, mR, hu, hd, hw64, hR'⟩; fperm t⟩

private theorem dec_reach_1_wp {Γ : Env} (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    {rt a : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagSingle a) rest) ⋆ R) m)
    (hoom : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' rest →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var a, ())
      fun _ => .ret (Arg.imm 0#64, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
  exact ⟨st, rest, R, hm, fun _ st' ex' m' hp hle hm' => by
    have hq := hoom st' ex' m' hp hle hm'; clear hoom; sym => fsteps⟩

private theorem dec_reach_2_wp {Γ : Env} (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    {rt a b : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b) rest)) ⋆ R) m)
    (hoom : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' rest →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var a, ())
      fun _ => .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var b, ())
      fun _ => .ret (Arg.imm 0#64, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
  refine ⟨st, bagAdd (bagSingle b) rest, R, hm, fun _ st1 ex1 m1 hp1 hle1 hm1 => ?_⟩
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
  have hb1 : bagAdd ex1 (bagAdd (bagSingle b) rest) = bagAdd (bagSingle b) (bagAdd ex1 rest) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb1] at hm1
  refine ⟨st1, bagAdd ex1 rest, R, hm1, fun _ st2 ex2 m2 hp2 hle2 hm2 => ?_⟩
  have hb2 : bagAdd ex2 (bagAdd ex1 rest) = bagAdd (bagAdd ex2 ex1) rest := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb2] at hm2
  have hp12 : lkDecodeModel.PreservesRoots st st2 rest :=
    (hp1.mono fun _ hq => bagAdd_pos_right hq).trans
      (hp2.mono fun _ hq => bagAdd_pos_right hq)
  have hle12 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st2.1 :=
    lkHeapLeOn_reach_trans
      (fun p o hp ho => hle1 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      (fun p o hp ho => hle2 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
  have hq := hoom st2 (bagAdd ex2 ex1) m2 hp12 hle12 hm2
  clear hoom; sym => fsteps

private theorem array64_upCell64_wp :
    ∀ (base : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64),
      (array64 base xs ⋆ R) m →
      ∀ (i : Nat) (hi : i < xs.length),
        ∃ Ri, (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ Ri) m
  | _, [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, x :: xs, R, m, hm, 0, _ =>
    ⟨array64 (base + 8#64) xs ⋆ R,
      by simp only [array64] at hm; simpa using (by fperm hm :
        (cell64 base x ⋆ (array64 (base + 8#64) xs ⋆ R)) m)⟩
  | base, x :: xs, R, m, hm, j + 1, hi => by
    simp only [array64] at hm
    obtain ⟨Rj, hRj⟩ := array64_upCell64_wp (base + 8#64) xs (cell64 base x ⋆ R) m
      (by fperm hm) j (by simp at hi; omega)
    have hoff : base + 8#64 + BitVec.ofNat 64 (j * 8) =
        base + BitVec.ofNat 64 ((j + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_comm]
    exact ⟨Rj, by simpa only [hoff, List.getElem_cons_succ] using hRj⟩

private theorem extract_live_nat_up {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {n : Nat}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) (hn : LiveNatIn st.1 p n) :
    UpNatAt m p n := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hF⟩ := sep_iff.mp hm
  have hObjs : (lkHeapObjsMem st.1 w.addrs ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    have h0 : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hF⟩
    dsimp only [LkDecodeZoneData.mem] at h0; fperm h0
  have hExtObj : ∀ {q : BitVec 64} {o : LkHeapObj}, st.1 q = some o →
      ∃ Fobj, (o.atPtr q ⋆ Fobj) m := fun {q o} ho => by
    have go : ∀ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
        q ∈ addrs → (lkHeapObjsMem st.1 addrs ⋆ F0) m → ∃ Fobj, (o.atPtr q ⋆ Fobj) m := by
      intro addrs; induction addrs with
      | nil => intro _ hm0; cases hm0
      | cons a as ih =>
        intro F0 hmA h0; dsimp only [lkHeapObjsMem] at h0
        rcases List.mem_cons.mp hmA with rfl | htl
        · rw [ho] at h0; exact ⟨_, by fperm h0⟩
        · exact ih (F0 := _ ⋆ F0) htl (by fperm h0)
    exact go w.addrs _ ((w.domH q).mp ⟨o, ho⟩) hObjs
  unfold UpNatAt
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
      hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rw [ite_eq_left hle]
  · rw [ite_eq_right (by omega)]
    have hwf := (lkDecodeInv_to_twoZoneExt_rc hm).2.2.1 p eo ho
    have hmpz := (lkDecodeInv_to_twoZoneExt_rc hm).2.2.2.2.2.1 p eo mpA mpS mpD limbs lcap ho hpay
    obtain ⟨Fobj, hFobj⟩ := hExtObj ho
    dsimp only [LkHeapObj.atPtr] at hFobj; rw [hpay] at hFobj
    dsimp only [LkObjPayload.atPtr] at hFobj; rw [ite_eq_right hdNe] at hFobj
    have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmpSEq] at hFobj
    exact ⟨hwf.1, hwf.2, limbs, mpD, hpos, hmpz.1, htop, hval,
      ⟨_, by fperm hFobj⟩, ⟨_, by fperm hFobj⟩,
      array64_upCell64_wp mpD limbs _ m (by fperm hFobj)⟩
  · cases hp

public section

/-! ## 1. Compiled Reachability-Preserving Expression Builder WPs -/

theorem lk_lit_mk_nat_reach_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkLitMkNatReachSpec xs m Q X →
      Func.wp Γ lk_lit_mk_nat.body xs m Q X := by
  dsimp [lk_lit_mk_nat]
  rintro ⟨rt, nP, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, nVal, R, hd1, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_lit_mk_nat_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine dec_reach_1_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64, sep_emp] at hm1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off0_wp]; framecalc using hm1, fun m2' hm2 => ?_⟩
      rw [add_off0_wp] at hm2
      have hbag : bagAdd (bagOfPtrList [nP]) rest = bagAdd (bagSingle nP) rest := by
        funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
      have hres := lkDecodeInv_alloc_ctor (m' := m2') (consumed := [nP]) (objs := [nP]) (sc := [])
        (tag := 0) (cap := cap) w (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc)
        (by decide) (by simp [lkMaxCtorNumObjs]) (by decide) hp_ne hp_ns hp_al hal_le hnone
        (fun _ _ _ => rfl)
        (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
        (by
          simp only [List.length_singleton, List.length_nil, Nat.add_zero, array64, bytes_nil,
            sep_emp]
          rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide, show 8 + 1 * 8 = 16 by decide]
          framecalc using hm2)
      let H' : LkHeapMap :=
        LkHeapMap.insert H p { hdr := lkMkCtorHdr 0 1 0, cap := cap, pay := .ctor [nP] [] }
      have hpr : lkDecodeModel.PreservesRoots (H, raw) (H', raw) rest :=
        ⟨fun _ _ _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
      have hq := hok p (H', raw) m2' hp_ne hpr hres.2.1
        ⟨hp_ne, nP, hres.2.2.1, liveNatIn_mono hres.2.1 hd1.2⟩ hres.2.2.2
      clear hok hoom; sym => fsteps

theorem lk_expr_mk_lit_reach_wp (Γ : Env)
    (hLH : Γ.Has "lk_lit_hash" lkLitHashSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkExprMkLitReachSpec xs m Q X →
      Func.wp Γ lk_expr_mk_lit.body xs m Q X := by
  dsimp [lk_expr_mk_lit]
  rintro ⟨rt, lP, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, lM, R, hd1, hm, hoom, hok⟩
  have hLHAt := lkDecodeInv_litHashAt hm hd1.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_expr_mk_lit_body
  apply wp_call_of_spec; apply hLH; dsimp only [vals, Arg.val, lkLitHashSpec]
  refine ⟨lM.hash, hLHAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
      fun p m1' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        refine dec_reach_1_wp hDec ?_ hoom
        have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
        exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
    · have hcap24 : 24 ≤ cap := hal_le
      obtain ⟨wd, hm2⟩ := ctor_region_split8_wp (p := p) (off := 16) (cap := cap)
        (by omega) (by omega) (by framecalc using hm1 : (region (p + 16#64) (cap - 16) ⋆ _) m1')
      simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64, sep_emp] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off0_wp]; framecalc using hm2, fun m2' hm3 => ?_⟩
        rw [add_off0_wp] at hm3
        apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨wd, _, by rw [add_sc_wp]; change (cell64 (p + 16#64) wd ⋆ _) m2'
                          framecalc using hm3,
          fun m3' hm4 => ?_⟩
        rw [add_sc_wp] at hm4; change (cell64 (p + 16#64) _ ⋆ _) m3' at hm4
        have hbag : bagAdd (bagOfPtrList [lP]) rest = bagAdd (bagSingle lP) rest := by
          funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
        have hscLen : (scalarToBytes i64 (LkExpr.lit lM).data).length = 8 :=
          scalarToBytes_length i64 _
        have hres := lkDecodeInv_alloc_ctor (m' := m3') (consumed := [lP]) (objs := [lP])
          (sc := scalarToBytes i64 (LkExpr.lit lM).data) (tag := 9) (cap := cap) w
          (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
          (by simp [lkMaxCtorNumObjs]) (by rw [hscLen]; decide) hp_ne hp_ns hp_al
          (by rw [List.length_singleton, hscLen]; exact hal_le) hnone (fun _ _ _ => rfl)
          (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
          (by
            simp only [List.length_singleton, hscLen, array64, sep_emp, bytes_scalarToBytes_i64_wp]
            rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
              show BitVec.ofNat 64 (8 + 1 * 8 + 8) = 24#64 by decide,
              show 8 + 1 * 8 + 8 = 24 by decide]
            dsimp only [LkExpr.data, lkExprMkData, lkExprFlagsWord]; framecalc using hm4)
        let H' : LkHeapMap := LkHeapMap.insert H p
          { hdr := lkMkCtorHdr 9 1 8, cap := cap
          , pay := .ctor [lP] (scalarToBytes i64 (LkExpr.lit lM).data) }
        have hpr : lkDecodeModel.PreservesRoots (H, raw) (H', raw) rest :=
          ⟨fun _ _ _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
        have hq := hok p (H', raw) m3' hp_ne hpr hres.2.1
          ⟨hp_ne, lP, hres.2.2.1, liveLitIn_mono hres.2.1 hd1.2⟩ hres.2.2.2
        clear hok hoom; sym => fsteps

theorem lk_expr_mk_app_reach_wp (Γ : Env)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hAppD : Γ.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkExprMkAppReachSpec xs m Q X →
      Func.wp Γ lk_expr_mk_app.body xs m Q X := by
  dsimp [lk_expr_mk_app]
  rintro ⟨rt, fP, aP, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, fM, aM, R, hd1, hd2, hm, hoom, hok⟩
  obtain ⟨fHdr, Ff, hmF⟩ := lkDecodeInv_exprObjDataAt hm hd1.2
  obtain ⟨aHdr, Fa, hmA⟩ := lkDecodeInv_exprObjDataAt hm hd2.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_expr_mk_app_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨fHdr, fM.data, Ff, hmF, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨aHdr, aM.data, Fa, hmA, ?_⟩
  apply wp_call_of_spec; apply hAppD; dsimp only [vals, Arg.val, lkExprMkAppDataSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine dec_reach_2_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hcap32 : 32 ≤ cap := hal_le
    obtain ⟨wd, hm2⟩ := ctor_region_split8_wp (p := p) (off := 24) (cap := cap)
      (by omega) (by omega) (by framecalc using hm1 : (region (p + 24#64) (cap - 24) ⋆ _) m1')
    simp only [show (2 : BitVec 32).toNat = 2 from rfl, List.replicate, array64, sep_emp,
      BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off0_wp]; framecalc using hm2, fun m2' hm3 => ?_⟩
      rw [add_off0_wp] at hm3
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off1_wp]; framecalc using hm3, fun m3' hm4 => ?_⟩
      rw [add_off1_wp] at hm4
      apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
      refine ⟨wd, _, by rw [add_sc_wp]; change (cell64 (p + 24#64) wd ⋆ _) m3'; framecalc using hm4,
        fun m4' hm5 => ?_⟩
      rw [add_sc_wp] at hm5; change (cell64 (p + 24#64) _ ⋆ _) m4' at hm5
      have hbag : bagAdd (bagOfPtrList [fP, aP]) rest =
          bagAdd (bagSingle fP) (bagAdd (bagSingle aP) rest) := by
        funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
      have hscLen : (scalarToBytes i64 (LkExpr.app fM aM).data).length = 8 :=
        scalarToBytes_length i64 _
      have hres := lkDecodeInv_alloc_ctor (m' := m4') (consumed := [fP, aP]) (objs := [fP, aP])
        (sc := scalarToBytes i64 (LkExpr.app fM aM).data) (tag := 5) (cap := cap) w
        (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
        (by simp [lkMaxCtorNumObjs]) (by rw [hscLen]; decide) hp_ne hp_ns hp_al
        (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le) hnone
        (fun _ _ _ => rfl)
        (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact lkDecodeDen_liveAt hd1.2
          · exact lkDecodeDen_liveAt hd2.2)
        (by
          simp only [hscLen, array64, sep_emp, bytes_scalarToBytes_i64_wp, BitVec.add_assoc,
            show [fP, aP].length = 2 from rfl, show (8#64 : BitVec 64) + 8 = 16#64 by decide]
          rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
            show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
            show 8 + 2 * 8 + 8 = 32 by decide]
          dsimp only [LkExpr.data]; framecalc using hm5)
      let H' : LkHeapMap := LkHeapMap.insert H p
        { hdr := lkMkCtorHdr 5 2 8, cap := cap
        , pay := .ctor [fP, aP] (scalarToBytes i64 (LkExpr.app fM aM).data) }
      have hpr : lkDecodeModel.PreservesRoots (H, raw) (H', raw) rest :=
        ⟨fun _ _ _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
      have hq := hok p (H', raw) m4' hp_ne hpr hres.2.1
        ⟨hp_ne, fP, aP, hres.2.2.1, liveExprIn_mono hres.2.1 hd1.2,
          liveExprIn_mono hres.2.1 hd2.2⟩ hres.2.2.2
      clear hok hoom; sym => fsteps

theorem lk_cpp0_mk_nat_lit_expr_reach_wp (Γ : Env)
    (hLit : Γ.Has "lk_lit_mk_nat" lkLitMkNatReachSpec)
    (hExpr : Γ.Has "lk_expr_mk_lit" lkExprMkLitReachSpec) :
    ∀ xs m Q X, lkCpp0MkNatLitExprReachSpec xs m Q X →
      Func.wp Γ lk_cpp0_mk_nat_lit_expr.body xs m Q X := by
  dsimp [lk_cpp0_mk_nat_lit_expr]; rintro ⟨rt, natObj, ⟨⟩⟩ m Q X hs
  unfold Func.wp lk_cpp0_mk_nat_lit_expr_body
  have hspec := lkCpp0MkNatLitExprSpec_of_reach hs
  dsimp only [lkCpp0MkNatLitExprSpec] at hspec
  refine sc_wp_call_m hLit (fun _ _ _ _ _ _ h hi => lkLitMkNatReachSpec_mono _ _ _ _ _ _ h hi)
    hspec fun ⟨lit, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hl0 : lit = 0#64
  · rw [ite_eq_left hl0] at h1; subst hl0; sym => fsteps
  · rw [ite_eq_right hl0] at h1; sym => fsteps; ftactic =>
      exact sc_wp_call_m hExpr (fun _ _ _ _ _ _ h hi => lkExprMkLitReachSpec_mono _ _ _ _ _ _ h hi)
        h1 fun _ _ hq => hq

/-! ## 2. Compiled Zero-Alloc `lk_sc_fast_app_lit_eq_wp` & `lk_env_const_proof_fastpath` -/

/-- Direct compiled `Func.wp` theorem for `lk_sc_fast_app_lit_eq.body` over `lkDecodeModel.inv`:
bounded 16-step read-only loop, zero allocation, exact `m` preserved on every branch! -/
theorem lk_sc_fast_app_lit_eq_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hCget : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hNbeq : Γ.Has "lk_nat_beq" lkNatBeqRoSpec) :
    ∀ xs m Q X, lkScFastAppLitEqRoSpec xs m Q X →
      Func.wp Γ lk_sc_fast_app_lit_eq.body xs m Q X := by
  dsimp [lk_sc_fast_app_lit_eq]
  rintro ⟨pool, a0, b0, ⟨⟩⟩ m Q X ⟨rt, st, roots, ea0, eb0, F, ha0, hb0, hm, hQ⟩
  obtain ⟨m1, m2, hu1, hd1, ⟨w, _, _, _, hwmem⟩, hF1⟩ := sep_iff.mp hm
  have hObjsM : (lkHeapObjsMem st.1 w.addrs ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    have h0 : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu1, hd1, hwmem, hF1⟩
    dsimp only [LkDecodeZoneData.mem] at h0; fperm h0
  have hExtObj : ∀ {p : BitVec 64} {o : LkHeapObj}, st.1 p = some o →
      ∃ Fobj, (o.atPtr p ⋆ Fobj) m := fun {p o} ho => by
    have go : ∀ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
        p ∈ addrs → (lkHeapObjsMem st.1 addrs ⋆ F0) m → ∃ Fobj, (o.atPtr p ⋆ Fobj) m := by
      intro addrs; induction addrs with
      | nil => intro _ hm0; cases hm0
      | cons a as ih =>
        intro F0 hmA h0; dsimp only [lkHeapObjsMem] at h0
        rcases List.mem_cons.mp hmA with rfl | htl
        · rw [ho] at h0; exact ⟨_, by fperm h0⟩
        · exact ih (F0 := _ ⋆ F0) htl (by fperm h0)
    exact go w.addrs _ ((w.domH p).mp ⟨o, ho⟩) hObjsM
  have hCtor : ∀ {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor st.1 LkPersistMap.empty p tag objs sc →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧ hdr.tag.toNat = tag ∧
        (∀ x0 xs, objs = x0 :: xs → ∃ R0, (cell64 (p + 8#64) x0 ⋆ R0) m) ∧
        (∀ x0 x1 xs, objs = x0 :: x1 :: xs → ∃ R1, (cell64 (p + 16#64) x1 ⋆ R1) m) := by
    intro p tag objs sc hc
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨Fobj, hmObj⟩ := hExtObj ho
      dsimp only [LkHeapObj.atPtr] at hmObj; rw [hpay] at hmObj
      dsimp only [LkObjPayload.atPtr] at hmObj
      refine ⟨hpNe, hpNs, o.hdr, _, by fperm hmObj, ht, ?_, ?_⟩
      · intro x0 xs heq; subst heq; simp only [array64] at hmObj; exact ⟨_, by fperm hmObj⟩
      · intro x0 x1 xs heq; subst heq
        simp only [array64, BitVec.add_assoc,
          show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hmObj
        exact ⟨_, by fperm hmObj⟩
    · cases hp
  have hExprInfo : ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn st.1 p e →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
        (hdr.tag.setWidth 32 = 4#32 → ∃ nmP usP nmV,
          (∃ R0, (cell64 (p + 8#64) nmP ⋆ R0) m) ∧ (∃ R1, (cell64 (p + 16#64) usP ⋆ R1) m) ∧
          LiveNameIn st.1 nmP nmV) ∧
        (hdr.tag.setWidth 32 = 5#32 → ∃ fnP argP fnE argE,
          (∃ R0, (cell64 (p + 8#64) fnP ⋆ R0) m) ∧ (∃ R1, (cell64 (p + 16#64) argP ⋆ R1) m) ∧
          LiveExprIn st.1 fnP fnE ∧ LiveExprIn st.1 argP argE) ∧
        (hdr.tag.setWidth 32 = 9#32 → ∃ litP litV,
          (∃ R0, (cell64 (p + 8#64) litP ⋆ R0) m) ∧ LiveLitIn st.1 litP litV) := by
    intro p e he
    have mkOther : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
        t ≠ 4 → t ≠ 5 → t ≠ 9 → LkTwoZoneCtor st.1 LkPersistMap.empty p t objs sc →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧
        ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
          (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
          (hdr.tag.setWidth 32 = 4#32 → ∃ nmP usP nmV,
            (∃ R0, (cell64 (p + 8#64) nmP ⋆ R0) m) ∧ (∃ R1, (cell64 (p + 16#64) usP ⋆ R1) m) ∧
            LiveNameIn st.1 nmP nmV) ∧
          (hdr.tag.setWidth 32 = 5#32 → ∃ fnP argP fnE argE,
            (∃ R0, (cell64 (p + 8#64) fnP ⋆ R0) m) ∧ (∃ R1, (cell64 (p + 16#64) argP ⋆ R1) m) ∧
            LiveExprIn st.1 fnP fnE ∧ LiveExprIn st.1 argP argE) ∧
          (hdr.tag.setWidth 32 = 9#32 → ∃ litP litV,
            (∃ R0, (cell64 (p + 8#64) litP ⋆ R0) m) ∧ LiveLitIn st.1 litP litV) := by
      intro t _ _ h4 h5 h9 hc
      obtain ⟨h1, h2, hdr, Rh, hmH, ht, _, _⟩ := hCtor hc
      refine ⟨h1, h2, hdr, Rh, hmH,
        fun h => False.elim (h4 (by have := congrArg BitVec.toNat h; simp at this; omega)),
        fun h => False.elim (h5 (by have := congrArg BitVec.toNat h; simp at this; omega)),
        fun h => False.elim (h9 (by have := congrArg BitVec.toNat h; simp at this; omega))⟩
    cases e with
    | const nmV usV =>
      rcases he with ⟨nmP, usP, hc, hnm, _, _⟩
      obtain ⟨h1, h2, hdr, Rh, hmH, ht, hg0, hg1⟩ := hCtor hc
      refine ⟨h1, h2, hdr, Rh, hmH,
        fun _ => ⟨nmP, usP, nmV, hg0 _ _ rfl, hg1 _ _ _ rfl, hnm⟩,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega⟩
    | app fnE argE =>
      rcases he with ⟨fnP, argP, hc, hfn, harg⟩
      obtain ⟨h1, h2, hdr, Rh, hmH, ht, hg0, hg1⟩ := hCtor hc
      refine ⟨h1, h2, hdr, Rh, hmH,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
        fun _ => ⟨fnP, argP, fnE, argE, hg0 _ _ rfl, hg1 _ _ _ rfl, hfn, harg⟩,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega⟩
    | lit litV =>
      rcases he with ⟨litP, hc, hlit⟩
      obtain ⟨h1, h2, hdr, Rh, hmH, ht, hg0, _⟩ := hCtor hc
      refine ⟨h1, h2, hdr, Rh, hmH,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
        fun _ => ⟨litP, litV, hg0 _ _ rfl, hlit⟩⟩
    | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | fvar _ => rcases he with ⟨_, hc, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | mvar _ => rcases he with ⟨_, hc, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | sort _ => rcases he with ⟨_, hc, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | lam _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | forallE _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩
      exact mkOther (by decide) (by decide) (by decide) hc
    | mdata _ _ =>
      rcases he with ⟨_, _, hc, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
  have hLitInfo : ∀ {p : BitVec 64} {l : LkLiteral}, LiveLitIn st.1 p l →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
        (hdr.tag.setWidth 32 = 0#32 → ∃ nP nV,
          (∃ R0, (cell64 (p + 8#64) nP ⋆ R0) m) ∧ LiveNatIn st.1 nP nV) := by
    intro p l hl
    cases l with
    | natVal nV =>
      rcases hl with ⟨nP, hc, hnat⟩
      obtain ⟨h1, h2, hdr, Rh, hmH, _, hg0, _⟩ := hCtor hc
      exact ⟨h1, h2, hdr, Rh, hmH, fun _ => ⟨nP, nV, hg0 _ _ rfl, hnat⟩⟩
    | strVal _ =>
      rcases hl with ⟨_, hc, _⟩
      obtain ⟨h1, h2, hdr, Rh, hmH, ht, _, _⟩ := hCtor hc
      exact ⟨h1, h2, hdr, Rh, hmH, fun h0 =>
        absurd (by have := congrArg BitVec.toNat h0; simp at this; omega : 1 = 0) (by decide)⟩
  -- Unfold compiled body and run bounded loop induction on `16 - depth.toNat`
  unfold Func.wp lk_sc_fast_app_lit_eq_body
  rw [wp]; rintro ⟨J, ⟨⟩⟩ ⟨hJ, ⟨⟩⟩
  have hRec : ∀ k (a b : BitVec 64) (depth : BitVec 32),
      depth.toNat ≤ 16 → 16 - depth.toNat = k →
      (∃ ea, LiveExprIn st.1 a ea) → (∃ eb, LiveExprIn st.1 b eb) →
      J (a, b, depth, ()) m := by
    intro k; induction k using Nat.strongRecOn with
    | _ k ih =>
      intro a b depth hle16 hkEq ⟨ea, ha⟩ ⟨eb, hb⟩
      apply hJ
      by_cases hlt : depth.toNat < 16
      · have hult : depth.ult 16#32 = true := by simp [BitVec.ult]; omega
        by_cases hab : a = b
        · subst hab; sym => fsteps; exact Or.inr rfl
        obtain ⟨haNe, haNs, hdrA, RhA, hmHA, hA4, hA5, _⟩ := hExprInfo ha
        obtain ⟨hbNe, hbNs, hdrB, RhB, hmHB, hB4, hB5, _⟩ := hExprInfo hb
        have haAnd : (a &&& 1#64) = 0#64 := by
          unfold isTaggedScalar at haNs; simp at haNs; exact haNs
        have hbAnd : (b &&& 1#64) = 0#64 := by
          unfold isTaggedScalar at hbNs; simp at hbNs; exact hbNs
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [haNs]; decide)]; refine ⟨hdrA, RhA, hmHA, ?_⟩
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [hbNs]; decide)]; refine ⟨hdrB, RhB, hmHB, ?_⟩
          by_cases htEq : hdrA.tag.setWidth 32 ≠ hdrB.tag.setWidth 32
          · sym => fsteps; exact Or.inl rfl
          have htSame : hdrA.tag.setWidth 32 = hdrB.tag.setWidth 32 := Classical.not_not.mp htEq
          by_cases ht4 : hdrA.tag.setWidth 32 = 4#32
          · obtain ⟨na, usa, nva, ⟨Ra0, hmNa⟩, ⟨Ra1, hmUsa⟩, hNaL⟩ := hA4 ht4
            obtain ⟨nb, usb, nvb, ⟨Rb0, hmNb⟩, ⟨Rb1, hmUsb⟩, hNbL⟩ := hB4 (htSame ▸ ht4)
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨usa, Ra1, by rw [add_off1_wp]; exact hmUsa, ?_⟩
              by_cases husa : usa ≠ 1#64
              · sym => fsteps; exact Or.inl rfl
              have husa1 : usa = 1#64 := Classical.not_not.mp husa; subst husa1
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨usb, Rb1, by rw [add_off1_wp]; exact hmUsb, ?_⟩
                by_cases husb : usb ≠ 1#64
                · sym => fsteps; exact Or.inl rfl
                have husb1 : usb = 1#64 := Classical.not_not.mp husb; subst husb1
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨na, Ra0, by rw [add_off0_wp]; exact hmNa, ?_⟩
                  apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨nb, Rb0, by rw [add_off0_wp]; exact hmNb, ?_⟩
                  by_cases hnab : na = nb
                  · subst hnab; sym => fsteps; exact Or.inr rfl
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hNeq
                    dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
                    refine ⟨nva, nvb, lkDecodeInv_liveName_to_upNameAt hm hNaL,
                      lkDecodeInv_liveName_to_upNameAt hm hNbL, ?_⟩
                    by_cases hneq : nva = nvb
                    · rw [ite_eq_left hneq]; sym => fsteps; exact Or.inr rfl
                    · rw [ite_eq_right hneq]; sym => fsteps; exact Or.inl rfl
          by_cases ht5 : hdrA.tag.setWidth 32 ≠ 5#32
          · sym => fsteps; exact Or.inl rfl
          have ht5eq : hdrA.tag.setWidth 32 = 5#32 := Classical.not_not.mp ht5
          obtain ⟨fa, aa, fea, aea, ⟨Rfa, hmFa⟩, ⟨Raa, hmAa⟩, hFaL, hAaL⟩ := hA5 ht5eq
          obtain ⟨fb, ab, feb, aeb, ⟨Rfb, hmFb⟩, ⟨Rab, hmAb⟩, hFbL, hAbL⟩ := hB5 (htSame ▸ ht5eq)
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨aa, Raa, by rw [add_off1_wp]; exact hmAa, ?_⟩
            apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨ab, Rab, by rw [add_off1_wp]; exact hmAb, ?_⟩
            rw [wp]; rintro ⟨Jn, ⟨⟩⟩ ⟨hJn, ⟨⟩⟩
            have hGoNext : Jn () m := by
              apply hJn
              apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨fa, Rfa, by rw [add_off0_wp]; exact hmFa, ?_⟩
              apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨fb, Rfb, by rw [add_off0_wp]; exact hmFb, ?_⟩
              sym => fsteps; tactic =>
                have hd1 : (depth + 1#32).toNat = depth.toNat + 1 := by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                exact ih (16 - (depth + 1#32).toNat) (by omega) fa fb (depth + 1#32)
                  (by omega) rfl ⟨fea, hFaL⟩ ⟨feb, hFbL⟩
            by_cases haab : aa = ab
            · subst haab; sym => fsteps
            obtain ⟨haaNe, haaNs, hdrAa, RhAa, hmHAa, _, _, hAa9⟩ := hExprInfo hAaL
            obtain ⟨habNe, habNs, hdrAb, RhAb, hmHAb, _, _, hAb9⟩ := hExprInfo hAbL
            have haaAnd : (aa &&& 1#64) = 0#64 := by
              unfold isTaggedScalar at haaNs; simp at haaNs; exact haaNs
            have habAnd : (ab &&& 1#64) = 0#64 := by
              unfold isTaggedScalar at habNs; simp at habNs; exact habNs
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
              rw [ite_eq_right (by rw [haaNs]; decide)]; refine ⟨hdrAa, RhAa, hmHAa, ?_⟩
              by_cases haa9 : hdrAa.tag.setWidth 32 ≠ 9#32
              · sym => fsteps; exact Or.inl rfl
              have haa9eq : hdrAa.tag.setWidth 32 = 9#32 := Classical.not_not.mp haa9
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                rw [ite_eq_right (by rw [habNs]; decide)]; refine ⟨hdrAb, RhAb, hmHAb, ?_⟩
                by_cases hab9 : hdrAb.tag.setWidth 32 ≠ 9#32
                · sym => fsteps; exact Or.inl rfl
                have hab9eq : hdrAb.tag.setWidth 32 = 9#32 := Classical.not_not.mp hab9
                obtain ⟨la, lva, ⟨Rla, hmLa⟩, hLaL⟩ := hAa9 haa9eq
                obtain ⟨lb, lvb, ⟨Rlb, hmLb⟩, hLbL⟩ := hAb9 hab9eq
                obtain ⟨hlaNe, hlaNs, hdrLa, RhLa, hmHLa, hLa0⟩ := hLitInfo hLaL
                obtain ⟨hlbNe, hlbNs, hdrLb, RhLb, hmHLb, hLb0⟩ := hLitInfo hLbL
                have hlaAnd : (la &&& 1#64) = 0#64 := by
                  unfold isTaggedScalar at hlaNs; simp at hlaNs; exact hlaNs
                have hlbAnd : (lb &&& 1#64) = 0#64 := by
                  unfold isTaggedScalar at hlbNs; simp at hlbNs; exact hlbNs
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨la, Rla, by rw [add_off0_wp]; exact hmLa, ?_⟩
                  apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨lb, Rlb, by rw [add_off0_wp]; exact hmLb, ?_⟩
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                    rw [ite_eq_right (by rw [hlaNs]; decide)]; refine ⟨hdrLa, RhLa, hmHLa, ?_⟩
                    by_cases hla0 : hdrLa.tag.setWidth 32 ≠ 0#32
                    · sym => fsteps; exact Or.inl rfl
                    have hla0eq : hdrLa.tag.setWidth 32 = 0#32 := Classical.not_not.mp hla0
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                      rw [ite_eq_right (by rw [hlbNs]; decide)]; refine ⟨hdrLb, RhLb, hmHLb, ?_⟩
                      by_cases hlb0 : hdrLb.tag.setWidth 32 ≠ 0#32
                      · sym => fsteps; exact Or.inl rfl
                      have hlb0eq : hdrLb.tag.setWidth 32 = 0#32 := Classical.not_not.mp hlb0
                      obtain ⟨npa, nva, ⟨Rnpa, hmNpa⟩, hNpaL⟩ := hLa0 hla0eq
                      obtain ⟨npb, nvb, ⟨Rnpb, hmNpb⟩, hNpbL⟩ := hLb0 hlb0eq
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hCget
                        dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨npa, Rnpa, by rw [add_off0_wp]; exact hmNpa, ?_⟩
                        apply wp_call_of_spec; apply hCget
                        dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨npb, Rnpb, by rw [add_off0_wp]; exact hmNpb, ?_⟩
                        apply wp_call_of_spec; apply hNbeq
                        dsimp only [vals, Arg.val, lkNatBeqRoSpec]
                        by_cases hnpEq : npa = npb
                        · rw [ite_eq_left hnpEq]; sym => fsteps
                        · rw [ite_eq_right hnpEq]
                          refine ⟨nva, nvb, extract_live_nat_up hm hNpaL,
                            extract_live_nat_up hm hNpbL, ?_⟩
                          by_cases hnv : nva = nvb
                          · rw [ite_eq_left hnv]; sym => fsteps
                          · rw [ite_eq_right hnv]; sym => fsteps; exact Or.inl rfl
      · have hult : depth.ult 16#32 = false := by simp [BitVec.ult]; omega
        sym => fsteps; exact Or.inl rfl
  sym => fsteps; tactic => exact hRec 16 a0 b0 0#32 (by decide) (by decide) ⟨ea0, ha0⟩ ⟨eb0, hb0⟩

/-- **Direct Compiled `Func.wp` Theorem for `lk_env_const_proof_fastpath.body`** over
`lkDecodeModel.inv` + `sfSafeEnvInv`! -/
theorem lk_env_const_proof_fastpath_compiled_total_safe (Γ : Env)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqM : ScSpecMono S_eq)
    (hCv : Γ.Has "lk_env_clean_valid" lkEnvCleanValidSpec)
    (hFind : Γ.Has "lk_env_find_clean_cinfo" lkEnvFindCleanCinfoSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hCget : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hTy : Γ.Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2))
    (hFastEq : Γ.Has "lk_sc_fast_app_lit_eq" lkScFastAppLitEqRoSpec)
    (hEq : Γ.Has "lk_expr_equal" S_eq)
    {rt envRaw proofO expTy : BitVec 64}
    (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {st : DecodeSt} {roots : Bag} {envData : LkDecodeEnvData}
    {proofE expE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hEnv : sfSafeEnvInv st envRaw envData)
    (hPrf : LiveExprIn st.1 proofO proofE) (hExp : LiveExprIn st.1 expTy expE)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag roots) ⋆
           envData.mem st envRaw ⋆ F) m)
    (hQ : ∀ (fp : BitVec 32) (m' : Mem 64),
      (lkDecodeModel.inv rt st (bagAdd envData.bag roots) ⋆
       envData.mem st envRaw ⋆ F) m' → Q (fp, ()) m') :
    Func.wp Γ lk_env_const_proof_fastpath.body (rt, 0#64, envRaw, proofO, expTy, ()) m Q X :=
  lk_env_const_proof_fastpath_wp Γ
    (fun ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi => by
      dsimp only [lkObjTagSpec] at h ⊢
      by_cases hsc : isTaggedScalar p = true
      · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
      · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩)
    (fun ⟨p, idx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
    (fun _ _ _ _ _ _ h hi => by
      rcases h with ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hq⟩
      exact ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩)
    (fun _ _ _ _ _ _ h hi => by
      rcases h with ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hq⟩
      exact ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩)
    lkScFastAppLitEqRoSpec_mono hEqM hCv hFind hTag hCget hLps hTy hFastEq hEq
    (rt, 0#64, envRaw, proofO, expTy, ()) m Q X
    (lkEnvConstProofFastpath_total_safe hEqSafe hrtNe hEnv hPrf hExp hm hQ)

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lk_lit_mk_nat_reach_wp
#assert_std3 lk_expr_mk_lit_reach_wp
#assert_std3 lk_expr_mk_app_reach_wp
#assert_std3 lk_cpp0_mk_nat_lit_expr_reach_wp
#assert_std3 lk_sc_fast_app_lit_eq_wp
#assert_std3 lk_env_const_proof_fastpath_compiled_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBaseWp
