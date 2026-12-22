/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundWitness
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Zero-Hypothesis (`isForall = false`) Accel & Live-Hook TC Witness
(`SingleFile/UnivV2AccelSoundWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` open structures)
compile-time `#eval`-verified `0`-hypothesis (`isForall = false`) witness over real `592`-fn
`lkSfRtLiveMod`, Tarjan-SCC `witBudL2Mod`, `0`-axiom `SfL2BudgetApi` at `M = 0, fl = 128`
(`maxB = 26 * 129 = 3354`), LIVE non-vacuous `sfV2CanonΨ1b` at `ro.codeAddr "lk_sf_v2_accel_cb" =
some 0x80000240#64`, real compiled `lk_sf_v2_is_ba_mk_name`, `lk_sf_v2_accel_cb`,
`lk_sf_v2_tc_err_to_ad_err`, `bvSolveVerifiedBin`, and ALL `4/4` compiled V2 TC adapters
`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}` in `sfV2CanonΓAd` & `sfV2AdCode`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundWitness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec TypeChecker.EngineWpFullRec TypeChecker.EngineWpCore TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
open SingleFile.Kernel SingleFile.KernelV2 SingleFile.Wp SingleFile.NativeBinCb
open SingleFile.NativeBinMulti SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.UnivNativeBinSlabIndepBitblast SingleFile.UnivModeVRootedCbSafeKissat
open SingleFile.FullWpCanon SingleFile.FullWpL2Api SingleFile.UnivArenaDriverWpPlain
open SingleFile.UnivAddDeclIndWp SingleFile.UnivAddIndSnapWpBase SingleFile.UnivTcEnvBridgeBase
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivTcBudgetStepSoundWitness
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5Recog
open SingleFile.UnivV2AccelSoundNb5 SingleFile.UnivV2AccelSoundModeVWp
open SingleFile.UnivV2AccelSoundCb SingleFile.UnivV2AccelSoundL2Lift
open SingleFile.UnivV2AccelSoundTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelSoundWitness leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfV2CanonΓ1bOf sfV2CanonΓ2Of sfV2CanonΓSync sfV2CanonΓAd
  kBudget

public section

/-- Concrete `RoState` binding ALL `4` compiled `lk_sf_v2_ad_*` adapters AND LIVE
`"lk_sf_v2_accel_cb"` (`0x80000240#64`, distinct from V1 `"lk_sf_mode_v_cb"` which is `none`!)
to distinct non-zero code pointers. -/
@[expose] def witV2Ro : RoState :=
  { addr := fun _ => none, mem := ∅, codeAddr := fun
    | "lk_sf_v2_ad_check" => some 0x80000200#64
    | "lk_sf_v2_ad_ensure_sort" => some 0x80000210#64
    | "lk_sf_v2_ad_is_prop" => some 0x80000220#64
    | "lk_sf_v2_ad_is_def_eq" => some 0x80000230#64
    | "lk_sf_v2_accel_cb" => some 0x80000240#64
    | _ => none }

/-- Concrete `0`-axiom Layer-2 semantics at the exact `MR 123` `M = 0, fl = 128` budget ceiling
`26 * 129 = 3354`. -/
@[expose] def witV2SemL2 (Γ₀ : Env) : Env := witBudSemAt Γ₀ (26 * 129)

/-- Concrete Pass-1 V2 indirect execution table (`CoreVm` + `[bvSolveVerifiedBin]`). -/
@[expose] def witV2ExecΨ : CodeSpecEnv :=
  sfV2ExecCodeSpec lkSfRtLiveMod [bvSolveVerifiedBin] sfBotCodeSpec witV2Ro

/-- Concrete LIVE Pass-2 V2 indirect hook table binding `witV2Ro.codeAddr "lk_sf_v2_accel_cb" =
some 0x80000240#64` directly to real compiled `lk_sf_v2_accel_cb` (NON-VACUOUS, NOT `⊥`!). -/
@[expose] def witV2LiveΨ : CodeSpecEnv :=
  sfV2CanonΨ1b lkSfRtLiveMod witBudL2Mod witV2SemL2 witV2ExecΨ witV2Ro

/-- Concrete `66`-byte in-memory `ByteArray.mk` string payload at base `0x60028#64`
(`s1 = 0x60020#64` `"mk\0"` with `sz = 3`, `s0 = 0x60040#64` `"ByteArray\0"` with `sz = 10`). -/
@[expose] def witV2BaMkBytes : List UInt8 :=
  [3, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 0 ++ [109, 107, 0] ++ List.replicate 5 0 ++
  [10, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 0 ++
  [66, 121, 116, 101, 65, 114, 114, 97, 121, 0]

/-- Concrete read-only helper environment modeling `0x60000#64 = Name.str (Name.str .anonymous
"ByteArray") "mk"` (`pre = 0x60010#64`, `s1 = 0x60020#64`, `s0 = 0x60040#64`, scalar `1#64`). -/
@[expose] def witV2BaMkEnv : Env := fun nm as bs xs m Q _ =>
  if h1 : nm = "lk_ro_is_ptr" ∧ as = [i64] ∧ bs = [i32] then
    let p : BitVec 64 := (h1.2.1 ▸ xs).1
    Q (h1.2.2 ▸ (if p = 1#64 then 0#32 else 1#32, ())) m
  else if h2 : nm = "lk_ro_obj_tag" ∧ as = [i64] ∧ bs = [i32] then
    let p : BitVec 64 := (h2.2.1 ▸ xs).1
    Q (h2.2.2 ▸ (if p = 0x60000#64 ∨ p = 0x60010#64 then 1#32 else 249#32, ())) m
  else if h3 : nm = "lk_ro_ctor_get" ∧ as = [i64, i32] ∧ bs = [i64] then
    let (p, idx, ()) := h3.2.1 ▸ xs
    let r : BitVec 64 :=
      if p = 0x60000#64 ∧ idx = 0#32 then 0x60010#64
      else if p = 0x60000#64 ∧ idx = 1#32 then 0x60020#64
      else if p = 0x60010#64 ∧ idx = 0#32 then 1#64
      else 0x60040#64
    Q (h3.2.2 ▸ (r, ())) m
  else False

end

private theorem witV2SemAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witBudSemAt Γ₁ k) (witBudSemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h; rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wp_env_mono ih (f.body Val Cont _) _ hwp⟩

private theorem witV2SemAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witBudSemAt Γ₀ k₁) (witBudSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem witV2SemAt_xMono (Γ₀ : Env) (hx : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witBudSemAt Γ₀ k)
  | 0 => fun _ _ _ _ _ _ _ _ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hx _ _ _ _ _ _ _ _ hE h⟩
  | k + 1 => fun _ _ _ _ _ _ _ _ hE h => by
    rcases h with h1 | ⟨g, hg, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (witV2SemAt_xMono Γ₀ hx k _ _ _ _ _ _ _ _ hE h1)
    · exact Or.inr ⟨g, hg, rfl, rfl, rfl, wp_mono (fun _ _ hq => hq) hE (g.body Val Cont _) _ hwp⟩

private theorem witV2Api :
    SfL2BudgetApi witV2SemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (26 * 129) witBudSemAt where
  hmono := witV2SemAt_mono
  hbmono := witV2SemAt_bmono
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with | zero => exact ⟨hsig, hnin, h⟩ | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ hsc _ _ _ _ _ hwp := by
    cases k with | zero => omega | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, hwp⟩

private theorem witV2_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem witV2BudL2Mod_fns_eq :
    witBudL2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witBudL2Mod]

private theorem witV2_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witBudL2Mod.fns := by
  rw [witV2BudL2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf; obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  have hEq : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup → ∀ {a b}, a ∈ fs → b ∈ fs →
      a.name = b.name → a = b := by
    intro fs hnd; induction fs with | nil => exact fun ha => nomatch ha | cons _ _ ih =>
      rw [List.map_cons, List.nodup_cons] at hnd; intro a b ha hb hnm
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hb')).elim
      · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha')).elim
      · exact ih hnd.2 ha' hb' hnm
  exact hEq (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem witV2Deps :
    Sf5StageCanonDeps lkSfRtLiveMod witBudL2Mod witBudL2Mod witV2SemL2 witV2SemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) witV2BudL2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) witV2BudL2Mod_fns_eq
  hAllNodup := by
    rw [witV2BudL2Mod_fns_eq]
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
    have hNotLive : ∀ {s}, sfLiveTree.mem s = false → s ∉ lkSfRtLiveMod.fns.map Fn.name :=
      fun hf hm => by
        obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
        have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
          (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2); rw [hf] at h1; cases h1
    have hSub2 : ∀ s ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
        s ∈ lkSfTcEngine_fns.map Fn.name := fun _ hs => let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
      hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
    have h3ab := List.nodup_append.mpr
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, witV2_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => witV2_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      witV2_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List String} (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
        {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
      have h1 := List.all_eq_true.mp h a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    have hAll := List.nodup_append.mpr ⟨UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup, h1b23,
      fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at hb; rcases hb with h1b | h2 | h3a | h3b
        · exact hNotLive (hL hD.1.1.1.2 h1b) ha
        · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
        · exact hNotLive (hL hD.1.2 h3a) ha
        · exact hNotLive (by simpa using List.all_eq_true.mp hD.2 a h3b) ha⟩
    simpa only [lkSfRtLiveMod, lkSfIndLayerMod, List.append_assoc] using hAll
  hSemPlainMono _ _ h := witV2SemAt_mono _ _ _ h
  hSemPlainXMono _ h := witV2SemAt_xMono _ h _
  hSemMono _ _ h := witV2SemAt_mono _ _ _ h
  hSemXMono _ h := witV2SemAt_xMono _ h _

private theorem witAt_mid_sep {a : BitVec 64} (pre mid suf : List UInt8)
    (hlen : pre.length + mid.length + suf.length ≤ 2 ^ 64) :
    ∃ R, (Eq (mid.At (a + BitVec.ofNat 64 pre.length)) ⋆ R) ((pre ++ mid ++ suf).At a) := by
  have h1 := (congrFun (Mem.At_append_sep pre (mid ++ suf) a (by simp; omega))
    ((pre ++ (mid ++ suf)).At a)).mp rfl
  have h2 := (congrFun (Mem.At_append_sep mid suf (a + BitVec.ofNat 64 pre.length) (by omega))
    ((mid ++ suf).At (a + BitVec.ofNat 64 pre.length))).mp rfl
  rw [List.append_assoc]
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h1
  obtain ⟨m2a, m2b, hu2, hd2, hm2a, hm2b⟩ := sep_iff.mp h2
  have hsep : (Eq (pre.At a) ⋆ (Eq (mid.At (a + BitVec.ofNat 64 pre.length)) ⋆
      Eq (suf.At (a + BitVec.ofNat 64 pre.length + BitVec.ofNat 64 mid.length))))
      ((pre ++ (mid ++ suf)).At a) :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2 ▸ sep_iff.mpr ⟨m2a, m2b, hu2, hd2, hm2a, hm2b⟩⟩
  exact ⟨Eq (pre.At a) ⋆ Eq (suf.At (a + BitVec.ofNat 64 pre.length +
      BitVec.ofNat 64 mid.length)), by framecalc using hsep⟩

private def witBytesPred (a : BitVec 64) : List UInt8 → Nat → Mem 64 → Prop
  | [], _ => fun _ => True
  | [b], i => cell (t := i8) (a + BitVec.ofNat 64 i) (BitVec.ofNat 8 b.toNat)
  | b :: b2 :: bs, i =>
      cell (t := i8) (a + BitVec.ofNat 64 i) (BitVec.ofNat 8 b.toNat) ⋆
      witBytesPred a (b2 :: bs) (i + 1)

private theorem witAt_bytes_sep {a : BitVec 64} :
    ∀ (bs : List UInt8), bs.length ≤ 2 ^ 64 →
      (∀ b ∈ bs,
        Int.toBytes i8.bytes ((toBits i8 (BitVec.ofNat 8 b.toNat)).setWidth (8 * i8.bytes)).toInt =
        [b]) →
      ∀ (i : Nat), witBytesPred a bs i (bs.At (a + BitVec.ofNat 64 i))
  | [], _, _, _ => trivial
  | [b], _, hbt, i => by
    dsimp only [witBytesPred]
    have hcb := cell_bytes (t := i8) (a + BitVec.ofNat 64 i) (BitVec.ofNat 8 b.toNat)
    rwa [hbt b List.mem_cons_self] at hcb
  | b :: b2 :: bs, hlen, hbt, i => by
    dsimp only [witBytesPred]
    have hlen' : ([b] : List UInt8).length + (b2 :: bs).length ≤ 2 ^ 64 := by
      change 1 + (b2 :: bs).length ≤ 2 ^ 64
      have : (b :: b2 :: bs).length = (b2 :: bs).length + 1 := List.length_cons
      omega
    have h1 := (congrFun (Mem.At_append_sep [b] (b2 :: bs) (a + BitVec.ofNat 64 i) hlen')
      (([b] ++ (b2 :: bs)).At (a + BitVec.ofNat 64 i))).mp rfl
    have htail := witAt_bytes_sep (a := a) (b2 :: bs)
      (by have : (b :: b2 :: bs).length = (b2 :: bs).length + 1 := List.length_cons; omega)
      (fun x hx => hbt x (List.mem_cons_of_mem b hx)) (i + 1)
    have haddr : a + BitVec.ofNat 64 i + BitVec.ofNat 64 1 = a + BitVec.ofNat 64 (i + 1) := by
      bv_omega
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h1
    refine sep_iff.mpr ⟨m1, m2, hu, hd, ?_, ?_⟩
    · rw [← hm1]
      have hcb := cell_bytes (t := i8) (a + BitVec.ofNat 64 i) (BitVec.ofNat 8 b.toNat)
      rwa [hbt b List.mem_cons_self] at hcb
    · rw [← hm2]; simpa only [List.length_singleton, haddr] using htail

private theorem witV2_is_ba_mk_hit :
    Func.wpRoInd witV2Ro witV2BaMkEnv sfBotCodeSpec lk_sf_v2_is_ba_mk_name.body
      (0x60000#64, ()) (witV2BaMkBytes.At 0x60028#64)
      (fun (r, ()) m' => r = 1#32 ∧ m' = witV2BaMkBytes.At 0x60028#64)
      (fun _ _ _ _ => False) := by
  let fIp : BitVec 64 → BitVec 32 := fun p => if p = 1#64 then 0#32 else 1#32
  let fTg : BitVec 64 → BitVec 32 := fun p =>
    if p = 0x60000#64 ∨ p = 0x60010#64 then 1#32 else 249#32
  let fGt : BitVec 64 → BitVec 32 → BitVec 64 := fun p idx =>
    if p = 0x60000#64 ∧ idx = 0#32 then 0x60010#64
    else if p = 0x60000#64 ∧ idx = 1#32 then 0x60020#64
    else if p = 0x60010#64 ∧ idx = 0#32 then 1#64
    else 0x60040#64
  let S_ip : Spec [i64] [i32] := fun (p, ()) m Q _ => Q (fIp p, ()) m
  let S_tg : Spec [i64] [i32] := fun (p, ()) m Q _ => Q (fTg p, ()) m
  let S_gt : Spec [i64, i32] [i64] := fun (p, idx, ()) m Q _ => Q (fGt p idx, ()) m
  have hIp : witV2BaMkEnv.Has "lk_ro_is_ptr" S_ip := by
    rintro ⟨p, ⟨⟩⟩ m Q _ hq; dsimp only [witV2BaMkEnv]
    rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact hq
  have hTg : witV2BaMkEnv.Has "lk_ro_obj_tag" S_tg := by
    rintro ⟨p, ⟨⟩⟩ m Q _ hq; dsimp only [witV2BaMkEnv]
    rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]; exact hq
  have hGt : witV2BaMkEnv.Has "lk_ro_ctor_get" S_gt := by
    rintro ⟨p, idx, ⟨⟩⟩ m Q _ hq; dsimp only [witV2BaMkEnv]
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
    exact hq
  refine lk_sf_v2_is_ba_mk_name_wp witV2Ro witV2BaMkEnv sfBotCodeSpec
    (S_isPtr := S_ip) (S_tag := S_tg) (S_get := S_gt)
    (fun _ _ _ _ _ _ h hi => hi _ _ h) (fun _ _ _ _ _ _ h hi => hi _ _ h)
    (fun _ _ _ _ _ _ h hi => hi _ _ h) hIp hTg hGt _ _ _ _ ?_
  dsimp only [lkSfV2IsBaMkNameSpec, lkSfV2IsBaMkStrsSpec, lkV2CheckPtrTag, lkCps, S_ip, S_tg, S_gt]
  rw [show fIp 0x60000#64 = 1#32 by decide, ite_eq_right (by decide),
    show fTg 0x60000#64 = 1#32 by decide, ite_eq_right (by decide),
    show fGt 0x60000#64 0#32 = 0x60010#64 by decide,
    show fGt 0x60000#64 1#32 = 0x60020#64 by decide,
    show fIp 0x60010#64 = 1#32 by decide, ite_eq_right (by decide),
    show fTg 0x60010#64 = 1#32 by decide, ite_eq_right (by decide),
    show fGt 0x60010#64 0#32 = 1#64 by decide, ite_eq_right (by decide),
    show fGt 0x60010#64 1#32 = 0x60040#64 by decide,
    show fIp 0x60020#64 = 1#32 by decide, ite_eq_right (by decide),
    show fTg 0x60020#64 = 249#32 by decide, ite_eq_right (by decide)]
  -- 1. `s1 + 8` = `0x60028` has `3#64`, `s1 + 32..34` has `"mk\0"`,
  --    `s0 + 8` = `0x60048` has `10#64`, `s0 + 32..41` has `"ByteArray\0"`:
  let pre1 : List UInt8 := [3, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 0
  let pre2 : List UInt8 := pre1 ++ [109, 107, 0] ++ List.replicate 5 0
  let pre3 : List UInt8 := pre2 ++ [10, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 0
  have hB0 : witV2BaMkBytes =
      [] ++ [3, 0, 0, 0, 0, 0, 0, 0] ++
      (List.replicate 16 0 ++ [109, 107, 0] ++ List.replicate 5 0 ++ [10, 0, 0, 0, 0, 0, 0, 0] ++
       List.replicate 16 0 ++ [66, 121, 116, 101, 65, 114, 114, 97, 121, 0]) := rfl
  have hB1 : witV2BaMkBytes =
      pre1 ++ [109, 107, 0] ++
      (List.replicate 5 0 ++ [10, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 0 ++
       [66, 121, 116, 101, 65, 114, 114, 97, 121, 0]) := by decide
  have hB2 : witV2BaMkBytes =
      pre2 ++ [10, 0, 0, 0, 0, 0, 0, 0] ++
      (List.replicate 16 0 ++ [66, 121, 116, 101, 65, 114, 114, 97, 121, 0]) := by decide
  have hB3 : witV2BaMkBytes =
      pre3 ++ [66, 121, 116, 101, 65, 114, 114, 97, 121, 0] ++ [] := by decide
  have hLift : ∀ {P : Mem 64 → Prop} {pre mid suf : List UInt8},
      witV2BaMkBytes = pre ++ mid ++ suf → pre.length + mid.length + suf.length ≤ 2 ^ 64 →
      P (mid.At (0x60028#64 + BitVec.ofNat 64 pre.length)) →
      ∃ R, (P ⋆ R) (witV2BaMkBytes.At 0x60028#64) := fun {P pre mid suf} heq hlen hP => by
    obtain ⟨R, hR⟩ := witAt_mid_sep (a := 0x60028#64) pre mid suf hlen
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hR
    exact ⟨R, heq ▸ sep_iff.mpr ⟨m1, m2, hu, hd, hm1 ▸ hP, hm2⟩⟩
  have h3bs : Int.toBytes 8 (3#64).toInt = [3, 0, 0, 0, 0, 0, 0, 0] := by decide
  have h10bs : Int.toBytes 8 (10#64).toInt = [10, 0, 0, 0, 0, 0, 0, 0] := by decide
  have ⟨R1, hR1⟩ := hLift (P := cell64 (0x60020#64 + 8#64) 3#64) hB0 (by decide) (by
      have hA : (0x60028#64 : BitVec 64) + BitVec.ofNat 64 ([] : List UInt8).length =
          0x60020#64 + 8#64 := by decide
      rw [hA, ← h3bs]; exact cell64_bytes (0x60020#64 + 8#64) 3#64)
  have ⟨Rb1, hRb1⟩ := hLift
    (P := cell (t := i8) (0x60020#64 + 32#64) 109#8 ⋆ cell (t := i8) (0x60020#64 + 33#64) 107#8 ⋆
          cell (t := i8) (0x60020#64 + 34#64) 0#8) hB1 (by decide) (by
      have hb := witAt_bytes_sep (a := 0x60020#64 + 32#64) [109, 107, 0] (by decide) (by decide) 0
      dsimp only [witBytesPred] at hb
      simp only [show (0x60020#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 0 =
          0x60020#64 + 32#64 by decide,
        show (0x60020#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 1 = 0x60020#64 + 33#64 by decide,
        show (0x60020#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 2 = 0x60020#64 + 34#64 by decide]
        at hb
      have heqA : (0x60028#64 : BitVec 64) + BitVec.ofNat 64 pre1.length = 0x60020#64 + 32#64 := by
        decide
      rw [heqA]; framecalc using hb)
  have ⟨R0, hR0⟩ := hLift (P := cell64 (0x60040#64 + 8#64) 10#64) hB2 (by decide) (by
      have hA : (0x60028#64 : BitVec 64) + BitVec.ofNat 64 pre2.length = 0x60040#64 + 8#64 := by
        decide
      rw [hA, ← h10bs]; exact cell64_bytes (0x60040#64 + 8#64) 10#64)
  have ⟨Rb0, hRb0⟩ := hLift
    (P := cell (t := i8) (0x60040#64 + 32#64) 66#8 ⋆ cell (t := i8) (0x60040#64 + 33#64) 121#8 ⋆
          cell (t := i8) (0x60040#64 + 34#64) 116#8 ⋆ cell (t := i8) (0x60040#64 + 35#64) 101#8 ⋆
          cell (t := i8) (0x60040#64 + 36#64) 65#8 ⋆ cell (t := i8) (0x60040#64 + 37#64) 114#8 ⋆
          cell (t := i8) (0x60040#64 + 38#64) 114#8 ⋆ cell (t := i8) (0x60040#64 + 39#64) 97#8 ⋆
          cell (t := i8) (0x60040#64 + 40#64) 121#8 ⋆ cell (t := i8) (0x60040#64 + 41#64) 0#8)
    hB3 (by decide) (by
      have hb := witAt_bytes_sep (a := 0x60040#64 + 32#64)
        [66, 121, 116, 101, 65, 114, 114, 97, 121, 0] (by decide) (by decide) 0
      dsimp only [witBytesPred] at hb
      simp only [show (0x60040#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 0 =
          0x60040#64 + 32#64 by decide,
        show (0x60040#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 1 = 0x60040#64 + 33#64 by decide,
        show (0x60040#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 2 = 0x60040#64 + 34#64 by decide,
        show (0x60040#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 3 = 0x60040#64 + 35#64 by decide,
        show (0x60040#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 4 = 0x60040#64 + 36#64 by decide,
        show (0x60040#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 5 = 0x60040#64 + 37#64 by decide,
        show (0x60040#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 6 = 0x60040#64 + 38#64 by decide,
        show (0x60040#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 7 = 0x60040#64 + 39#64 by decide,
        show (0x60040#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 8 = 0x60040#64 + 40#64 by decide,
        show (0x60040#64 : BitVec 64) + 32#64 + BitVec.ofNat 64 9 = 0x60040#64 + 41#64 by decide]
        at hb
      have heqA : (0x60028#64 : BitVec 64) + BitVec.ofNat 64 pre3.length = 0x60040#64 + 32#64 := by
        decide
      rw [heqA]; framecalc using hb)
  refine ⟨3#64, R1, hR1, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨109#8, 107#8, 0#8, Rb1, by framecalc using hRb1, ?_⟩
  rw [ite_eq_right (by decide),
    show fIp 0x60040#64 = 1#32 by decide, ite_eq_right (by decide),
    show fTg 0x60040#64 = 249#32 by decide, ite_eq_right (by decide)]
  refine ⟨10#64, R0, hR0, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨66#8, 121#8, 116#8, 101#8, 65#8, 114#8, 114#8, 97#8, 121#8, 0#8, Rb0,
    by framecalc using hRb0, ?_⟩
  rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩

private theorem witV2_is_ba_mk_miss :
    Func.wpRoInd witV2Ro witV2BaMkEnv sfBotCodeSpec lk_sf_v2_is_ba_mk_name.body
      (1#64, ()) ∅ (fun (r, ()) m' => r = 0#32 ∧ m' = ∅) (fun _ _ _ _ => False) := by
  let S_ip : Spec [i64] [i32] := fun (p, ()) m Q _ => Q (if p = 1#64 then 0#32 else 1#32, ()) m
  let S_tg : Spec [i64] [i32] := fun _ _ _ _ => False
  let S_gt : Spec [i64, i32] [i64] := fun _ _ _ _ => False
  have hIp : witV2BaMkEnv.Has "lk_ro_is_ptr" S_ip := by
    rintro ⟨p, ⟨⟩⟩ m Q _ hq; dsimp only [witV2BaMkEnv]
    rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact hq
  have hTg : witV2BaMkEnv.Has "lk_ro_obj_tag" S_tg := fun _ _ _ _ h => h.elim
  have hGt : witV2BaMkEnv.Has "lk_ro_ctor_get" S_gt := fun _ _ _ _ h => h.elim
  refine lk_sf_v2_is_ba_mk_name_wp witV2Ro witV2BaMkEnv sfBotCodeSpec
    (S_isPtr := S_ip) (S_tag := S_tg) (S_get := S_gt)
    (fun _ _ _ _ _ _ h hi => hi _ _ h) (fun _ _ _ _ _ _ h _ => h.elim)
    (fun _ _ _ _ _ _ h _ => h.elim) hIp hTg hGt _ _ _ _ ?_
  dsimp only [lkSfV2IsBaMkNameSpec, lkV2CheckPtrTag, lkCps, S_ip]
  rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩

public section

/-- **Master `0`-Hypothesis (`isForall = false`!) Wave-E6 V2 Accel & Live-Hook TC Witness:**
concretely instantiates with **ZERO hypotheses**:
1. Exact `MR 123` `M = 0, fl = 128` budget ceiling (`sfTcSoundBudgetC 0 = 26`, `26 * 129 = 3354`).
2. V2 clamp bounds (`lkSfV2ClampMrd 0 = 64`, `lkSfV2ClampFuel 0 = 128`, `lkSfV2ClampFuel 1 = 1`,
   `lkSfV2ClampFuel 999 = 128`).
3. Unconditional `bvSolveVerifiedBin` `NativeBinAlignedSlabIndep` + `Qbe3WpSingleton` + `ModuleOk`
   and `V2SymMatchesBin "bv_solve_bytes_buf".toUTF8.data.toList bvSolveVerifiedBin`.
4. Real compiled `lk_sf_v2_is_ba_mk_name` accepting real `"ByteArray.mk"` memory (`0x60000#64 ↦
   1#32`) AND rejecting non-pointer scalar (`1#64 ↦ 0#32`).
5. LIVE non-vacuity of `witV2LiveΨ = sfV2CanonΨ1b ...` at `ro.codeAddr "lk_sf_v2_accel_cb" =
   some 0x80000240#64` (while V1 `sfCanonΨ1b` is uninhabited at `0x80000240#64`!).
6. Real compiled `lk_sf_v2_tc_err_to_ad_err` (`14#32 ↦ 16#32`) in `sfV2CanonΓSync`.
7. ALL `4/4` real compiled V2 adapters `lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}` realized
   in `sfV2CanonΓAd` AND `sfV2AdCode` with LIVE `witV2LiveΨ` at `M = 0, fl = 128` over `0`-axiom
   `SfL2BudgetApi`! -/
theorem nv_univV2AccelSound_zero_hyp :
    let Γrec : Env := fun g a b xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv witV2LiveΨ)
      (kBudget 0 128 6 0 + 1) g a b xs m Q (fun _ _ _ _ => False)
    sfTcSoundBudgetC 0 = 26 ∧
    sfTcNonRecDepth + kBudget 0 128 6 0 ≤ 26 * 129 ∧
    lkSfV2ClampMrd 0 = 64 ∧ lkSfV2ClampMrd 999 = 64 ∧
    lkSfV2ClampFuel 0 = 128 ∧ lkSfV2ClampFuel 1 = 1 ∧ lkSfV2ClampFuel 999 = 128 ∧
    V2SymMatchesBin "bv_solve_bytes_buf".toUTF8.data.toList bvSolveVerifiedBin ∧
    (∃ rc, NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 4096 rc) ∧
    Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      ByteArray.empty ByteArray.empty (zeroByteArray 4096) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    Func.wpRoInd witV2Ro witV2BaMkEnv sfBotCodeSpec lk_sf_v2_is_ba_mk_name.body
      (0x60000#64, ()) (witV2BaMkBytes.At 0x60028#64)
      (fun (r, ()) m' => r = 1#32 ∧ m' = witV2BaMkBytes.At 0x60028#64)
      (fun _ _ _ _ => False) ∧
    Func.wpRoInd witV2Ro witV2BaMkEnv sfBotCodeSpec lk_sf_v2_is_ba_mk_name.body
      (1#64, ()) ∅ (fun (r, ()) m' => r = 0#32 ∧ m' = ∅) (fun _ _ _ _ => False) ∧
    witV2LiveΨ 0x80000240#64 [i64, i64, i64, i64] [i64] (0#64, 0#64, 0#64, 0#64, ()) ∅
      (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False) ∧
    ¬ sfCanonΨ1b lkSfRtLiveMod witBudL2Mod witV2SemL2 true witV2Ro
      0x80000240#64 [i64, i64, i64, i64] [i64] (0#64, 0#64, 0#64, 0#64, ()) ∅
      (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False) ∧
    sfV2CanonΓSync lkSfRtLiveMod witBudL2Mod witBudL2Mod witV2SemL2 witV2SemL2 witV2ExecΨ witV2Ro
      "lk_sf_v2_tc_err_to_ad_err" [i32] [i32] (14#32, ()) ∅
      (fun (r, ()) m' => r = 16#32 ∧ m' = ∅) (fun _ _ _ _ => False) ∧
    sfV2Ad4SpecsAt
      (sfV2CanonΓAd lkSfRtLiveMod witBudL2Mod witBudL2Mod witV2SemL2 witV2SemL2 witV2ExecΨ witV2Ro)
      (sfV2AdCode lkSfRtLiveMod witBudL2Mod witBudL2Mod witV2SemL2 witV2SemL2 witV2ExecΨ witV2Ro)
      0x80000200#64 0x80000210#64 0x80000220#64 0x80000230#64
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) := by
  have hΨM : ∀ p as bs, SpecMono (witV2LiveΨ p as bs) :=
    sfV2CanonΨ1b_mono lkSfRtLiveMod witBudL2Mod witV2SemL2 witV2ExecΨ witV2Ro
  have hΨLe : CodeSpecLe witV2LiveΨ
      (sfV2CanonΨ1b lkSfRtLiveMod witBudL2Mod witV2SemL2 witV2ExecΨ witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hSync := sfV2CanonΓSync_has_v2_helpers witV2Deps witV2Api witV2_l2Sub witV2ExecΨ witV2Ro
    hL1Le hΨM hΨLe (by decide)
  have hAd4 := sfV2BudgetStep_all4_ad_in_sfV2AdCode_M0_fl128 witV2Deps witV2Api witV2_l2Sub
    witV2ExecΨ witV2Ro hL1Le hΨM hΨLe (by decide) (⟨rfl, rfl, rfl, rfl⟩ :
      SfV2AdOpsRoMatch witV2Ro 0x80000200#64 0x80000210#64 0x80000220#64 0x80000230#64)
  have hLiveHit : witV2LiveΨ 0x80000240#64 [i64, i64, i64, i64] [i64]
      (0#64, 0#64, 0#64, 0#64, ()) ∅ (fun (r, ()) m' => r = 0#64 ∧ m' = ∅)
      (fun _ _ _ _ => False) :=
    sfV2CanonΨ1b_nonvacuous_null lkSfRtLiveMod witBudL2Mod witV2SemL2 witV2ExecΨ witV2Ro rfl
  have hV1Miss : ¬ sfCanonΨ1b lkSfRtLiveMod witBudL2Mod witV2SemL2 true witV2Ro
      0x80000240#64 [i64, i64, i64, i64] [i64] (0#64, 0#64, 0#64, 0#64, ()) ∅
      (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) (fun _ _ _ _ => False) := by
    rintro ⟨_, _, hAddr, _⟩; dsimp only [witV2Ro] at hAddr; cases hAddr
  have hStep : sfTcNonRecDepth + kBudget 0 128 6 0 ≤ 26 * 129 := by
    have h := sfTcSound_steps_le_C 0 128 6 (by decide)
    rw [sfTcSoundBudgetC_zero] at h; omega
  exact ⟨sfTcSoundBudgetC_zero, hStep, by decide, by decide, by decide, by decide, by decide,
    Or.inl (by dsimp only [bvSolveVerifiedBin]; decide),
    bvSolve_universal_alignedSlabIndep_uncond ByteArray.empty ByteArray.empty 4096 (by decide),
    bvSolve_universal_qbe3WpSingleton ByteArray.empty ByteArray.empty 4096 (by decide),
    (fun _ hmem => nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
      bvSolve_universal_alignedSlabIndep hmem), witV2_is_ba_mk_hit, witV2_is_ba_mk_miss,
    hLiveHit, hV1Miss,
    hSync.1 (14#32, ()) ∅ (fun (r, ()) m' => r = 16#32 ∧ m' = ∅) (fun _ _ _ _ => False)
      ⟨by decide, rfl⟩,
    hAd4⟩

end

#eval show Lean.MetaM Unit from do
  let nm := ``nv_univV2AccelSound_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 witV2Ro
#assert_std3 witV2SemL2
#assert_std3 witV2ExecΨ
#assert_std3 witV2LiveΨ
#assert_std3 witV2BaMkBytes
#assert_std3 witV2BaMkEnv
#assert_std3 nv_univV2AccelSound_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundWitness
