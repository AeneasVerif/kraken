/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total-Safety Transitions for All 5 `lk_sf_ad_*` Callbacks
(`SingleFile/UnivDeclStepTotalSafeTcAd`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` total-safety transitions discharging all 5 real compiled `lk_sf_ad_*` callbacks over
`lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv`:

1. `sfSafeTc_adCheck_step` (`lkSfAdExprCbSpec ... 13#32`)
2. `sfSafeTc_adEnsureSort_step` (`lkSfAdExprCbSpec ... 7#32`)
3. `sfSafeTc_adIsProp_step` (`lkSfAdIsPropSpec`)
4. `sfSafeTc_adIsDefEq_step` (`lkSfAdIsDefEqSpec`)
5. `sfSafeTc_adAddInductive_step` (`lkSfAdAddInductiveSpec` covering ALL 4 OOM rollbacks,
   `lkTcStateInitExt_decode_witness_rich`, `core.hAddIndSafe`, `lkTcStateDestroyExt_decode_any`,
   3x `c0_mheap_free`, and `lkSfResolveIndErr`!) -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTcAd

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec.Slab LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.ExprMap Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpCanon FullWpBadHdr FullWpL1Check FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeTcAd leaked arch imports: {arch.toList}"

private theorem envMem_base_in {st : DecodeSt} {envRaw : BitVec 64} {envData : LkDecodeEnvData}
    {m : Mem 64} (hEnv : sfSafeEnvInv st envRaw envData) (hm : envData.mem st envRaw m) :
    envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : envData.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact sep_mem_of_left (by fperm hm.2.2 : (cell64 envRaw _ ⋆ _) m) fun _ hc => cell64_mem_base hc
  · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hm
    unfold lkEnvFullMem lkEnvStructMem at hm
    exact sep_mem_of_left (by fperm hm.2.2 : (cell64 envRaw _ ⋆ _) m) fun _ hc => cell64_mem_base hc

private theorem td_env_keep_in_outer {st : DecodeSt} {rt pool envRaw stRaw ctxRaw : BitVec 64}
    {hooks mrd fuel : BitVec 64} {le pad : BitVec 32} {envData : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {F R : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv st envRaw envData)
    (hm : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ td.mem st stRaw rt pool envRaw ⋆
           envData.mem st envRaw ⋆ F ⋆ R) m) :
    ∀ q, (q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) → q ∈ m := by
  intro q hq
  rcases hq with rfl | rfl | rfl | hqF
  · exact sep_mem_of_left (by unfold sfCtxMem at hm; fperm hm : (cell64 q stRaw ⋆ _) m)
      fun _ hc => cell64_mem_base hc
  · exact sep_mem_of_left (by unfold LkDecodeTcStateData.mem at hm; fperm hm : (cell64 q rt ⋆ _) m)
      fun _ hc => cell64_mem_base hc
  · exact sep_mem_of_left (by fperm hm : (envData.mem st q ⋆ _) m) fun _ hE =>
      envMem_base_in hEnv hE
  · exact sep_mem_of_left (by fperm hm : (F ⋆ _) m) hqF

private theorem td_env_ne_of_disj_all {st : DecodeSt} {rt pool envRaw stRaw ctxRaw blk : BitVec 64}
    {hooks mrd fuel : BitVec 64} {le pad : BitVec 32} {envData : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {R_blk F R_rest : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv st envRaw envData)
    (hBlk : ∀ mB, R_blk mB → blk ∈ mB)
    (hm : (R_blk ⋆ sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ F ⋆ R_rest) m) :
    ∀ q, (q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) → q ≠ blk := fun q hq => by
  symm
  exact sep_disjoint_mem_ne (by fperm hm :
    (R_blk ⋆ (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ td.mem st stRaw rt pool envRaw ⋆
      envData.mem st envRaw ⋆ F ⋆ R_rest)) m) hBlk fun _ hQ => td_env_keep_in_outer hEnv hQ q hq

private theorem mem_of_sep_l {P Q : Mem 64 → Prop} {a : BitVec 64} {m : Mem 64}
    (h : (P ⋆ Q) m) (hp : ∀ mx, P mx → a ∈ mx) : a ∈ m := sep_mem_of_left h hp

private theorem mem_of_sep_r {P Q : Mem 64 → Prop} {a : BitVec 64} {m : Mem 64}
    (h : (P ⋆ Q) m) (hq : ∀ mx, Q mx → a ∈ mx) : a ∈ m :=
  sep_mem_of_left (sep_cast h (sep_comm P Q)) hq

private theorem td_env_mem_in_F {st : DecodeSt} {rt pool envRaw stRaw : BitVec 64}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {R_rest : Mem 64 → Prop}
    (hEnv : sfSafeEnvInv st envRaw envData) :
    (td.c0.es ≠ 0#64 → ∀ mF,
      (td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ R_rest) mF → td.c0.es ∈ mF) ∧
    (td.c1.es ≠ 0#64 → ∀ mF,
      (td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ R_rest) mF → td.c1.es ∈ mF) ∧
    (td.c2.es ≠ 0#64 → ∀ mF,
      (td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ R_rest) mF → td.c2.es ∈ mF) ∧
    (td.c3.es ≠ 0#64 → ∀ mF,
      (td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ R_rest) mF → td.c3.es ∈ mF) ∧
    (td.c4.es ≠ 0#64 → ∀ mF,
      (td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ R_rest) mF → td.c4.es ∈ mF) ∧
    (td.s0.es ≠ 0#64 → ∀ mF,
      (td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ R_rest) mF → td.s0.es ∈ mF) ∧
    (td.s1.es ≠ 0#64 → ∀ mF,
      (td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ R_rest) mF → td.s1.es ∈ mF) ∧
    (envData.es ≠ 0#64 → ∀ mF,
      (td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ R_rest) mF →
        envData.es ∈ mF) := by
  have hMapIn : ∀ {d0 : LkDecodeExprMapData} {a : BitVec 64} {mX : Mem 64},
      d0.es ≠ 0#64 → d0.mem st a mX → d0.es ∈ mX := fun {d0 a mX} hne hm0 => by
    unfold LkDecodeExprMapData.mem at hm0; rw [ite_eq_right hne] at hm0
    cases htk : d0.tokEs with
    | none => rw [htk] at hm0; exact False.elim hm0
    | some sz =>
      rw [htk] at hm0; rcases hm0 with ⟨hsl, hfit, hlv, hms⟩
      refine sep_mem_of_left (by fperm hms :
        ((lkExprMapSlotsMem d0.es d0.slots ⋆
          lkDecodeModel.rawSlack d0.es (d0.cap.toNat * 24) sz) ⋆ _) mX) fun _ hS => ?_
      exact lkDecodeRawLive_region_mem_base hlv (sep_mono (fun _ hs => by
        have hr := lkExprMapSlotsMem_to_region_tc d0.slots (by omega) hs; rwa [hsl] at hr) hS)
  have hPsetIn : ∀ {d0 : LkDecodeExprPsetData} {a : BitVec 64} {mX : Mem 64},
      d0.es ≠ 0#64 → d0.mem st a mX → d0.es ∈ mX := fun {d0 a mX} hne hm0 => by
    unfold LkDecodeExprPsetData.mem at hm0; rw [ite_eq_right hne] at hm0
    cases htk : d0.tokEs with
    | none => rw [htk] at hm0; exact False.elim hm0
    | some sz =>
      rw [htk] at hm0; rcases hm0 with ⟨hsl, hfit, hlv, hms⟩
      refine sep_mem_of_left (by fperm hms :
        ((lkExprPsetSlotsMem d0.es d0.slots ⋆
          lkDecodeModel.rawSlack d0.es (d0.cap.toNat * 32) sz) ⋆ _) mX) fun _ hS => ?_
      exact lkDecodeRawLive_region_mem_base hlv (sep_mono (fun _ hs => by
        have hr := lkExprPsetSlotsMem_to_region_tc d0.slots (by omega) hs; rwa [hsl] at hr) hS)
  have hEnvIn : envData.es ≠ 0#64 → ∀ mX, envData.mem st envRaw mX → envData.es ∈ mX :=
    fun hne _ hm0 => by
      unfold LkDecodeEnvData.mem at hm0
      obtain ⟨_, _, hclt, _, _, htok, hsl, _, _, _, _, _, _⟩ := hEnv.2.2 hne
      rw [ite_eq_right hne, htok] at hm0; rcases hm0 with ⟨_, hlv, hms⟩
      refine sep_mem_of_left (by fperm hms :
        ((lkEnvSlots envData.es envData.slots ⋆
          lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
            (allocCap (envData.cap.toNat * 32))) ⋆ _) _) fun _ hS => ?_
      exact lkDecodeRawLive_region_mem_base hlv (sep_mono (fun _ hs => by
        have hr := lkEnvSlots_to_region envData.es envData.slots (by omega) hs; rwa [hsl] at hr) hS)
  have hInTd : ∀ {a : BitVec 64} {mF : Mem 64},
      (td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ R_rest) mF →
      (∀ mx, td.mem st stRaw rt pool envRaw mx → a ∈ mx) → a ∈ mF := fun h hT =>
    mem_of_sep_l h fun _ h1 => mem_of_sep_l h1 hT
  refine ⟨fun h _ hmF => hInTd hmF fun _ hT => by
      unfold LkDecodeTcStateData.mem at hT
      exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
        mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
          mem_of_sep_l hT fun _ hT => mem_of_sep_r hT fun _ => hMapIn h,
    fun h _ hmF => hInTd hmF fun _ hT => by
      unfold LkDecodeTcStateData.mem at hT
      exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
        mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
          mem_of_sep_r hT fun _ => hMapIn h,
    fun h _ hmF => hInTd hmF fun _ hT => by
      unfold LkDecodeTcStateData.mem at hT
      exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
        mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT => mem_of_sep_r hT fun _ => hMapIn h,
    fun h _ hmF => hInTd hmF fun _ hT => by
      unfold LkDecodeTcStateData.mem at hT
      exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
        mem_of_sep_l hT fun _ hT => mem_of_sep_r hT fun _ => hMapIn h,
    fun h _ hmF => hInTd hmF fun _ hT => by
      unfold LkDecodeTcStateData.mem at hT
      exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
        mem_of_sep_r hT fun _ => hMapIn h,
    fun h _ hmF => hInTd hmF fun _ hT => by
      unfold LkDecodeTcStateData.mem at hT
      exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
        mem_of_sep_r hT fun _ => hPsetIn h,
    fun h _ hmF => hInTd hmF fun _ hT => by
      unfold LkDecodeTcStateData.mem at hT
      exact mem_of_sep_l hT fun _ hT => mem_of_sep_r hT fun _ => hPsetIn h,
    fun h _ hmF => mem_of_sep_l hmF fun _ h1 => mem_of_sep_r h1 (hEnvIn h)⟩

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain lkSfAllocTcSpec lkSfFreeTcSpec lkSfSyncCtxEnvSpec
  lkTcStateClearCachesExtSpec lkTcDestroyExtSpec lkSfAdAddInductiveSpec lkSfAdAddInductiveRunSpec

private theorem reach_add_ex1 {st st1 : DecodeSt} {b1 ex1 rest : Bag} {p : BitVec 64}
    (hle1 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd b1 rest q)) st.1 st1.1)
    (hR : HeapReach st.1 (fun q => 0 < bagAdd b1 rest q) p) :
    HeapReach st1.1 (fun q => 0 < bagAdd b1 (bagAdd ex1 rest) q) p :=
  heapReach_mono_roots (fun x hq => by
    rcases (by dsimp only [bagAdd] at hq; omega : 0 < b1 x ∨ 0 < rest x) with h1 | h2
    · exact bagAdd_pos_left h1
    · exact bagAdd_pos_right (bagAdd_pos_right h2)) (lkHeapLeOn_reach_mono hle1 hR)

/-! ## 1. `lk_sf_ad_check` & `lk_sf_ad_ensure_sort` Total-Safety Steps -/

/-- **`lk_sf_ad_check` Total-Safety Step:** discharges `lkSfAdExprCbSpec ... 13#32` over
`lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv`, covering OOM, TC error, AND success! -/
theorem sfSafeTc_adCheck_step {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw mrd fuel e lps outErr :
      BitVec 64} {safety le pad oldErr : BitVec 32} {eV : LkExpr} {lpsV : List LkName}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : outErr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hE : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 e eV)
    (hLps : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveLpsIn st'.1 lps lpsV)
    (hER : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) e)
    (hLR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) lps)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
           cell (t := i32) outErr oldErr ⋆ F) m)
    (hQ : ∀ (r : BitVec 64) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (err = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st'.1 r eOut) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd td'.bag (bagAdd envData.bag rest)))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆
       cell (t := i32) outErr err ⋆ F) m' →
      Q (r, ()) m') :
    lkSfAdExprCbSpec lkSfAllocTcExtSpec core.S_tcCheck lkSfFreeTcExtSpec 13#32
      (ctxRaw, envRaw, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfAdExprCbSpec]
  refine sfSafeTc_allocTc_step hCtxNe hEnv hTc (by fperm hm)
    (fun st1 ex1 td1 m1 hp1 hle1 hEnv1 hTc1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
      refine ⟨oldErr, _, by fperm hm1, fun m2 hm2 => ?_⟩
      have hb : bagOfOptPtr 0#64 = bagEmpty := by unfold bagOfOptPtr; simp
      exact hQ 0#64 15#32 st1 ex1 td1 m2
        ⟨LkDecodePreservesOn.of_preservesRoots hp1, hle1⟩ hEnv1 hTc1
        (fun ⟨_, h0⟩ => absurd rfl h0) (by rw [hb, bagAdd_empty_left]; fperm hm2))
    (fun tcRaw tcCap st1 ex1 td1 m1 htcNe hge120 hliveTc hp1 hle1 hVer1 hEnv1 hTc1 hm1 => ?_)
  dsimp only; rw [ite_eq_right htcNe]
  let F1 := lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
    cell (t := i32) outErr oldErr ⋆ F
  have hm1a : (lkDecodeModel.inv rt st1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd ex1 rest))) ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64
        (if mrd = 0#64 then 4096#64 else mrd) (if fuel = 0#64 then 100000000#64 else fuel)
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td1.mem st1 stRaw rt 0#64 envRaw ⋆ envData.mem st1 envRaw ⋆ F1) m1 := by
    have hb : bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag rest)) =
        bagAdd td1.bag (bagAdd envData.bag (bagAdd ex1 rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm1; dsimp only [F1]; fperm hm1
  refine core.hChkSafe hrtNe htcNe hEnv1 hTc1 hVer1 (hE st1 hle1) (hLps st1 hle1)
    (reach_add_ex1 hle1 hER) (reach_add_ex1 hle1 hLR) hm1a
    fun r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
      st2 ex2 td2 m2 hp2 hEnv2 hTc2 hOut2 hm2 => ?_
  refine ⟨err', _, by
    unfold sfTcMem sfKernelDiagMem at hm2; simp only [BitVec.add_assoc] at hm2; fperm hm2, ?_⟩
  let e0 := lkSfTcErrToAdErr err'
  let errOut := if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0
  dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
  refine ⟨oldErr, _, by dsimp only [F1] at hm2; fperm hm2, fun m3 hm3 => ?_⟩
  have hliveTc2 : lkDecodeModel.rawLive st2 tcRaw 120 tcCap :=
    hp2.1.2 tcRaw 120 tcCap (Or.inl rfl) hliveTc
  have hKeepNeTc : ∀ q, (q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      q ≠ tcRaw := td_env_ne_of_disj_all (td := td2) (hooks := 0#64) (mrd := mrd) (fuel := fuel)
    (le := le) (pad := pad) (F := F) (rt := rt) (pool := 0#64) hEnv2
    (R_blk := sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad'
        de1 de2 dnm hooks' nms' ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap)
    (fun _ hT => lkDecodeRawLive_region_mem_base hliveTc2 (sf_tc_to_region120 hT))
    (by fperm hm3)
  have hm3a : (lkDecodeModel.inv rt st2
        (bagAdd (bagOfTcTmp lh de1 de2 dnm)
          (bagAdd td2.bag (bagAdd envData.bag
            (bagAdd (bagOfOptPtr r) (bagAdd ex2 (bagAdd ex1 rest)))))) ⋆
      sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td2.mem st2 stRaw rt 0#64 envRaw ⋆ envData.mem st2 envRaw ⋆
      (sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ cell (t := i32) outErr errOut ⋆ F)) m3 := by
    have hb : bagAdd ex2 (bagAdd (bagOfOptPtr r) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
          (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex1 rest))))) =
        bagAdd (bagOfTcTmp lh de1 de2 dnm)
          (bagAdd td2.bag (bagAdd envData.bag
            (bagAdd (bagOfOptPtr r) (bagAdd ex2 (bagAdd ex1 rest))))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm3; fperm hm3
  refine sfSafeTc_freeTc_envTc htcNe hge120 hliveTc2 hEnv2 hTc2 hm3a
    fun st3 ex3 m4 hp3 hEnv3 hTc3 hm4 => ?_
  have hKeep2 : ∀ q, (q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F1 mF → q ∈ mF) := fun q hq => by
    rcases hq with rfl | rfl | rfl | hqF
    · exact Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_l hM fun _ hM =>
        mem_of_sep_l hM fun _ hM => mem_of_sep_r hM fun _ hC => by
          unfold sfCtxMem at hC
          exact mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
            mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
              mem_of_sep_l hC fun _ hc => cell64_mem_base hc))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_r hM hqF))
  have hp03 : LkDecodePreservesReach st st3 (bagAdd envData.bag rest)
      (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) :=
    LkDecodePreservesReach.trans ⟨LkDecodePreservesOn.of_preservesRoots hp1, hle1⟩
      ((hp2.mono (fun x hq => by
          rcases (by dsimp only [bagAdd] at hq; omega : 0 < envData.bag x ∨ 0 < rest x) with h1 | h2
          · exact bagAdd_pos_left h1
          · exact bagAdd_pos_right (bagAdd_pos_right h2)) hKeep2).trans
        (hp3.mono (fun x hq => by
          rcases (by dsimp only [bagAdd] at hq; omega : 0 < envData.bag x ∨ 0 < rest x) with h1 | h2
          · exact bagAdd_pos_right (bagAdd_pos_left h1)
          · exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
              (bagAdd_pos_right (bagAdd_pos_right h2))))) hKeepNeTc))
  have hOut3 : errOut = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st3.1 r eOut := by
    rintro ⟨he0, hrNe⟩
    have hErr0 : err' = 0#32 := by
      dsimp only [errOut, e0] at he0; rw [ite_eq_right (fun h => hrNe h.1)] at he0
      exact lkSfTcErrToAdErr_eq_zero_of_eq he0
    obtain ⟨eOut, hEout⟩ := hOut2 ⟨hErr0, hrNe⟩
    have hposR : 0 < bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (bagOfOptPtr r) (bagAdd ex2 (bagAdd ex1 rest)))) r := by
      apply bagAdd_pos_right; apply bagAdd_pos_right; apply bagAdd_pos_left
      unfold bagOfOptPtr; rw [ite_eq_right hrNe]; simp [bagSingle]
    exact ⟨eOut, (hp3.1.1 r (.expr eOut) hposR ⟨hrNe, hEout⟩).2⟩
  have hBag4 : bagAdd ex3 (bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (bagOfOptPtr r) (bagAdd ex2 (bagAdd ex1 rest))))) =
      bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd (bagOfOptPtr r) (bagAdd td2.bag
        (bagAdd envData.bag rest))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBag4] at hm4
  exact hQ r errOut st3 (bagAdd ex3 (bagAdd ex2 ex1)) td2 m4 hp03 hEnv3 hTc3 hOut3 (by fperm hm4)

/-- **`lk_sf_ad_ensure_sort` Total-Safety Step:** discharges `lkSfAdExprCbSpec ... 7#32` over
`lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv`, covering OOM, TC error, AND success! -/
theorem sfSafeTc_adEnsureSort_step {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw mrd fuel se oe outErr :
      BitVec 64} {safety le pad oldErr : BitVec 32} {seV oeV : LkExpr}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : outErr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hSe : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 se seV)
    (hOe : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 oe oeV)
    (hSeR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) se)
    (hOeR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) oe)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
           cell (t := i32) outErr oldErr ⋆ F) m)
    (hQ : ∀ (r : BitVec 64) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (err = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st'.1 r eOut) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd td'.bag (bagAdd envData.bag rest)))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆
       cell (t := i32) outErr err ⋆ F) m' →
      Q (r, ()) m') :
    lkSfAdExprCbSpec lkSfAllocTcExtSpec core.S_tcEnsureSort lkSfFreeTcExtSpec 7#32
      (ctxRaw, envRaw, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfAdExprCbSpec]
  refine sfSafeTc_allocTc_step hCtxNe hEnv hTc (by fperm hm)
    (fun st1 ex1 td1 m1 hp1 hle1 hEnv1 hTc1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
      refine ⟨oldErr, _, by fperm hm1, fun m2 hm2 => ?_⟩
      have hb : bagOfOptPtr 0#64 = bagEmpty := by unfold bagOfOptPtr; simp
      exact hQ 0#64 15#32 st1 ex1 td1 m2
        ⟨LkDecodePreservesOn.of_preservesRoots hp1, hle1⟩ hEnv1 hTc1
        (fun ⟨_, h0⟩ => absurd rfl h0) (by rw [hb, bagAdd_empty_left]; fperm hm2))
    (fun tcRaw tcCap st1 ex1 td1 m1 htcNe hge120 hliveTc hp1 hle1 hVer1 hEnv1 hTc1 hm1 => ?_)
  dsimp only; rw [ite_eq_right htcNe]
  let F1 := lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
    cell (t := i32) outErr oldErr ⋆ F
  have hm1a : (lkDecodeModel.inv rt st1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd ex1 rest))) ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64
        (if mrd = 0#64 then 4096#64 else mrd) (if fuel = 0#64 then 100000000#64 else fuel)
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td1.mem st1 stRaw rt 0#64 envRaw ⋆ envData.mem st1 envRaw ⋆ F1) m1 := by
    have hb : bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag rest)) =
        bagAdd td1.bag (bagAdd envData.bag (bagAdd ex1 rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm1; dsimp only [F1]; fperm hm1
  refine core.hEsSafe hrtNe htcNe hEnv1 hTc1 hVer1 (hSe st1 hle1) (hOe st1 hle1)
    (reach_add_ex1 hle1 hSeR) (reach_add_ex1 hle1 hOeR) hm1a
    fun r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
      st2 ex2 td2 m2 hp2 hEnv2 hTc2 hOut2 hm2 => ?_
  refine ⟨err', _, by
    unfold sfTcMem sfKernelDiagMem at hm2; simp only [BitVec.add_assoc] at hm2; fperm hm2, ?_⟩
  let e0 := lkSfTcErrToAdErr err'
  let errOut := if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0
  dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
  refine ⟨oldErr, _, by dsimp only [F1] at hm2; fperm hm2, fun m3 hm3 => ?_⟩
  have hliveTc2 : lkDecodeModel.rawLive st2 tcRaw 120 tcCap :=
    hp2.1.2 tcRaw 120 tcCap (Or.inl rfl) hliveTc
  have hKeepNeTc : ∀ q, (q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      q ≠ tcRaw := td_env_ne_of_disj_all (td := td2) (hooks := 0#64) (mrd := mrd) (fuel := fuel)
    (le := le) (pad := pad) (F := F) (rt := rt) (pool := 0#64) hEnv2
    (R_blk := sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad'
        de1 de2 dnm hooks' nms' ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap)
    (fun _ hT => lkDecodeRawLive_region_mem_base hliveTc2 (sf_tc_to_region120 hT))
    (by fperm hm3)
  have hm3a : (lkDecodeModel.inv rt st2
        (bagAdd (bagOfTcTmp lh de1 de2 dnm)
          (bagAdd td2.bag (bagAdd envData.bag
            (bagAdd (bagOfOptPtr r) (bagAdd ex2 (bagAdd ex1 rest)))))) ⋆
      sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td2.mem st2 stRaw rt 0#64 envRaw ⋆ envData.mem st2 envRaw ⋆
      (sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ cell (t := i32) outErr errOut ⋆ F)) m3 := by
    have hb : bagAdd ex2 (bagAdd (bagOfOptPtr r) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
          (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex1 rest))))) =
        bagAdd (bagOfTcTmp lh de1 de2 dnm)
          (bagAdd td2.bag (bagAdd envData.bag
            (bagAdd (bagOfOptPtr r) (bagAdd ex2 (bagAdd ex1 rest))))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm3; fperm hm3
  refine sfSafeTc_freeTc_envTc htcNe hge120 hliveTc2 hEnv2 hTc2 hm3a
    fun st3 ex3 m4 hp3 hEnv3 hTc3 hm4 => ?_
  have hKeep2 : ∀ q, (q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F1 mF → q ∈ mF) := fun q hq => by
    rcases hq with rfl | rfl | rfl | hqF
    · exact Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_l hM fun _ hM =>
        mem_of_sep_l hM fun _ hM => mem_of_sep_r hM fun _ hC => by
          unfold sfCtxMem at hC
          exact mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
            mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
              mem_of_sep_l hC fun _ hc => cell64_mem_base hc))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_r hM hqF))
  have hp03 : LkDecodePreservesReach st st3 (bagAdd envData.bag rest)
      (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) :=
    LkDecodePreservesReach.trans ⟨LkDecodePreservesOn.of_preservesRoots hp1, hle1⟩
      ((hp2.mono (fun x hq => by
          rcases (by dsimp only [bagAdd] at hq; omega : 0 < envData.bag x ∨ 0 < rest x) with h1 | h2
          · exact bagAdd_pos_left h1
          · exact bagAdd_pos_right (bagAdd_pos_right h2)) hKeep2).trans
        (hp3.mono (fun x hq => by
          rcases (by dsimp only [bagAdd] at hq; omega : 0 < envData.bag x ∨ 0 < rest x) with h1 | h2
          · exact bagAdd_pos_right (bagAdd_pos_left h1)
          · exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
              (bagAdd_pos_right (bagAdd_pos_right h2))))) hKeepNeTc))
  have hOut3 : errOut = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st3.1 r eOut := by
    rintro ⟨he0, hrNe⟩
    have hErr0 : err' = 0#32 := by
      dsimp only [errOut, e0] at he0; rw [ite_eq_right (fun h => hrNe h.1)] at he0
      exact lkSfTcErrToAdErr_eq_zero_of_eq he0
    obtain ⟨eOut, hEout⟩ := hOut2 ⟨hErr0, hrNe⟩
    have hposR : 0 < bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (bagOfOptPtr r) (bagAdd ex2 (bagAdd ex1 rest)))) r := by
      apply bagAdd_pos_right; apply bagAdd_pos_right; apply bagAdd_pos_left
      unfold bagOfOptPtr; rw [ite_eq_right hrNe]; simp [bagSingle]
    exact ⟨eOut, (hp3.1.1 r (.expr eOut) hposR ⟨hrNe, hEout⟩).2⟩
  have hBag4 : bagAdd ex3 (bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (bagOfOptPtr r) (bagAdd ex2 (bagAdd ex1 rest))))) =
      bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd (bagOfOptPtr r) (bagAdd td2.bag
        (bagAdd envData.bag rest))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBag4] at hm4
  exact hQ r errOut st3 (bagAdd ex3 (bagAdd ex2 ex1)) td2 m4 hp03 hEnv3 hTc3 hOut3 (by fperm hm4)

/-! ## 2. `lk_sf_ad_is_prop` & `lk_sf_ad_is_def_eq` Total-Safety Steps -/

/-- **`lk_sf_ad_is_prop` Total-Safety Step:** discharges `lkSfAdIsPropSpec` over
`lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv`, covering OOM, TC error (`2#32`), false,
and true! -/
theorem sfSafeTc_adIsProp_step {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw mrd fuel ty outErr :
      BitVec 64} {safety le pad oldErr : BitVec 32} {tyV : LkExpr}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : outErr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hTy : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 ty tyV)
    (hTyR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) ty)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
           cell (t := i32) outErr oldErr ⋆ F) m)
    (hQ : ∀ (res err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag rest))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆
       cell (t := i32) outErr err ⋆ F) m' →
      Q (res, ()) m') :
    lkSfAdIsPropSpec lkSfAllocTcExtSpec core.S_tcIsProp lkSfFreeTcExtSpec
      (ctxRaw, envRaw, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfAdIsPropSpec]
  refine sfSafeTc_allocTc_step hCtxNe hEnv hTc (by fperm hm)
    (fun st1 ex1 td1 m1 hp1 hle1 hEnv1 hTc1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
      exact ⟨oldErr, _, by fperm hm1, fun m2 hm2 =>
        hQ 0#32 15#32 st1 ex1 td1 m2 ⟨LkDecodePreservesOn.of_preservesRoots hp1, hle1⟩ hEnv1 hTc1
          (by fperm hm2)⟩)
    (fun tcRaw tcCap st1 ex1 td1 m1 htcNe hge120 hliveTc hp1 hle1 hVer1 hEnv1 hTc1 hm1 => ?_)
  dsimp only; rw [ite_eq_right htcNe]
  let F1 := lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
    cell (t := i32) outErr oldErr ⋆ F
  have hm1a : (lkDecodeModel.inv rt st1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd ex1 rest))) ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64
        (if mrd = 0#64 then 4096#64 else mrd) (if fuel = 0#64 then 100000000#64 else fuel)
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td1.mem st1 stRaw rt 0#64 envRaw ⋆ envData.mem st1 envRaw ⋆ F1) m1 := by
    have hb : bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag rest)) =
        bagAdd td1.bag (bagAdd envData.bag (bagAdd ex1 rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm1; dsimp only [F1]; fperm hm1
  refine core.hIpSafe hrtNe htcNe hEnv1 hTc1 hVer1 (hTy st1 hle1) (reach_add_ex1 hle1 hTyR) hm1a
    fun r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
      st2 ex2 td2 m2 hp2 hEnv2 hTc2 hm2 => ?_
  have hliveTc2 : lkDecodeModel.rawLive st2 tcRaw 120 tcCap :=
    hp2.1.2 tcRaw 120 tcCap (Or.inl rfl) hliveTc
  have finish : ∀ (resOut errOut : BitVec 32) (m3 : Mem 64),
      (lkDecodeModel.inv rt st2
          (bagAdd ex2 (bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex1 rest))))) ⋆
       sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       td2.mem st2 stRaw rt 0#64 envRaw ⋆ envData.mem st2 envRaw ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ cell (t := i32) outErr errOut ⋆ F) m3 →
      lkCps lkSfFreeTcExtSpec (tcRaw, ()) (fun () m4 => Q (resOut, ()) m4) m3 := by
    intro resOut errOut m3 hm3
    have hKeepNeTc : ∀ q, (q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        q ≠ tcRaw := td_env_ne_of_disj_all (td := td2) (hooks := 0#64) (mrd := mrd) (fuel := fuel)
      (le := le) (pad := pad) (F := F) (rt := rt) (pool := 0#64) hEnv2
      (R_blk := sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad'
        de1 de2 dnm hooks' nms' ⋆
        lkDecodeModel.rawSlack tcRaw 120 tcCap)
      (fun _ hT => lkDecodeRawLive_region_mem_base hliveTc2 (sf_tc_to_region120 hT))
      (by fperm hm3)
    have hm3a : (lkDecodeModel.inv rt st2
          (bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex2 (bagAdd ex1 rest))))) ⋆
        sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
        lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
        td2.mem st2 stRaw rt 0#64 envRaw ⋆ envData.mem st2 envRaw ⋆
        (sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ cell (t := i32) outErr errOut ⋆ F)) m3 := by
      have hb : bagAdd ex2 (bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex1 rest)))) =
          bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex2 (bagAdd ex1 rest)))) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb] at hm3; fperm hm3
    refine sfSafeTc_freeTc_envTc htcNe hge120 hliveTc2 hEnv2 hTc2 hm3a
      fun st3 ex3 m4 hp3 hEnv3 hTc3 hm4 => ?_
    have hKeep2 : ∀ q, (q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F1 mF → q ∈ mF) := fun q hq => by
      rcases hq with rfl | rfl | rfl | hqF
      · exact Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_l hM fun _ hM =>
          mem_of_sep_l hM fun _ hM => mem_of_sep_r hM fun _ hC => by
            unfold sfCtxMem at hC
            exact mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
              mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
                mem_of_sep_l hC fun _ hc => cell64_mem_base hc))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_r hM hqF))
    have hp03 : LkDecodePreservesReach st st3 (bagAdd envData.bag rest)
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) :=
      LkDecodePreservesReach.trans ⟨LkDecodePreservesOn.of_preservesRoots hp1, hle1⟩
        ((hp2.mono (fun x hq => by
            rcases (by dsimp only [bagAdd] at hq; omega :
              0 < envData.bag x ∨ 0 < rest x) with h1 | h2
            · exact bagAdd_pos_left h1
            · exact bagAdd_pos_right (bagAdd_pos_right h2)) hKeep2).trans
          (hp3.mono (fun x hq => by
            rcases (by dsimp only [bagAdd] at hq; omega :
              0 < envData.bag x ∨ 0 < rest x) with h1 | h2
            · exact bagAdd_pos_right (bagAdd_pos_left h1)
            · exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
                (bagAdd_pos_right h2)))) hKeepNeTc))
    have hBag4 : bagAdd ex3 (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex2 (bagAdd ex1 rest)))) =
        bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd td2.bag (bagAdd envData.bag rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBag4] at hm4
    exact hQ resOut errOut st3 (bagAdd ex3 (bagAdd ex2 ex1)) td2 m4 hp03 hEnv3 hTc3 (by fperm hm4)
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    refine ⟨err', _, by
    unfold sfTcMem sfKernelDiagMem at hm2; simp only [BitVec.add_assoc] at hm2; fperm hm2, ?_⟩
    dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
    exact ⟨oldErr, _, by dsimp only [F1] at hm2; fperm hm2, fun m3 hm3 =>
      finish 0#32 _ m3 (by fperm hm3)⟩
  · rw [ite_eq_right hr2]
    dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
    exact ⟨oldErr, _, by dsimp only [F1] at hm2; fperm hm2, fun m3 hm3 =>
      finish _ 0#32 m3 (by fperm hm3)⟩

/-- **`lk_sf_ad_is_def_eq` Total-Safety Step:** discharges `lkSfAdIsDefEqSpec` over
`lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv`, covering OOM, TC error (`2#32`), false,
and true! -/
theorem sfSafeTc_adIsDefEq_step {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw mrd fuel t s outErr :
      BitVec 64} {safety le pad oldErr : BitVec 32} {tV sV : LkExpr}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : outErr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hT : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 t tV)
    (hS : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 s sV)
    (hTR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) t)
    (hSR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) s)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
           cell (t := i32) outErr oldErr ⋆ F) m)
    (hQ : ∀ (res err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag rest))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆
       cell (t := i32) outErr err ⋆ F) m' →
      Q (res, ()) m') :
    lkSfAdIsDefEqSpec lkSfAllocTcExtSpec core.S_tcIsDefEq lkSfFreeTcExtSpec
      (ctxRaw, envRaw, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfAdIsDefEqSpec]
  refine sfSafeTc_allocTc_step hCtxNe hEnv hTc (by fperm hm)
    (fun st1 ex1 td1 m1 hp1 hle1 hEnv1 hTc1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
      exact ⟨oldErr, _, by fperm hm1, fun m2 hm2 =>
        hQ 0#32 15#32 st1 ex1 td1 m2 ⟨LkDecodePreservesOn.of_preservesRoots hp1, hle1⟩ hEnv1 hTc1
          (by fperm hm2)⟩)
    (fun tcRaw tcCap st1 ex1 td1 m1 htcNe hge120 hliveTc hp1 hle1 hVer1 hEnv1 hTc1 hm1 => ?_)
  dsimp only; rw [ite_eq_right htcNe]
  let F1 := lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
    cell (t := i32) outErr oldErr ⋆ F
  have hm1a : (lkDecodeModel.inv rt st1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd ex1 rest))) ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64
        (if mrd = 0#64 then 4096#64 else mrd) (if fuel = 0#64 then 100000000#64 else fuel)
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td1.mem st1 stRaw rt 0#64 envRaw ⋆ envData.mem st1 envRaw ⋆ F1) m1 := by
    have hb : bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag rest)) =
        bagAdd td1.bag (bagAdd envData.bag (bagAdd ex1 rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm1; dsimp only [F1]; fperm hm1
  refine core.hDeqSafe hrtNe htcNe hEnv1 hTc1 hVer1 (hT st1 hle1) (hS st1 hle1)
    (reach_add_ex1 hle1 hTR) (reach_add_ex1 hle1 hSR) hm1a
    fun r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
      st2 ex2 td2 m2 hp2 hEnv2 hTc2 hm2 => ?_
  have hliveTc2 : lkDecodeModel.rawLive st2 tcRaw 120 tcCap :=
    hp2.1.2 tcRaw 120 tcCap (Or.inl rfl) hliveTc
  have finish : ∀ (resOut errOut : BitVec 32) (m3 : Mem 64),
      (lkDecodeModel.inv rt st2
          (bagAdd ex2 (bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex1 rest))))) ⋆
       sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       td2.mem st2 stRaw rt 0#64 envRaw ⋆ envData.mem st2 envRaw ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ cell (t := i32) outErr errOut ⋆ F) m3 →
      lkCps lkSfFreeTcExtSpec (tcRaw, ()) (fun () m4 => Q (resOut, ()) m4) m3 := by
    intro resOut errOut m3 hm3
    have hKeepNeTc : ∀ q, (q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        q ≠ tcRaw := td_env_ne_of_disj_all (td := td2) (hooks := 0#64) (mrd := mrd) (fuel := fuel)
      (le := le) (pad := pad) (F := F) (rt := rt) (pool := 0#64) hEnv2
      (R_blk := sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad'
        de1 de2 dnm hooks' nms' ⋆
        lkDecodeModel.rawSlack tcRaw 120 tcCap)
      (fun _ hT => lkDecodeRawLive_region_mem_base hliveTc2 (sf_tc_to_region120 hT))
      (by fperm hm3)
    have hm3a : (lkDecodeModel.inv rt st2
          (bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex2 (bagAdd ex1 rest))))) ⋆
        sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
        lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
        td2.mem st2 stRaw rt 0#64 envRaw ⋆ envData.mem st2 envRaw ⋆
        (sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ cell (t := i32) outErr errOut ⋆ F)) m3 := by
      have hb : bagAdd ex2 (bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex1 rest)))) =
          bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex2 (bagAdd ex1 rest)))) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb] at hm3; fperm hm3
    refine sfSafeTc_freeTc_envTc htcNe hge120 hliveTc2 hEnv2 hTc2 hm3a
      fun st3 ex3 m4 hp3 hEnv3 hTc3 hm4 => ?_
    have hKeep2 : ∀ q, (q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F1 mF → q ∈ mF) := fun q hq => by
      rcases hq with rfl | rfl | rfl | hqF
      · exact Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_l hM fun _ hM =>
          mem_of_sep_l hM fun _ hM => mem_of_sep_r hM fun _ hC => by
            unfold sfCtxMem at hC
            exact mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
              mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
                mem_of_sep_l hC fun _ hc => cell64_mem_base hc))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_r hM hqF))
    have hp03 : LkDecodePreservesReach st st3 (bagAdd envData.bag rest)
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) :=
      LkDecodePreservesReach.trans ⟨LkDecodePreservesOn.of_preservesRoots hp1, hle1⟩
        ((hp2.mono (fun x hq => by
            rcases (by dsimp only [bagAdd] at hq; omega :
              0 < envData.bag x ∨ 0 < rest x) with h1 | h2
            · exact bagAdd_pos_left h1
            · exact bagAdd_pos_right (bagAdd_pos_right h2)) hKeep2).trans
          (hp3.mono (fun x hq => by
            rcases (by dsimp only [bagAdd] at hq; omega :
              0 < envData.bag x ∨ 0 < rest x) with h1 | h2
            · exact bagAdd_pos_right (bagAdd_pos_left h1)
            · exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
                (bagAdd_pos_right h2)))) hKeepNeTc))
    have hBag4 : bagAdd ex3 (bagAdd td2.bag (bagAdd envData.bag (bagAdd ex2 (bagAdd ex1 rest)))) =
        bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd td2.bag (bagAdd envData.bag rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBag4] at hm4
    exact hQ resOut errOut st3 (bagAdd ex3 (bagAdd ex2 ex1)) td2 m4 hp03 hEnv3 hTc3 (by fperm hm4)
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    refine ⟨err', _, by
    unfold sfTcMem sfKernelDiagMem at hm2; simp only [BitVec.add_assoc] at hm2; fperm hm2, ?_⟩
    dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
    exact ⟨oldErr, _, by dsimp only [F1] at hm2; fperm hm2, fun m3 hm3 =>
      finish 0#32 _ m3 (by fperm hm3)⟩
  · rw [ite_eq_right hr2]
    dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
    exact ⟨oldErr, _, by dsimp only [F1] at hm2; fperm hm2, fun m3 hm3 =>
      finish _ 0#32 m3 (by fperm hm3)⟩

/-! ## 3. `lk_sf_ad_add_inductive` Total-Safety Step (All 4 OOM Rollbacks + Full Teardown) -/

/-- Helper covering steps 5–7 of `sfSafeTc_adAddInductive_step` (`lk_sf_ad_add_inductive_run`,
`lk_tc_state_destroy`, 3x `c0_mheap_free`, and `lkSfResolveIndErr`). -/
private theorem sfSafeTc_adAddInductive_run_teardown {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState}
    {rt envRaw stRaw ctxRaw mrd fuel decl outErr indSt indOps indCtx nm : BitVec 64}
    {le pad oldErr : BitVec 32} {lps : List LkName} {nP : Nat} {tys : List LkInductiveType}
    {isU : Bool} {stCap opsCap ctxCap : Nat} {envData : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {st st4 : DecodeSt} {rest : Bag} {F : Mem 64 → Prop}
    {m4 : Mem 64} {Q : Post [i32]}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (iAddrs : SfIndCbAddrs ro) (hrtNe : rt ≠ 0#64) (hOutNe : outErr ≠ 0#64)
    (hindCtxNe : indCtx ≠ 0#64) (hindOpsNe : indOps ≠ 0#64)
    (hCtxNeOps : indCtx ≠ indOps) (hStNeOps : indSt ≠ indOps) (hStNeCtx : indSt ≠ indCtx)
    (hp04 : lkDecodeModel.PreservesRoots st st4 (bagAdd td.bag (bagAdd envData.bag rest)))
    (hEnv4 : sfSafeEnvInv st4 envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hIndTdSafe : sfSafeTcInv st4 indSt envRaw
      (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw envData.ver)))
    (hDecl4 : LiveDeclIn st4.1 decl (.inductDecl lps nP tys isU))
    (hDeclR : 0 < rest decl)
    (hliveSt4 : lkDecodeModel.rawLive st4 indSt 216 stCap)
    (hliveCtx4 : lkDecodeModel.rawLive st4 indCtx 40 ctxCap)
    (hliveOps4 : lkDecodeModel.rawLive st4 indOps 56 opsCap)
    (hm4b : (lkDecodeModel.inv rt st4
          (bagAdd (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw envData.ver)).bag
            (bagAdd envData.bag (bagAdd td.bag rest))) ⋆
        (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw envData.ver)).mem
          st4 indSt rt 0#64 envRaw ⋆
        envData.mem st4 envRaw ⋆ td.mem st4 stRaw rt 0#64 envRaw ⋆
        sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ cell (t := i32) outErr oldErr ⋆ F ⋆
        lkDecodeModel.rawSlack indSt 216 stCap ⋆
        region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap ⋆
        region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap) m4)
    (hQ : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesOn st st' rest
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData' → sfSafeTcInv st' stRaw envRaw td →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td.bag (bagAdd envData'.bag rest))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td.mem st' stRaw rt 0#64 envRaw ⋆ envData'.mem st' envRaw ⋆
       cell (t := i32) outErr rc ⋆ F) m' →
      Q (rc, ()) m') :
    lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec core.S_envAddInd
      (ctxRaw, indSt, indCtx, indOps, decl, outErr, ()) m4 Q (fun _ _ _ _ => False) := by
  let KeepOuter := fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF
  let indTd0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw envData.ver)
  obtain ⟨c0, c1, c2, c3, c4, c5, hm4c⟩ :=
    sf_region40_to_ctx (ctx := indCtx) (m := m4) (by fperm hm4b)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, hm4d⟩ :=
    sf_region56_to_indOps (ops := indOps) (m := m4) (by fperm hm4c)
  unfold lkSfAdAddInductiveRunSpec; dsimp only
  refine ⟨rt, 0#64, envRaw, 0#64, mrd, fuel,
    iAddrs.pWhnf, iAddrs.pInf, iAddrs.pChk, iAddrs.pEs, iAddrs.pEt, iAddrs.pDeq,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, _,
    iAddrs.hWhnf, iAddrs.hInf, iAddrs.hChk, iAddrs.hEs, iAddrs.hEt, iAddrs.hDeq,
    by unfold LkDecodeTcStateData.mem sfCtxMem at hm4d; unfold lkSfCtxMem; fperm hm4d,
    fun m5 hm5 => ?_⟩
  let Frun := td.mem st4 stRaw rt 0#64 envRaw ⋆ sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
    cell (t := i32) outErr oldErr ⋆ F ⋆
    lkDecodeModel.rawSlack indSt 216 stCap ⋆
    lkDecodeModel.rawSlack indOps 56 opsCap ⋆
    lkDecodeModel.rawSlack indCtx 40 ctxCap
  have hm5a : (lkDecodeModel.inv rt st4
        (bagAdd indTd0.bag (bagAdd envData.bag (bagAdd td.bag rest))) ⋆
      indTd0.mem st4 indSt rt 0#64 envRaw ⋆ envData.mem st4 envRaw ⋆
      lkSfCtxMem indCtx indSt 0#64 mrd fuel 0#32 0#32 ⋆
      lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
        iAddrs.pDeq indCtx ⋆ Frun) m5 := by
    dsimp only [Frun]; unfold LkDecodeTcStateData.mem sfCtxMem; fperm hm5
  refine core.hAddIndSafe hrtNe hindCtxNe hindOpsNe hEnv4 hIndTdSafe hDecl4
    (TwoZoneReach.root (bagAdd_pos_right hDeclR)) hm5a
    fun irc innerErr st5 ex5 envData' indTd' m6 hp5 hEnv5 hm6 => ?_
  refine ⟨innerErr, _, by unfold lkSfCtxMem at hm6; fperm hm6, ?_⟩
  -- 6. lk_tc_state_destroy(indSt) via lkTcStateDestroyExt_decode_any
  let Fdest := envData'.mem st5 envRaw ⋆
    lkSfCtxMem indCtx indSt 0#64 mrd fuel innerErr 0#32 ⋆
    lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
      iAddrs.pDeq indCtx ⋆ Frun
  have hm6a : (lkDecodeModel.inv rt st5
        (bagAdd indTd'.bag (bagAdd envData'.bag (bagAdd ex5 (bagAdd td.bag rest)))) ⋆
      indTd'.mem st5 indSt rt 0#64 envRaw ⋆ Fdest) m6 := by
    have hb : bagAdd ex5 (bagAdd indTd'.bag (bagAdd envData'.bag (bagAdd td.bag rest))) =
        bagAdd indTd'.bag (bagAdd envData'.bag (bagAdd ex5 (bagAdd td.bag rest))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm6; dsimp only [Fdest]; fperm hm6
  refine lkTcStateDestroyExt_decode_any hm6a fun st6 ex6 m7 hp6 hm7 => ?_
  -- Lift raw liveness of indOps, indCtx, indSt, td.mem, envData'.mem across st4 -> st5 -> st6!
  have hliveSt5 : lkDecodeModel.rawLive st5 indSt 216 stCap :=
    hp5.2 indSt 216 stCap (Or.inl rfl) hliveSt4
  have hliveCtx5 : lkDecodeModel.rawLive st5 indCtx 40 ctxCap :=
    hp5.2 indCtx 40 ctxCap (Or.inr (Or.inl rfl)) hliveCtx4
  have hliveOps5 : lkDecodeModel.rawLive st5 indOps 56 opsCap :=
    hp5.2 indOps 56 opsCap (Or.inr (Or.inr (Or.inl rfl))) hliveOps4
  have hliveSt6 : lkDecodeModel.rawLive st6 indSt 216 stCap :=
    hp6.2 indSt 216 stCap (Or.inl rfl) hliveSt5
  have hliveCtx6 : lkDecodeModel.rawLive st6 indCtx 40 ctxCap :=
    hp6.2 indCtx 40 ctxCap (Or.inr fun _ hD =>
      mem_of_sep_l hD fun _ hD => mem_of_sep_l hD fun _ hD => mem_of_sep_r hD fun _ hC => by
        unfold lkSfCtxMem at hC
        exact mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
          mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
            mem_of_sep_l hC fun _ hc => cell64_mem_base hc) hliveCtx5
  have hliveOps6 : lkDecodeModel.rawLive st6 indOps 56 opsCap :=
    hp6.2 indOps 56 opsCap (Or.inr fun _ hD =>
      mem_of_sep_l hD fun _ hD => mem_of_sep_r hD fun _ hO => by
        unfold lkSfIndTcOpsMem at hO
        exact mem_of_sep_l hO fun _ hO => mem_of_sep_l hO fun _ hO =>
          mem_of_sep_l hO fun _ hO => mem_of_sep_l hO fun _ hO =>
            mem_of_sep_l hO fun _ hO => mem_of_sep_l hO fun _ hc => cell64_mem_base hc) hliveOps5
  have hMapInM : ∀ {stA : DecodeSt} {d0 : LkDecodeExprMapData} {a : BitVec 64},
      d0.es ≠ 0#64 → ∀ m0, d0.mem stA a m0 → d0.es ∈ m0 := fun {stA d0 a} hne _ hm0 => by
    unfold LkDecodeExprMapData.mem at hm0; rw [ite_eq_right hne] at hm0
    cases htk : d0.tokEs with
    | none => rw [htk] at hm0; exact False.elim hm0
    | some sz =>
      rw [htk] at hm0; rcases hm0 with ⟨hsl, hfit, hlv, hms⟩
      refine sep_mem_of_left (by fperm hms :
        ((lkExprMapSlotsMem d0.es d0.slots ⋆
          lkDecodeModel.rawSlack d0.es (d0.cap.toNat * 24) sz) ⋆
          lkExprMapMem a d0.es d0.cap d0.len) _) fun _ hS => ?_
      exact lkDecodeRawLive_region_mem_base hlv (sep_mono (fun _ hs => by
        have hr := lkExprMapSlotsMem_to_region_tc d0.slots (by omega) hs; rwa [hsl] at hr) hS)
  have hPsetInM : ∀ {stA : DecodeSt} {d0 : LkDecodeExprPsetData} {a : BitVec 64},
      d0.es ≠ 0#64 → ∀ m0, d0.mem stA a m0 → d0.es ∈ m0 := fun {stA d0 a} hne _ hm0 => by
    unfold LkDecodeExprPsetData.mem at hm0; rw [ite_eq_right hne] at hm0
    cases htk : d0.tokEs with
    | none => rw [htk] at hm0; exact False.elim hm0
    | some sz =>
      rw [htk] at hm0; rcases hm0 with ⟨hsl, hfit, hlv, hms⟩
      refine sep_mem_of_left (by fperm hms :
        ((lkExprPsetSlotsMem d0.es d0.slots ⋆
          lkDecodeModel.rawSlack d0.es (d0.cap.toNat * 32) sz) ⋆
          lkExprPsetMem a d0.es d0.cap d0.len) _) fun _ hS => ?_
      exact lkDecodeRawLive_region_mem_base hlv (sep_mono (fun _ hs => by
        have hr := lkExprPsetSlotsMem_to_region_tc d0.slots (by omega) hs; rwa [hsl] at hr) hS)
  have hTdLive6 : ∀ mx, td.mem st4 stRaw rt 0#64 envRaw mx →
      td.mem st6 stRaw rt 0#64 envRaw mx := by
    have hRaw46 : ∀ p sz tk, (∀ mR, Frun mR → p ∈ mR) →
        lkDecodeModel.rawLive st4 p sz tk → lkDecodeModel.rawLive st6 p sz tk :=
      fun p sz tk hp hl =>
        hp6.2 p sz tk (Or.inr fun _ hD => mem_of_sep_r hD hp)
          (hp5.2 p sz tk (Or.inr (Or.inr (Or.inr (Or.inr hp)))) hl)
    have hTdOfFrun : ∀ {q : BitVec 64} {mR : Mem 64},
        (∀ mT, td.mem st4 stRaw rt 0#64 envRaw mT → q ∈ mT) → Frun mR → q ∈ mR :=
      fun hq hR => mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR =>
        mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR =>
          mem_of_sep_l hR fun _ hR => mem_of_sep_l hR hq
    have hK46 : (td.c0.es ≠ 0#64 → ∀ mR, Frun mR → td.c0.es ∈ mR) ∧
        (td.c1.es ≠ 0#64 → ∀ mR, Frun mR → td.c1.es ∈ mR) ∧
        (td.c2.es ≠ 0#64 → ∀ mR, Frun mR → td.c2.es ∈ mR) ∧
        (td.c3.es ≠ 0#64 → ∀ mR, Frun mR → td.c3.es ∈ mR) ∧
        (td.c4.es ≠ 0#64 → ∀ mR, Frun mR → td.c4.es ∈ mR) ∧
        (td.s0.es ≠ 0#64 → ∀ mR, Frun mR → td.s0.es ∈ mR) ∧
        (td.s1.es ≠ 0#64 → ∀ mR, Frun mR → td.s1.es ∈ mR) := by
      refine ⟨
        fun h _ hR => hTdOfFrun (fun _ hT => by
          unfold LkDecodeTcStateData.mem at hT
          exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
            mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
              mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
                mem_of_sep_l hT fun _ hT => mem_of_sep_r hT (hMapInM h)) hR,
        fun h _ hR => hTdOfFrun (fun _ hT => by
          unfold LkDecodeTcStateData.mem at hT
          exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
            mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
              mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
                mem_of_sep_r hT (hMapInM h)) hR,
        fun h _ hR => hTdOfFrun (fun _ hT => by
          unfold LkDecodeTcStateData.mem at hT
          exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
            mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
              mem_of_sep_l hT fun _ hT => mem_of_sep_r hT (hMapInM h)) hR,
        fun h _ hR => hTdOfFrun (fun _ hT => by
          unfold LkDecodeTcStateData.mem at hT
          exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
            mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
              mem_of_sep_r hT (hMapInM h)) hR,
        fun h _ hR => hTdOfFrun (fun _ hT => by
          unfold LkDecodeTcStateData.mem at hT
          exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
            mem_of_sep_l hT fun _ hT => mem_of_sep_r hT (hMapInM h)) hR,
        fun h _ hR => hTdOfFrun (fun _ hT => by
          unfold LkDecodeTcStateData.mem at hT
          exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
            mem_of_sep_r hT (hPsetInM h)) hR,
        fun h _ hR => hTdOfFrun (fun _ hT => by
          unfold LkDecodeTcStateData.mem at hT
          exact mem_of_sep_l hT fun _ hT => mem_of_sep_r hT (hPsetInM h)) hR⟩
    exact (lkDecode_td_env_mono_of_raw (st := st4) (st' := st6) (rt := rt) (pool := 0#64)
      (envRaw := envRaw) (stRaw := stRaw) (envData := LkDecodeEnvData.empty) (td := td)
      (Keep := fun p => ∀ mR, Frun mR → p ∈ mR) hRaw46
      ⟨hK46.1, hK46.2.1, hK46.2.2.1, hK46.2.2.2.1, hK46.2.2.2.2.1, hK46.2.2.2.2.2.1,
       hK46.2.2.2.2.2.2, fun h => absurd rfl h⟩).1
  have hEnv'Live6 : ∀ mx, envData'.mem st5 envRaw mx → envData'.mem st6 envRaw mx := fun _ hE => by
    unfold LkDecodeEnvData.mem at hE ⊢
    by_cases hne : envData'.es = 0#64
    · rw [ite_eq_left hne] at hE ⊢; exact hE
    · obtain ⟨_, _, hclt, _, _, htok, hsl, _, _, _, _, _, _⟩ := hEnv5.2.2 hne
      rw [ite_eq_right hne, htok] at hE ⊢
      refine ⟨hE.1, hp6.2 envData'.es _ _ (Or.inr fun _ hD =>
        mem_of_sep_l hD fun _ hD => mem_of_sep_l hD fun _ hD => mem_of_sep_l hD fun _ hm0 => by
          unfold LkDecodeEnvData.mem at hm0; rw [ite_eq_right hne, htok] at hm0
          refine sep_mem_of_left (by fperm hm0.2.2 :
            ((lkEnvSlots envData'.es envData'.slots ⋆
              lkDecodeModel.rawSlack envData'.es (envData'.cap.toNat * 32)
                (allocCap (envData'.cap.toNat * 32))) ⋆
              lkEnvFullMem envRaw envData'.es envData'.cap envData'.len envData'.tombs
                envData'.qi envData'.tl envData'.ver 0#64 envData'.upGen) _) fun _ hS => ?_
          exact lkDecodeRawLive_region_mem_base hm0.2.1 (sep_mono (fun _ hs => by
            have hr := lkEnvSlots_to_region envData'.es envData'.slots (by omega) hs
            rwa [hsl] at hr) hS))
        hE.2.1, hE.2.2⟩
  have hm7r : (lkDecodeModel.inv rt st6
        (bagAdd ex6 (bagAdd envData'.bag (bagAdd ex5 (bagAdd td.bag rest)))) ⋆
      region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap ⋆
      region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆
      region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆
      sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
      td.mem st6 stRaw rt 0#64 envRaw ⋆ envData'.mem st6 envRaw ⋆
      cell (t := i32) outErr oldErr ⋆ F) m7 := by
    have h1 := sep_mono hTdLive6 (by dsimp only [Fdest, Frun] at hm7; fperm hm7)
    have h2 := sep_mono hEnv'Live6 (by fperm h1)
    have h3 := sf_indOps_to_region56 (by fperm h2)
    have h4 := sf_ctx_to_region40
      (by fperm [lkSfCtxMem, sfCtxMem] h3 :
        (sfCtxMem indCtx indSt 0#64 mrd fuel innerErr 0#32 ⋆
          (lkDecodeModel.inv rt st6
            (bagAdd ex6 (bagAdd envData'.bag (bagAdd ex5 (bagAdd td.bag rest)))) ⋆
          region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap ⋆
          lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆
          region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆
          sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
          td.mem st6 stRaw rt 0#64 envRaw ⋆ envData'.mem st6 envRaw ⋆
          cell (t := i32) outErr oldErr ⋆ F)) m7)
    fperm h4
  have hwf6 : LkHeapWf st6.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm7r)).2.2.1
  have hEnv6 : sfSafeEnvInv st6 envRaw envData' :=
    sfSafeEnvInv_preserve hEnv5
      (hp6.mono (fun _ hq => bagAdd_pos_left hq) (fun _ h => False.elim h)) hwf6
  have hOpsNe6 : ∀ q, KeepOuter q → q ≠ indOps :=
    td_env_ne_of_disj_all (td := td) (hooks := 0#64) (mrd := mrd) (fuel := fuel)
      (le := le) (pad := pad) (F := F) (rt := rt) (pool := 0#64) hEnv6
      (R_blk := region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap)
      (fun _ hR => lkDecodeRawLive_region_mem_base hliveOps6 hR) (by fperm hm7r)
  have hCtxNe6 : ∀ q, KeepOuter q → q ≠ indCtx :=
    td_env_ne_of_disj_all (td := td) (hooks := 0#64) (mrd := mrd) (fuel := fuel)
      (le := le) (pad := pad) (F := F) (rt := rt) (pool := 0#64) hEnv6
      (R_blk := region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap)
      (fun _ hR => lkDecodeRawLive_region_mem_base hliveCtx6 hR) (by fperm hm7r)
  have hStNe6 : ∀ q, KeepOuter q → q ≠ indSt :=
    td_env_ne_of_disj_all (td := td) (hooks := 0#64) (mrd := mrd) (fuel := fuel)
      (le := le) (pad := pad) (F := F) (rt := rt) (pool := 0#64) hEnv6
      (R_blk := region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap)
      (fun _ hR => lkDecodeRawLive_region_mem_base hliveSt6 hR) (by fperm hm7r)
  have hTdEnvNeOps := lkDecode_td_env_ne_of_disj hEnv6
    (R_blk := region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap)
    (fun _ hR => lkDecodeRawLive_region_mem_base hliveOps6 hR) (by fperm hm7r)
  have hTdEnvNeCtx := lkDecode_td_env_ne_of_disj hEnv6
    (R_blk := region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap)
    (fun _ hR => lkDecodeRawLive_region_mem_base hliveCtx6 hR) (by fperm hm7r)
  have hTdEnvNeSt := lkDecode_td_env_ne_of_disj hEnv6
    (R_blk := region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap)
    (fun _ hR => lkDecodeRawLive_region_mem_base hliveSt6 hR) (by fperm hm7r)
  -- 7. Free indOps, indCtx, indSt
  refine lkDecodeInv_mheap_free ⟨st6,
    bagAdd ex6 (bagAdd envData'.bag (bagAdd ex5 (bagAdd td.bag rest))),
    56, opsCap,
    region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆
      region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆
      sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
      td.mem st6 stRaw rt 0#64 envRaw ⋆ envData'.mem st6 envRaw ⋆
      cell (t := i32) outErr oldErr ⋆ F,
    hliveOps6, by fperm hm7r, fun st7 m8 hp7 hm8 => ?_⟩
  refine lkDecodeInv_mheap_free ⟨st7,
    bagAdd ex6 (bagAdd envData'.bag (bagAdd ex5 (bagAdd td.bag rest))),
    40, ctxCap,
    region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆
      sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
      td.mem st6 stRaw rt 0#64 envRaw ⋆ envData'.mem st6 envRaw ⋆
      cell (t := i32) outErr oldErr ⋆ F,
    hp7.2 indCtx 40 ctxCap hCtxNeOps hliveCtx6, by fperm hm8, fun st8 m9 hp8 hm9 => ?_⟩
  refine lkDecodeInv_mheap_free ⟨st8,
    bagAdd ex6 (bagAdd envData'.bag (bagAdd ex5 (bagAdd td.bag rest))),
    216, stCap,
    sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
      td.mem st6 stRaw rt 0#64 envRaw ⋆ envData'.mem st6 envRaw ⋆
      cell (t := i32) outErr oldErr ⋆ F,
    hp8.2 indSt 216 stCap hStNeCtx (hp7.2 indSt 216 stCap hStNeOps hliveSt6),
    by fperm hm9, fun st9 m10 hp9 hm10 => ?_⟩
  dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
  refine ⟨oldErr, _, by fperm hm10, fun m11 hm11 => ?_⟩
  have hKeep5 : ∀ q, KeepOuter q →
      (q = indSt ∨ q = indCtx ∨ q = indOps ∨ q = envRaw ∨ ∀ mR, Frun mR → q ∈ mR) := fun q hq => by
    rcases hq with rfl | rfl | rfl | hqF
    · exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hR =>
        mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR =>
          mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR => mem_of_sep_r hR fun _ hC => by
            unfold sfCtxMem at hC
            exact mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
              mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
                mem_of_sep_l hC fun _ hc => cell64_mem_base hc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hR =>
        mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR =>
          mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hT => by
            unfold LkDecodeTcStateData.mem at hT
            exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
              mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
                mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
                  mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
                    mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
                      mem_of_sep_l hT fun _ hc => cell64_mem_base hc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hR =>
        mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR =>
          mem_of_sep_r hR hqF)))
  have hKeep6 : ∀ q, KeepOuter q → (q = indSt ∨ ∀ mD, Fdest mD → q ∈ mD) := fun q hq => by
    rcases hq with rfl | rfl | rfl | hqF
    · exact Or.inr fun _ hD => mem_of_sep_r hD fun _ hR =>
        mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR =>
          mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR => mem_of_sep_r hR fun _ hC => by
            unfold sfCtxMem at hC
            exact mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
              mem_of_sep_l hC fun _ hC => mem_of_sep_l hC fun _ hC =>
                mem_of_sep_l hC fun _ hc => cell64_mem_base hc
    · exact Or.inr fun _ hD => mem_of_sep_r hD fun _ hR =>
        mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR =>
          mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hT => by
            unfold LkDecodeTcStateData.mem at hT
            exact mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
              mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
                mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
                  mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
                    mem_of_sep_l hT fun _ hT => mem_of_sep_l hT fun _ hT =>
                      mem_of_sep_l hT fun _ hc => cell64_mem_base hc
    · exact Or.inr fun _ hD => mem_of_sep_l hD fun _ hD => mem_of_sep_l hD fun _ hD =>
        mem_of_sep_l hD fun _ hE => envMem_base_in hEnv5 hE
    · exact Or.inr fun _ hD => mem_of_sep_r hD fun _ hR =>
        mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR => mem_of_sep_l hR fun _ hR =>
          mem_of_sep_r hR hqF
  have hp69 : LkDecodePreservesOn st6 st9
      (bagAdd ex6 (bagAdd envData'.bag (bagAdd ex5 (bagAdd td.bag rest)))) KeepOuter :=
    (LkDecodePreservesOn.of_preservesRootsExcept hp7 (fun h => hOpsNe6 _ h rfl)).trans
      ((LkDecodePreservesOn.of_preservesRootsExcept hp8 (fun h => hCtxNe6 _ h rfl)).trans
        (LkDecodePreservesOn.of_preservesRootsExcept hp9 (fun h => hStNe6 _ h rfl)))
  have hp09 : LkDecodePreservesOn st st9 rest KeepOuter :=
    (LkDecodePreservesOn.of_preservesRoots
        (hp04.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))).trans
      ((hp5.mono (fun _ hq => bagAdd_pos_right hq) hKeep5).trans
        ((hp6.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
            hKeep6).trans
          (hp69.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
            (bagAdd_pos_right hq)))) fun _ h => h)))
  have hwf9 : LkHeapWf st9.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm11)).2.2.1
  have hEnv9 : sfSafeEnvInv st9 envRaw envData' :=
    sfSafeEnvInv_preserve hEnv6
      (hp69.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) (fun _ h => False.elim h)) hwf9
  have hTc9 : sfSafeTcInv st9 stRaw envRaw td :=
    sfSafeTcInv_preserve hTc
      ((LkDecodePreservesOn.of_preservesRoots (hp04.mono fun _ hq => bagAdd_pos_left hq)).trans
        ((hp5.mono (fun _ hq => bagAdd_pos_left hq) (fun _ h => False.elim h)).trans
          ((hp6.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
              (fun _ h => False.elim h)).trans
            (hp69.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
              (bagAdd_pos_left hq)))) (fun _ h => False.elim h)))))
  have hRaw69 : ∀ p sz tk, (p ≠ indOps ∧ p ≠ indCtx ∧ p ≠ indSt) →
      lkDecodeModel.rawLive st6 p sz tk → lkDecodeModel.rawLive st9 p sz tk :=
    fun p sz tk ⟨h1, h2, h3⟩ hl => hp9.2 p sz tk h3 (hp8.2 p sz tk h2 (hp7.2 p sz tk h1 hl))
  have ⟨hTd9, hEnvM9⟩ := lkDecode_td_env_mono_of_raw (st := st6) (st' := st9) (rt := rt)
    (pool := 0#64) (envRaw := envRaw) (stRaw := stRaw) (envData := envData') (td := td)
    (Keep := fun p => p ≠ indOps ∧ p ≠ indCtx ∧ p ≠ indSt) hRaw69
    ⟨fun h => ⟨hTdEnvNeOps.1 h, hTdEnvNeCtx.1 h, hTdEnvNeSt.1 h⟩,
     fun h => ⟨hTdEnvNeOps.2.1 h, hTdEnvNeCtx.2.1 h, hTdEnvNeSt.2.1 h⟩,
     fun h => ⟨hTdEnvNeOps.2.2.1 h, hTdEnvNeCtx.2.2.1 h, hTdEnvNeSt.2.2.1 h⟩,
     fun h => ⟨hTdEnvNeOps.2.2.2.1 h, hTdEnvNeCtx.2.2.2.1 h, hTdEnvNeSt.2.2.2.1 h⟩,
     fun h => ⟨hTdEnvNeOps.2.2.2.2.1 h, hTdEnvNeCtx.2.2.2.2.1 h, hTdEnvNeSt.2.2.2.2.1 h⟩,
     fun h => ⟨hTdEnvNeOps.2.2.2.2.2.1 h, hTdEnvNeCtx.2.2.2.2.2.1 h, hTdEnvNeSt.2.2.2.2.2.1 h⟩,
     fun h => ⟨hTdEnvNeOps.2.2.2.2.2.2.1 h, hTdEnvNeCtx.2.2.2.2.2.2.1 h,
       hTdEnvNeSt.2.2.2.2.2.2.1 h⟩,
     fun h => ⟨hTdEnvNeOps.2.2.2.2.2.2.2 h, hTdEnvNeCtx.2.2.2.2.2.2.2 h,
       hTdEnvNeSt.2.2.2.2.2.2.2 h⟩⟩
  have h1 := sep_mono hTd9 (by fperm hm11)
  have h2 := sep_mono hEnvM9 (by fperm h1)
  have hBagFin : bagAdd ex6 (bagAdd envData'.bag (bagAdd ex5 (bagAdd td.bag rest))) =
      bagAdd (bagAdd ex6 ex5) (bagAdd td.bag (bagAdd envData'.bag rest)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBagFin] at h2
  exact hQ (lkSfResolveIndErr irc innerErr) st9 (bagAdd ex6 ex5) envData' m11
    hp09 hEnv9 hTc9 (by fperm h2)

/-- **`lk_sf_ad_add_inductive` Total-Safety Step:** discharges `lkSfAdAddInductiveSpec` over
`lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv`, covering ALL 4 OOM rollback paths,
`lkTcStateInitExt_decode_witness_rich`, `core.hAddIndSafe`, `lkTcStateDestroyExt_decode_any`,
3x `c0MheapFreeSpec`, and `lkSfResolveIndErr`! -/
theorem sfSafeTc_adAddInductive_step {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState}
    {rt envRaw stRaw ctxRaw mrd fuel decl outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lps : List LkName} {nP : Nat} {tys : List LkInductiveType}
    {isU : Bool} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (iAddrs : SfIndCbAddrs ro)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : outErr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hDecl : ∀ st', lkDecodeModel.PreservesRoots st st' rest →
      LiveDeclIn st'.1 decl (.inductDecl lps nP tys isU))
    (hDeclR : 0 < rest decl)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
           cell (t := i32) outErr oldErr ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesOn st st' rest
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData' → sfSafeTcInv st' stRaw envRaw td →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td.bag (bagAdd envData'.bag rest))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td.mem st' stRaw rt 0#64 envRaw ⋆ envData'.mem st' envRaw ⋆
       cell (t := i32) outErr rc ⋆ F) m' →
      Q (rc, ()) m') :
    lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec core.S_envAddInd)
      (ctxRaw, rt, 0#64, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False) := by
  unfold lkSfAdAddInductiveSpec; dsimp only
  rw [ite_eq_right (not_or.mpr ⟨hCtxNe, not_or.mpr ⟨hrtNe, hEnv.1⟩⟩)]
  let KeepOuter := fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF
  let Fbase := sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ td.mem st stRaw rt 0#64 envRaw ⋆
    envData.mem st envRaw ⋆ cell (t := i32) outErr oldErr ⋆ F
  -- Helper to free a single block and exit with OOM (15#32):
  have oomExit : ∀ {stX : DecodeSt} {exX : Bag} {mX : Mem 64},
      LkDecodePreservesOn st stX (bagAdd td.bag (bagAdd envData.bag rest)) KeepOuter →
      (∀ p sz tk,
        (∀ mB, (td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ emp) mB → p ∈ mB) →
        lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive stX p sz tk) →
      (lkDecodeModel.inv rt stX (bagAdd exX (bagAdd td.bag (bagAdd envData.bag rest))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
       cell (t := i32) outErr oldErr ⋆ F) mX →
      sfWriteOptU32 outErr 15#32 mX fun mY => Q (15#32, ()) mY :=
    fun {stX exX mX} hpX hRawX hmX => by
    dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
    refine ⟨oldErr, _, by fperm hmX, fun mY hmY => ?_⟩
    have hwfX : LkHeapWf stX.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hmY)).2.2.1
    have hEnvX : sfSafeEnvInv stX envRaw envData :=
      sfSafeEnvInv_preserve hEnv (hpX.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
        (fun _ h => False.elim h)) hwfX
    have hTcX : sfSafeTcInv stX stRaw envRaw td :=
      sfSafeTcInv_preserve hTc (hpX.mono (fun _ hq => bagAdd_pos_left hq) (fun _ h => False.elim h))
    have ⟨hTdM, hEnvM⟩ := lkDecode_td_env_mono_of_raw (st := st) (st' := stX) (rt := rt)
      (pool := 0#64) (envRaw := envRaw) (stRaw := stRaw) (envData := envData) (td := td)
      (Keep := fun p =>
        ∀ mB, (td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ emp) mB → p ∈ mB)
      hRawX (td_env_mem_in_F hEnv)
    have h1 := sep_mono hTdM (by fperm hmY)
    have h2 := sep_mono hEnvM (by fperm h1)
    exact hQ 15#32 stX exX envData mY
      (hpX.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) fun _ h => h)
      hEnvX hTcX (by fperm h2)
  -- 1. malloc indSt (216 B)
  refine lkDecodeInv_mheap_malloc (sz := 216#64)
    ⟨by decide, st, bagAdd td.bag (bagAdd envData.bag rest), Fbase, by dsimp only [Fbase]; fperm hm,
     fun stO m1 hpO hm1 => by
       dsimp only; rw [ite_eq_left rfl]
       exact oomExit (exX := bagEmpty) (LkDecodePreservesOn.of_preservesRoots hpO)
         (fun p sz tk _ hl => hpO.2 p sz tk hl)
         (by rw [bagAdd_empty_left]; dsimp only [Fbase] at hm1; fperm hm1),
     fun indSt st1 stCap m1 hindStNe hp1 hliveSt1 _ hm1 => ?_⟩
  dsimp only; rw [ite_eq_right hindStNe]
  have hm1c : (lkDecodeModel.inv rt st1 (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
      region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆ Fbase) m1 := hm1
  have hStNeKeep : ∀ q, KeepOuter q → q ≠ indSt :=
    td_env_ne_of_disj_all (td := td) (hooks := 0#64) (mrd := mrd) (fuel := fuel)
      (le := le) (pad := pad) (F := F) (rt := rt) (pool := 0#64) hEnv
      (R_blk := region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap)
      (fun _ hR => lkDecodeRawLive_region_mem_base hliveSt1 hR)
      (by dsimp only [Fbase] at hm1c; fperm hm1c)
  have hStNeMem : ∀ p,
      (∀ mB, (td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ emp) mB → p ∈ mB) →
      p ≠ indSt := fun p hp => by
    symm; exact sep_disjoint_mem_ne (by dsimp only [Fbase] at hm1c; fperm hm1c :
      ((region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap) ⋆
       ((td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ emp) ⋆ _)) m1)
      (fun _ hR => lkDecodeRawLive_region_mem_base hliveSt1 hR) (fun _ hQ => sep_mem_of_left hQ hp)
  -- 2. malloc indCtx (40 B)
  refine lkDecodeInv_mheap_malloc (sz := 40#64)
    ⟨by decide, st1, bagAdd td.bag (bagAdd envData.bag rest),
     region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆ Fbase, by fperm hm1c,
     fun stO m2 hpO hm2 => by
       dsimp only; rw [ite_eq_left rfl]
       refine lkDecodeInv_mheap_free ⟨stO, bagAdd td.bag (bagAdd envData.bag rest), 216, stCap,
         Fbase, hpO.2 indSt 216 stCap hliveSt1, by fperm hm2, fun st2 m3 hp2 hm3 => ?_⟩
       exact oomExit (exX := bagEmpty)
         ((LkDecodePreservesOn.of_preservesRoots (hp1.trans hpO)).trans
           (LkDecodePreservesOn.of_preservesRootsExcept hp2 (fun h => hStNeKeep _ h rfl)))
         (fun p sz tk hp hl => hp2.2 p sz tk (hStNeMem p hp) (hpO.2 p sz tk (hp1.2 p sz tk hl)))
         (by rw [bagAdd_empty_left]; dsimp only [Fbase] at hm3; fperm hm3),
     fun indCtx st2 ctxCap m2 hindCtxNe hp2 hliveCtx2 _ hm2 => ?_⟩
  dsimp only; rw [ite_eq_right hindCtxNe]
  have hm2c : (lkDecodeModel.inv rt st2 (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
      region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆
      (region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆ Fbase)) m2 := hm2
  have hliveSt2 : lkDecodeModel.rawLive st2 indSt 216 stCap := hp2.2 indSt 216 stCap hliveSt1
  have hCtxNeKeep : ∀ q, KeepOuter q → q ≠ indCtx :=
    td_env_ne_of_disj_all (td := td) (hooks := 0#64) (mrd := mrd) (fuel := fuel)
      (le := le) (pad := pad) (F := F) (rt := rt) (pool := 0#64) hEnv
      (R_blk := region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap)
      (fun _ hR => lkDecodeRawLive_region_mem_base hliveCtx2 hR)
      (by dsimp only [Fbase] at hm2c; fperm hm2c)
  have hCtxNeMem : ∀ p,
      (∀ mB, (td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ emp) mB → p ∈ mB) →
      p ≠ indCtx := fun p hp => by
    symm; exact sep_disjoint_mem_ne (by dsimp only [Fbase] at hm2c; fperm hm2c :
      ((region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap) ⋆
       ((td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ emp) ⋆ _)) m2)
      (fun _ hR => lkDecodeRawLive_region_mem_base hliveCtx2 hR) (fun _ hQ => sep_mem_of_left hQ hp)
  have hStNeCtx : indSt ≠ indCtx := sep_disjoint_mem_ne (by fperm hm2c :
    ((region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap) ⋆
     ((region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap) ⋆ _)) m2)
    (fun _ hR => lkDecodeRawLive_region_mem_base hliveSt2 hR)
    (fun _ hQ => sep_mem_of_left hQ fun _ hR => lkDecodeRawLive_region_mem_base hliveCtx2 hR)
  -- 3. malloc indOps (56 B)
  refine lkDecodeInv_mheap_malloc (sz := 56#64)
    ⟨by decide, st2, bagAdd td.bag (bagAdd envData.bag rest),
     region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆
       region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆ Fbase, by fperm hm2c,
     fun stO m3 hpO hm3 => by
       dsimp only; rw [ite_eq_left rfl]
       refine lkDecodeInv_mheap_free ⟨stO, bagAdd td.bag (bagAdd envData.bag rest), 40, ctxCap,
         region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆ Fbase,
         hpO.2 indCtx 40 ctxCap hliveCtx2,
         by fperm hm3, fun st3 m4 hp3 hm4 => ?_⟩
       refine lkDecodeInv_mheap_free ⟨st3, bagAdd td.bag (bagAdd envData.bag rest), 216, stCap,
         Fbase, hp3.2 indSt 216 stCap hStNeCtx (hpO.2 indSt 216 stCap hliveSt2),
         by fperm hm4, fun st4 m5 hp4 hm5 => ?_⟩
       exact oomExit (exX := bagEmpty)
         ((LkDecodePreservesOn.of_preservesRoots (hp1.trans (hp2.trans hpO))).trans
           ((LkDecodePreservesOn.of_preservesRootsExcept hp3 (fun h => hCtxNeKeep _ h rfl)).trans
             (LkDecodePreservesOn.of_preservesRootsExcept hp4 (fun h => hStNeKeep _ h rfl))))
         (fun p sz tk hp hl =>
           hp4.2 p sz tk (hStNeMem p hp) (hp3.2 p sz tk (hCtxNeMem p hp)
             (hpO.2 p sz tk (hp2.2 p sz tk (hp1.2 p sz tk hl)))))
         (by rw [bagAdd_empty_left]; dsimp only [Fbase] at hm5; fperm hm5),
     fun indOps st3 opsCap m3 hindOpsNe hp3 hliveOps3 _ hm3 => ?_⟩
  dsimp only; rw [ite_eq_right hindOpsNe]
  have hm3c : (lkDecodeModel.inv rt st3 (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
      region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap ⋆
      (region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆
       region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆ Fbase)) m3 := hm3
  have hp03 : lkDecodeModel.PreservesRoots st st3 (bagAdd td.bag (bagAdd envData.bag rest)) :=
    hp1.trans (hp2.trans hp3)
  have hliveSt3 : lkDecodeModel.rawLive st3 indSt 216 stCap := hp3.2 indSt 216 stCap hliveSt2
  have hliveCtx3 : lkDecodeModel.rawLive st3 indCtx 40 ctxCap := hp3.2 indCtx 40 ctxCap hliveCtx2
  have hOpsNeKeep : ∀ q, KeepOuter q → q ≠ indOps :=
    td_env_ne_of_disj_all (td := td) (hooks := 0#64) (mrd := mrd) (fuel := fuel)
      (le := le) (pad := pad) (F := F) (rt := rt) (pool := 0#64) hEnv
      (R_blk := region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap)
      (fun _ hR => lkDecodeRawLive_region_mem_base hliveOps3 hR)
      (by dsimp only [Fbase] at hm3c; fperm hm3c)
  have hOpsNeMem : ∀ p,
      (∀ mB, (td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ emp) mB → p ∈ mB) →
      p ≠ indOps := fun p hp => by
    symm; exact sep_disjoint_mem_ne (by dsimp only [Fbase] at hm3c; fperm hm3c :
      ((region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap) ⋆
       ((td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ emp) ⋆ _)) m3)
      (fun _ hR => lkDecodeRawLive_region_mem_base hliveOps3 hR) (fun _ hQ => sep_mem_of_left hQ hp)
  have hCtxNeOps : indCtx ≠ indOps := sep_disjoint_mem_ne (by fperm hm3c :
    ((region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap) ⋆
     ((region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap) ⋆ _)) m3)
    (fun _ hR => lkDecodeRawLive_region_mem_base hliveCtx3 hR)
    (fun _ hQ => sep_mem_of_left hQ fun _ hR => lkDecodeRawLive_region_mem_base hliveOps3 hR)
  have hStNeOps : indSt ≠ indOps := sep_disjoint_mem_ne (by fperm hm3c :
    ((region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap) ⋆
     ((region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap) ⋆ _)) m3)
    (fun _ hR => lkDecodeRawLive_region_mem_base hliveSt3 hR)
    (fun _ hQ => sep_mem_of_left hQ fun _ hR => lkDecodeRawLive_region_mem_base hliveOps3 hR)
  -- 4. lk_tc_state_init(indSt, rt, pool, envRaw)
  have hEnvSplit3 : ∃ Renv,
      (lkDecodeModel.inv rt st3 (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       region indSt 216 ⋆ cell64 (envRaw + 40#64) envData.ver ⋆ Renv) m3 ∧
      ∀ mX, (cell64 (envRaw + 40#64) envData.ver ⋆ Renv) mX →
        (lkDecodeModel.rawSlack indSt 216 stCap ⋆
         region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap ⋆
         region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆ Fbase) mX := by
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp (by dsimp only [Fbase] at hm3c; fperm hm3c :
      (envData.mem st envRaw ⋆ (lkDecodeModel.inv rt st3 (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
        region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆
        region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap ⋆
        region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆
        sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ td.mem st stRaw rt 0#64 envRaw ⋆
        cell (t := i32) outErr oldErr ⋆ F)) m3)
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : envData.es = 0#64
    · rw [ite_eq_left hes] at hEm
      rcases hEm with ⟨h1, h2, h3⟩
      unfold lkEnvFullMem lkEnvStructMem at h3
      refine ⟨(cell64 envRaw 0#64 ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
          cell64 (envRaw + 16#64) envData.len ⋆ cell64 (envRaw + 24#64) envData.tombs ⋆
          cell (t := i32) (envRaw + 32#64) envData.qi ⋆
          cell (t := i32) (envRaw + 36#64) envData.tl ⋆
          cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) envData.upGen) ⋆
          lkDecodeModel.rawSlack indSt 216 stCap ⋆
          region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap ⋆
          region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆
          sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ td.mem st stRaw rt 0#64 envRaw ⋆
          cell (t := i32) outErr oldErr ⋆ F,
        by have t := sep_iff.mpr ⟨mE, mR, hu, hd, h3, hRm⟩; fperm t,
        fun mX hmX => by
          have hE0 : ∀ my, (cell64 (envRaw + 40#64) envData.ver ⋆
              (cell64 envRaw 0#64 ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
               cell64 (envRaw + 16#64) envData.len ⋆ cell64 (envRaw + 24#64) envData.tombs ⋆
               cell (t := i32) (envRaw + 32#64) envData.qi ⋆
          cell (t := i32) (envRaw + 36#64) envData.tl ⋆
               cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) envData.upGen)) my →
              envData.mem st envRaw my := fun _ hy => by
            unfold LkDecodeEnvData.mem; rw [ite_eq_left hes]
            refine ⟨h1, h2, ?_⟩; unfold lkEnvFullMem lkEnvStructMem; fperm hy
          have h0 := sep_mono hE0 (by fperm hmX)
          dsimp only [Fbase]; fperm h0⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
      rcases hEm with ⟨h1, h2, h3⟩
      unfold lkEnvFullMem lkEnvStructMem at h3
      refine ⟨((cell64 envRaw envData.es ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
          cell64 (envRaw + 16#64) envData.len ⋆ cell64 (envRaw + 24#64) envData.tombs ⋆
          cell (t := i32) (envRaw + 32#64) envData.qi ⋆
          cell (t := i32) (envRaw + 36#64) envData.tl ⋆
          cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) envData.upGen) ⋆
          lkEnvSlots envData.es envData.slots ⋆
          lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
            (allocCap (envData.cap.toNat * 32))) ⋆
          lkDecodeModel.rawSlack indSt 216 stCap ⋆
          region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap ⋆
          region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆
          sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ td.mem st stRaw rt 0#64 envRaw ⋆
          cell (t := i32) outErr oldErr ⋆ F,
        by have t := sep_iff.mpr ⟨mE, mR, hu, hd, h3, hRm⟩; fperm t,
        fun mX hmX => by
          have hE0 : ∀ my, (cell64 (envRaw + 40#64) envData.ver ⋆
              ((cell64 envRaw envData.es ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
                cell64 (envRaw + 16#64) envData.len ⋆ cell64 (envRaw + 24#64) envData.tombs ⋆
                cell (t := i32) (envRaw + 32#64) envData.qi ⋆
          cell (t := i32) (envRaw + 36#64) envData.tl ⋆
                cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) envData.upGen) ⋆
                lkEnvSlots envData.es envData.slots ⋆
                lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
                  (allocCap (envData.cap.toNat * 32)))) my →
              envData.mem st envRaw my := fun _ hy => by
            unfold LkDecodeEnvData.mem; rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1]
            refine ⟨h1, h2, ?_⟩; unfold lkEnvFullMem lkEnvStructMem; fperm hy
          have h0 := sep_mono hE0 (by fperm hmX)
          dsimp only [Fbase]; fperm h0⟩
  obtain ⟨Renv, hRenvM, hRenvBack⟩ := hEnvSplit3
  dsimp only [lkCps]
  refine lkTcStateInitExt_decode_witness_rich
    (F := cell64 (envRaw + 40#64) envData.ver ⋆ Renv)
    (Or.inr ⟨Renv, rfl⟩)
    (by fperm hRenvM : (lkDecodeModel.inv rt st3 (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
      region indSt 216 ⋆ (cell64 (envRaw + 40#64) envData.ver ⋆ Renv)) m3)
    (fun st4 ex4 m4 hp4 hm4 => by
      dsimp only; rw [ite_eq_left rfl]
      have hm4b : (lkDecodeModel.inv rt st4 (bagAdd ex4 (bagAdd td.bag (bagAdd envData.bag rest))) ⋆
          region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆
          region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap ⋆
          region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆ Fbase) m4 := by
        have h0 := sep_mono hRenvBack (by fperm hm4); fperm h0
      refine lkDecodeInv_mheap_free ⟨st4, bagAdd ex4 (bagAdd td.bag (bagAdd envData.bag rest)),
        56, opsCap, region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap ⋆
          region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆ Fbase,
        hp4.2 indOps 56 opsCap hliveOps3, by fperm hm4b, fun st5 m5 hp5 hm5 => ?_⟩
      refine lkDecodeInv_mheap_free ⟨st5, bagAdd ex4 (bagAdd td.bag (bagAdd envData.bag rest)),
        40, ctxCap, region indSt 216 ⋆ lkDecodeModel.rawSlack indSt 216 stCap ⋆ Fbase,
        hp5.2 indCtx 40 ctxCap hCtxNeOps (hp4.2 indCtx 40 ctxCap hliveCtx3),
        by fperm hm5, fun st6 m6 hp6 hm6 => ?_⟩
      refine lkDecodeInv_mheap_free ⟨st6, bagAdd ex4 (bagAdd td.bag (bagAdd envData.bag rest)),
        216, stCap, Fbase,
        hp6.2 indSt 216 stCap hStNeCtx
          (hp5.2 indSt 216 stCap hStNeOps (hp4.2 indSt 216 stCap hliveSt3)),
        by fperm hm6, fun st7 m7 hp7 hm7 => ?_⟩
      exact oomExit (exX := ex4)
        ((LkDecodePreservesOn.of_preservesRoots (hp03.trans hp4)).trans
          ((LkDecodePreservesOn.of_preservesRootsExcept
              (hp5.mono fun _ hq => bagAdd_pos_right hq) (fun h => hOpsNeKeep _ h rfl)).trans
            ((LkDecodePreservesOn.of_preservesRootsExcept
                (hp6.mono fun _ hq => bagAdd_pos_right hq) (fun h => hCtxNeKeep _ h rfl)).trans
              (LkDecodePreservesOn.of_preservesRootsExcept
                (hp7.mono fun _ hq => bagAdd_pos_right hq) (fun h => hStNeKeep _ h rfl)))))
        (fun p sz tk hp hl =>
          hp7.2 p sz tk (hStNeMem p hp) (hp6.2 p sz tk (hCtxNeMem p hp)
            (hp5.2 p sz tk (hOpsNeMem p hp) (hp4.2 p sz tk (hp03.2 p sz tk hl)))))
        (by dsimp only [Fbase] at hm7; fperm hm7))
    (fun nm st4 m4 hp4 hdenNm hm4 => ?_)
  dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  -- 5. lk_sf_ad_add_inductive_run
  have hp04 : lkDecodeModel.PreservesRoots st st4 (bagAdd td.bag (bagAdd envData.bag rest)) :=
    hp03.trans hp4
  let indTd0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw envData.ver)
  have hIndTdSafe : sfSafeTcInv st4 indSt envRaw indTd0 :=
    sfSafeTcInv_init st4 indSt envRaw nm hindStNe hEnv.1 hdenNm
  have hwf4 : LkHeapWf st4.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm4)).2.2.1
  have hEnv4 : sfSafeEnvInv st4 envRaw envData :=
    sfSafeEnvInv_preserve hEnv
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
        (hp04.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))) hwf4
  have hm4b : (lkDecodeModel.inv rt st4
        (bagAdd indTd0.bag (bagAdd envData.bag (bagAdd td.bag rest))) ⋆
      indTd0.mem st4 indSt rt 0#64 envRaw ⋆ envData.mem st4 envRaw ⋆
      td.mem st4 stRaw rt 0#64 envRaw ⋆
      sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆ cell (t := i32) outErr oldErr ⋆ F ⋆
      lkDecodeModel.rawSlack indSt 216 stCap ⋆
      region indOps 56 ⋆ lkDecodeModel.rawSlack indOps 56 opsCap ⋆
      region indCtx 40 ⋆ lkDecodeModel.rawSlack indCtx 40 ctxCap) m4 := by
    have h0 := sep_mono hRenvBack (by fperm hm4)
    have ⟨hTd04, hEnv04⟩ := lkDecode_td_env_mono_of_raw (st := st) (st' := st4) (rt := rt)
      (pool := 0#64) (envRaw := envRaw) (stRaw := stRaw) (envData := envData) (td := td)
      (Keep := fun _ => True) (fun p sz tk _ hl => hp04.2 p sz tk hl)
      ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial,
       fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
    have h1 := sep_mono hTd04 (by dsimp only [Fbase] at h0; fperm h0)
    have h2 := sep_mono hEnv04 (by fperm h1)
    have h3 := sep_mono (fun _ h => LkDecodeTcStateData.init_mem st4 h) (by fperm h2)
    have hb : bagAdd (bagSingle nm) (bagAdd td.bag (bagAdd envData.bag rest)) =
        bagAdd indTd0.bag (bagAdd envData.bag (bagAdd td.bag rest)) := by
      dsimp only [indTd0]; rw [LkDecodeTcStateData.init_bag]; funext q; dsimp only [bagAdd]; omega
    rw [hb] at h3; fperm h3
  exact sfSafeTc_adAddInductive_run_teardown core iAddrs hrtNe hOutNe hindCtxNe hindOpsNe
    hCtxNeOps hStNeOps hStNeCtx hp04 hEnv4 hTc hIndTdSafe
    (hDecl st4 (hp04.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))) hDeclR
    (hp4.2 indSt 216 stCap hliveSt3) (hp4.2 indCtx 40 ctxCap hliveCtx3)
    (hp4.2 indOps 56 opsCap hliveOps3) hm4b hQ

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfSafeTc_adCheck_step
#assert_std3 sfSafeTc_adEnsureSort_step
#assert_std3 sfSafeTc_adIsProp_step
#assert_std3 sfSafeTc_adIsDefEq_step
#assert_std3 sfSafeTc_adAddInductive_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTcAd
