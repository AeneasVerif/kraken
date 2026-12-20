/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total No-UB Safety of All `4` Mode-V & NativeBin Gates (`SingleFile/UnivModeVTotalSafeGates`)

100% arch-free (`0` ISA imports `#eval`, `set_option framecalc.check true`, `XPost := False`,
`<= std3`, `100%` `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` heartbeats).
Wave-E5 (`hSafe-B` Round-2 `[P1-1]`) gate total-safety shard:
1. **Gate 1 (`lkRoRecognizeWpTrigger_decode_total_safe`):** discharges `lkRoRecognizeWpTriggerSpec`
   over `lkDecodeModel.inv` + `ModeVBlobDen`, extracting `RoNat`/`RoExpr` + `roExprNamesDepthOk`.
2. **Gate 2 (`lkSfVerifyEnvPinned_decode_total_safe`):** discharges `lkSfVerifyEnvPinnedRealSpec`
   over `lkDecodeModel.inv` + `sfSafeEnvInv` + `univPinArrayMem`, preserving `sfSafeEnvInv` & `bag`.
3. **Gate 3 (`lkSfCheckExprStd3_decode_total_safe`):** discharges real `lkSfCheckExprStd3RoSpec`
   across every branch (O(1) shortcut, `malloc(13408)`, scan, seed, bounded 3-color DFS, `free`).
4. **Gate 4 (`lkSfNbRecognizeTrigger_decode_total_safe`):** defines `SfNativeBinTableRo` & the `5`
   `lkSfNb*RealSpec` abbrevs, discharging `lkSfNbRecognizeTriggerRealSpec` with budget & depth.
5. **Unified Disjoint-Hooks Callback Contract (`SfModeVAccelCbTotalSafe`):** shared contract over
   `lkDecodeModel.inv` + `lkWhnfCtxMem` + `sfSafeEnvInv` + disjoint `HookBodyInv`, inhabited by BOTH
   `lk_sf_mode_v_cb` and `lk_sf_native_bin_cb`, consumed by `lkTcAccelDispatch_modeV_total_safe`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.NatBytesCore
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsMpzBridge
open Core.Spec Core.Expr Core.ExprMap Core.ProofsNameLevelCtors
open Env.Spec Env.ProofsEnv Env.ProofsUpstreamBase Env.Std3CleanCacheWp
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.EngineWpState
open TypeChecker.LiveAccelWp
open Accel.CoreVM Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.Dispatch
open Accel.Hook.Spec Accel.Hook.Cert Accel.Hook.ProofGateSpec
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert
open Decode Kernel Wp Wp2 WpDecode FullWpPlain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen UnivCanonAxiomsWpBase UnivCanonAxiomsWp
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll
open UnivModeVTotalSafeBase UnivModeVTotalSafeRo
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVTotalSafeGates leaked arch imports: {arch.toList}"

private theorem g4_roCell64_det {m : Mem 64} {a h1 h2 : BitVec 64}
    (c1 : RoCell64 m a h1) (c2 : RoCell64 m a h2) : h1 = h2 := by
  rcases c1 with ⟨_, hm1⟩; rcases c2 with ⟨_, hm2⟩
  have hl1 := loadVal_cell64 hm1; have hl2 := loadVal_cell64 hm2
  rw [hl1] at hl2; exact Option.some.inj hl2

private def g4_roExprTag : RoExprVal → BitVec 32
  | .bvar _ _ => 0#32 | .fvar _ _ => 1#32 | .mvar _ _ => 2#32 | .sort _ _ => 3#32
  | .const _ _ _ => 4#32 | .app _ _ _ => 5#32 | .lam _ _ _ _ _ => 6#32
  | .forallE _ _ _ _ _ => 7#32 | .letE _ _ _ _ _ _ => 8#32 | .lit _ _ => 9#32
  | .mdata _ _ => 10#32 | .proj _ _ _ _ => 11#32

private theorem g4_roExpr_hdrTag {m : Mem 64} {p hdr : BitVec 64} {ex : RoExprVal}
    (hE : RoExpr m p ex) (hC : RoCell64 m p hdr) : hdrTag hdr = g4_roExprTag ex := by
  have hd : ∀ {t n d}, RoExprHdr m p t n d → hdrTag hdr = t :=
    fun ⟨_, _, _, ht, _, hc, _⟩ => by rw [g4_roCell64_det hC hc, ht]
  cases ex <;> first
    | (rcases hE with ⟨_, h, _⟩; exact hd h)
    | (rcases hE with ⟨_, _, h, _⟩; exact hd h)
    | (rcases hE with ⟨_, _, _, h, _⟩; exact hd h)
    | (rcases hE with ⟨_, _, _, _, h, _⟩; exact hd h)

private theorem g4_array64_set_cell_eq {a : BitVec 64} {vs : List (BitVec 64)} {k : Nat}
    (hk : k < vs.length) :
    ∃ Rest : Mem 64 → Prop,
      array64 a vs = (cell64 (a + BitVec.ofNat 64 (k * 8)) (vs[k]'hk) ⋆ Rest) ∧
      ∀ vNew : BitVec 64,
        array64 a (vs.set k vNew) = (cell64 (a + BitVec.ofNat 64 (k * 8)) vNew ⋆ Rest) := by
  induction vs generalizing a k with
  | nil => simp at hk
  | cons v vt ih =>
    cases k with
    | zero =>
      refine ⟨array64 (a + 8#64) vt, ?_, fun vNew => ?_⟩
      · funext m; show (cell64 a v ⋆ array64 (a + 8#64) vt) m = _
        rw [show BitVec.ofNat 64 (0 * 8) = 0#64 from rfl, BitVec.add_zero]; rfl
      · funext m; simp only [List.set_cons_zero]
        show (cell64 a vNew ⋆ array64 (a + 8#64) vt) m = _
        rw [show BitVec.ofNat 64 (0 * 8) = 0#64 from rfl, BitVec.add_zero]
    | succ j =>
      obtain ⟨Rest, heq1, heq2⟩ := ih (a := a + 8#64) (k := j) (by simpa using hk)
      have ha : a + 8#64 + BitVec.ofNat 64 (j * 8) = a + BitVec.ofNat 64 ((j + 1) * 8) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (j + 1) * 8 = 8 + j * 8 by omega, BitVec.ofNat_add]
      have h8 : (a + 8 : BitVec 64) = a + 8#64 := rfl
      refine ⟨cell64 a v ⋆ Rest, ?_, fun vNew => ?_⟩
      · funext m; apply propext; unfold array64; rw [h8, heq1, ha]
        exact ⟨fun h => by fperm h, fun h => by fperm h⟩
      · funext m; apply propext; simp only [List.set_cons_succ]; unfold array64; rw [h8, heq2, ha]
        exact ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem g4_array64_get_cell {a : BitVec 64} {vs : List (BitVec 64)} {k : Nat}
    (hk : k < vs.length) {F : Mem 64 → Prop} {m : Mem 64} (hm : (array64 a vs ⋆ F) m) :
    ∃ R, (cell64 (a + BitVec.ofNat 64 (k * 8)) (vs[k]'hk) ⋆ R) m := by
  obtain ⟨Rest, heq, _⟩ := g4_array64_set_cell_eq (a := a) hk
  rw [heq] at hm; exact ⟨Rest ⋆ F, by fperm hm⟩

private theorem g4_region_split {a : BitVec 64} {n₁ n₂ : Nat} (h : n₁ + n₂ ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (region a (n₁ + n₂) ⋆ F) m) :
    (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ F) m := by
  rw [region_split h] at hm; fperm hm

private theorem g4_region_merge {a : BitVec 64} {n₁ n₂ : Nat} (h : n₁ + n₂ ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ F) m) :
    (region a (n₁ + n₂) ⋆ F) m := by
  rw [region_split h]; fperm hm

private theorem g4_region_split_u64s {base : BitVec 64} {n : Nat} (hfit : n * 8 ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (region base (n * 8) ⋆ F) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 base ws ⋆ F) m := by
  induction n generalizing base F with
  | zero => exact ⟨[], rfl, by simp only [Nat.zero_mul, region_zero, array64] at hm ⊢; exact hm⟩
  | succ k ih =>
    have hsp := g4_region_split (a := base) (n₁ := 8) (n₂ := k * 8) (by omega)
      (by rwa [show 8 + k * 8 = (k + 1) * 8 by omega])
    obtain ⟨m1, m2, hu, hd, hr1, hr2⟩ := sep_iff.mp (by fperm hsp :
      (region base 8 ⋆ (region (base + 8#64) (k * 8) ⋆ F)) m)
    obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 8) hr1
    have hcell : (cell64 base v0 ⋆ (region (base + 8#64) (k * 8) ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hv0, hr2⟩
    obtain ⟨ws, hlen, hmw⟩ := ih (base := base + 8#64) (by omega) (F := cell64 base v0 ⋆ F)
      (by fperm hcell)
    exact ⟨v0 :: ws, by simp [hlen], by unfold array64; fperm hmw⟩

private theorem g4_array64_to_region {a : BitVec 64} {vs : List (BitVec 64)}
    (hfit : vs.length * 8 ≤ 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 a vs ⋆ F) m) : (region a (vs.length * 8) ⋆ F) m := by
  induction vs generalizing a F with
  | nil => unfold array64 at hm; simp only [List.length_nil, Nat.zero_mul, region_zero]; exact hm
  | cons v vt ih =>
    unfold array64 at hm
    have htl := ih (a := a + 8#64) (by simp only [List.length_cons] at hfit; omega)
      (F := cell64 a v ⋆ F) (by fperm hm)
    have hhd : (region a 8 ⋆ (region (a + 8#64) (vt.length * 8) ⋆ F)) m :=
      sep_mono (P := cell64 a v)
        (fun _ hc => ⟨Int.toBytes 8 v.toInt, by rw [Int.toBytes_length], hc.symm⟩) (by fperm htl)
    have hmg := g4_region_merge (a := a) (n₁ := 8) (n₂ := vt.length * 8)
      (by simp only [List.length_cons] at hfit; omega) (by fperm hhd)
    have hlen : 8 + vt.length * 8 = (v :: vt).length * 8 := by simp only [List.length_cons]; omega
    rw [hlen] at hmg; exact hmg

private theorem g4_bv64_mul8 (x : BitVec 64) (hlt : x.toNat < 2 ^ 61) :
    x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem g4_allocMap_erase_insert (lv : AllocMap) (p : BitVec 64) (cap : Nat)
    (hnone : lv p = none) : AllocMap.erase (lv.insert p cap) p = lv := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.erase, hnone]
  · simp [AllocMap.erase, AllocMap.insert, hq]

private theorem g4_mheap_malloc_free_le64 {rt sz : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hm : (MultiHeapInv rt regs live ⋆ F) m)
    (hOom : ∀ regs' m', (MultiHeapInv rt regs' live ⋆ F) m' → Q (0#64, ()) m')
    (hOk : ∀ p cap regs' m', p ≠ 0#64 → live p = none → sz.toNat ≤ cap →
      cap ≤ 2 ^ 64 →
      (MultiHeapInv rt regs' (live.insert p cap) ⋆ region p sz.toNat ⋆
       region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat) ⋆ F) m' →
      (∀ (K : Post []) (mF : Mem 64) (F' : Mem 64 → Prop),
        (MultiHeapInv rt regs' (live.insert p cap) ⋆ region p sz.toNat ⋆
         region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat) ⋆ F') mF →
        (∀ regs'' m'', (MultiHeapInv rt regs'' live ⋆ F') m'' → K () m'') →
        lkCps c0MheapFreeSpec (rt, p, ()) K mF) →
      Q (p, ()) m') :
    lkCps c0MheapMallocSpec (rt, sz, ()) Q m := by
  refine ⟨regs, live, F, hm, ?_⟩
  rintro p m1 (⟨rfl, _, hm1⟩ | ⟨regs', cap, _, hp0, _, hszLe, _, _, _, hfit, hnone, hm1⟩)
  · exact hOom regs m1 hm1
  · have hcap64 : cap ≤ 2 ^ 64 := by omega
    have hsp := g4_region_split (a := p) (n₁ := sz.toNat) (n₂ := cap - sz.toNat)
      (by omega) (by rw [Nat.add_sub_of_le hszLe]; fperm hm1)
    refine hOk p cap regs' m1 hp0 hnone hszLe hcap64 (by framecalc using hsp)
      fun K mF F' hmF hK => ?_
    have hmg := g4_region_merge (a := p) (n₁ := sz.toNat) (n₂ := cap - sz.toNat) (by omega)
      (by fperm hmF)
    rw [Nat.add_sub_of_le hszLe] at hmg
    refine ⟨regs', live.insert p cap, F', ?_⟩
    rw [ite_eq_right hp0]
    refine ⟨cap, AllocMap.insert_self live p cap, by framecalc using hmg,
      fun regs'' m'' _ hm'' => ?_⟩
    rw [g4_allocMap_erase_insert live p cap hnone] at hm''
    exact hK regs'' m'' hm''

public section

/-! ## 1. Gate 1: Total Safety of `lk_ro_recognize_wp_trigger` over `lkDecodeModel.inv` -/

theorem roRecognizeWpTriggerPure_proofExpr_depth {ex : RoExprVal}
    {rslOpt evalOpt : Option RoNameVal} {tr : RoWpTrigVal}
    (hrec : roRecognizeWpTriggerPure ex rslOpt evalOpt = some tr)
    (hdep : roExprNamesDepthOk ex) : roExprNamesDepthOk tr.proofExpr := by
  unfold roRecognizeWpTriggerPure at hrec
  split at hrec
  · split at hrec
    · split at hrec
      · injection hrec with htr; subst htr
        intro nm hnm; apply hdep nm
        simp only [roExprConsts, List.mem_append]; exact Or.inr hnm
      · cases hrec
    · split at hrec
      · injection hrec with htr; subst htr
        intro nm hnm; apply hdep nm
        simp only [roExprConsts, List.mem_append]; exact Or.inr hnm
      · cases hrec
    · cases hrec
  · cases hrec

/-- **Gate 1 (`mObj`-Split Form):** discharges `lkRoRecognizeWpTriggerSpec` directly over
`Eq mObj` (`LkDecodeObjsRo st.1 mObj`), preserving `Eq mObj` verbatim for chaining directly into
`lkSfCheckExprStd3_mObj_total_safe`! -/
theorem lkRoRecognizeWpTrigger_mObj_total_safe
    {e rsl ev trBuf : BitVec 64} {t0 t1 : BitVec 32} {t2 t3 t4 t5 t6 : BitVec 64}
    {eE : LkExpr} {rslNm evNm : LkName} {st : DecodeSt} {mObj : Mem 64}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (htrNe : trBuf ≠ 0#64) (hRo : LkDecodeObjsRo st.1 mObj)
    (hE : lkDecodeModel.den st e (.expr eE))
    (hEdep : roExprNamesDepthOk (lkExprToRo eE))
    (hRsl : rsl = 0#64 ∨ (lkDecodeModel.denName st rsl rslNm ∧ (lkNameToRo rslNm).depth ≤ 64))
    (hEv : ev = 0#64 ∨ (lkDecodeModel.denName st ev evNm ∧ (lkNameToRo evNm).depth ≤ 64))
    (hm : (Eq mObj ⋆ lkSfWpTriggerMem trBuf t0 t1 t2 t3 t4 t5 t6 ⋆ F) m)
    (hOut : ∀ (rc : BitVec 32) (t0' : BitVec 32)
       (t2' t3' t4' t5' t6' : BitVec 64) (m' : Mem 64),
       (rc = 0#32 → ∃ tr : RoWpTrigVal,
         t0' = tr.kind ∧ RoNat mObj t2' tr.progNat ∧ RoNat mObj t3' tr.inBufNat ∧
         t4'.toNat = tr.scrLen ∧ t5'.toNat = tr.fuel ∧
         RoExpr mObj t6' tr.proofExpr ∧ roExprNamesDepthOk tr.proofExpr) →
       (Eq mObj ⋆ lkSfWpTriggerMem trBuf t0' t1 t2' t3' t4' t5' t6' ⋆ F) m' →
       Q (rc, ()) m') :
    lkCps lkRoRecognizeWpTriggerSpec (e, rsl, ev, trBuf, ()) Q m := by
  let rslOpt : Option RoNameVal := if rsl = 0#64 then none else some (lkNameToRo rslNm)
  let evalOpt : Option RoNameVal := if ev = 0#64 then none else some (lkNameToRo evNm)
  have hRslOpt : match rslOpt with
      | none => rsl = 0#64
      | some nm => rsl ≠ 0#64 ∧ RoName mObj rsl nm ∧ nm.depth ≤ 64 := by
    dsimp only [rslOpt]; by_cases h0 : rsl = 0#64
    · rw [ite_eq_left h0]; exact h0
    · rw [ite_eq_right h0]
      rcases hRsl with h | ⟨hd, hdp⟩
      · exact absurd h h0
      · exact ⟨h0, lkDecodeObjsRo_roName hRo hd.2, hdp⟩
  have hEvOpt : match evalOpt with
      | none => ev = 0#64
      | some nm => ev ≠ 0#64 ∧ RoName mObj ev nm ∧ nm.depth ≤ 64 := by
    dsimp only [evalOpt]; by_cases h0 : ev = 0#64
    · rw [ite_eq_left h0]; exact h0
    · rw [ite_eq_right h0]
      rcases hEv with h | ⟨hd, hdp⟩
      · exact absurd h h0
      · exact ⟨h0, lkDecodeObjsRo_roName hRo hd.2, hdp⟩
  refine ⟨mObj, lkExprToRo eE, rslOpt, evalOpt, t0, t1, t2, t3, t4, t5, t6, F,
    lkDecodeObjsRo_roExpr hRo hE.2, hRslOpt, hEvOpt, htrNe,
    by unfold triggerMem; unfold lkSfWpTriggerMem at hm; framecalc using hm,
    fun rc t0' t2' t3' t4' t5' t6' m' hrc hm' => ?_⟩
  refine hOut rc t0' t2' t3' t4' t5' t6' m' (fun hrc0 => ?_)
    (by unfold lkSfWpTriggerMem; unfold triggerMem at hm'; framecalc using hm')
  obtain ⟨tr, hrec, h1, h2, h3, h4, h5, h6⟩ := hrc hrc0
  exact ⟨tr, h1, h2, h3, h4, h5, h6, roRecognizeWpTriggerPure_proofExpr_depth hrec hEdep⟩

/-- **Gate 1 Total No-UB Safety (`lkRoRecognizeWpTrigger_decode_total_safe`):**
discharges `lkRoRecognizeWpTriggerSpec (e, rsl, ev, trBuf, ())` over `lkDecodeModel.inv` and
`lkSfWpTriggerMem trBuf`, preserving `lkDecodeModel.inv` and `Eq mObj` identically while delivering
`RoNat mObj` on `(progNat, inBufNat)` and `RoExpr mObj` + `roExprNamesDepthOk` on `proofExpr`! -/
theorem lkRoRecognizeWpTrigger_decode_total_safe
    {rt e rsl ev trBuf : BitVec 64} {t0 t1 : BitVec 32} {t2 t3 t4 t5 t6 : BitVec 64}
    {eE : LkExpr} {rslNm evNm : LkName} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (htrNe : trBuf ≠ 0#64)
    (hE : lkDecodeModel.den st e (.expr eE))
    (hEdep : roExprNamesDepthOk (lkExprToRo eE))
    (hRsl : rsl = 0#64 ∨ (lkDecodeModel.denName st rsl rslNm ∧ (lkNameToRo rslNm).depth ≤ 64))
    (hEv : ev = 0#64 ∨ (lkDecodeModel.denName st ev evNm ∧ (lkNameToRo evNm).depth ≤ 64))
    (hm : (lkDecodeModel.inv rt st roots ⋆
           lkSfWpTriggerMem trBuf t0 t1 t2 t3 t4 t5 t6 ⋆ F) m)
    (hOut : ∀ (rc : BitVec 32) (mObj : Mem 64) (t0' : BitVec 32)
       (t2' t3' t4' t5' t6' : BitVec 64) (m' : Mem 64),
       LkDecodeObjsRo st.1 mObj →
       (rc = 0#32 → ∃ tr : RoWpTrigVal,
         t0' = tr.kind ∧ RoNat mObj t2' tr.progNat ∧ RoNat mObj t3' tr.inBufNat ∧
         t4'.toNat = tr.scrLen ∧ t5'.toNat = tr.fuel ∧
         RoExpr mObj t6' tr.proofExpr ∧ roExprNamesDepthOk tr.proofExpr) →
       (lkDecodeModel.inv rt st roots ⋆
        lkSfWpTriggerMem trBuf t0' t1 t2' t3' t4' t5' t6' ⋆ F) m' →
       Q (rc, ()) m') :
    lkCps lkRoRecognizeWpTriggerSpec (e, rsl, ev, trBuf, ()) Q m := by
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆ (lkSfWpTriggerMem trBuf t0 t1 t2 t3 t4 t5 t6 ⋆ F)) m)
  refine lkRoRecognizeWpTrigger_mObj_total_safe htrNe hRo hE hEdep hRsl hEv
    (by framecalc using hmSp) fun rc t0' t2' t3' t4' t5' t6' m' hrc hm' =>
    hOut rc mObj t0' t2' t3' t4' t5' t6' m' hRo hrc
      (by have h := hRepack w.regs (lkSfWpTriggerMem trBuf t0' t1 t2' t3' t4' t5' t6' ⋆ F) m'
            (by framecalc using hm'); fperm h)

/-! ## 2. Gate 2: Total Safety of `lk_sf_verify_env_pinned` over `lkDecodeModel.inv` -/

private theorem g4_pinEntriesAt_of_univPinArray {pins : BitVec 64} {pes : List PinEntryTuple}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (univPinArrayMem pins pes ⋆ F) m) :
    lkSfPinEntriesAt pins 0 (pes.map fun e => (e.1, e.2.1, e.2.2.1)) m := by
  have haux : ∀ (idx : Nat) (ps : List PinEntryTuple) (F0 : Mem 64 → Prop),
      (univPinArrayMem (pins + BitVec.ofNat 64 (idx * 32)) ps ⋆ F0) m →
      lkSfPinEntriesAt pins idx (ps.map fun e => (e.1, e.2.1, e.2.2.1)) m := by
    intro idx ps; induction ps generalizing idx with
    | nil => intro _ _; trivial
    | cons e rest ih =>
      intro F0 hmp; unfold univPinArrayMem univPinEntryMem at hmp
      refine ⟨⟨_, by framecalc using hmp⟩, ?_⟩
      have hnext : pins + BitVec.ofNat 64 (idx * 32) + 32#64 =
          pins + BitVec.ofNat 64 ((idx + 1) * 32) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (idx + 1) * 32 = idx * 32 + 32 by omega, BitVec.ofNat_add]
      rw [hnext] at hmp; exact ih (idx + 1) _ (by framecalc using hmp)
  exact haux 0 pes F (by rwa [show BitVec.ofNat 64 (0 * 32) = 0#64 from rfl, BitVec.add_zero])

private theorem g4_envData_split_cells {d : LkDecodeEnvData} {st : DecodeSt} {env : BitVec 64}
    {R_x : Mem 64 → Prop} {mX : Mem 64} (hmX : (d.mem st env ⋆ R_x) mX) :
    ∃ Rem : Mem 64 → Prop,
      (cell64 env d.es ⋆ cell64 (env + 8#64) d.cap ⋆ cell (t := i32) (env + 32#64) d.qi ⋆
       cell64 (env + 48#64) 0#64 ⋆ cell64 (env + 56#64) d.upGen ⋆ Rem) mX ∧
      ∀ (qi' : BitVec 32) (upGen' : BitVec 64) (mY : Mem 64),
        (cell64 env d.es ⋆ cell64 (env + 8#64) d.cap ⋆ cell (t := i32) (env + 32#64) qi' ⋆
         cell64 (env + 48#64) 0#64 ⋆ cell64 (env + 56#64) upGen' ⋆ Rem) mY →
        ({ d with qi := qi', upGen := upGen' }.mem st env ⋆ R_x) mY := by
  obtain ⟨mE, mR, huE, hdE, hE, hR⟩ := sep_iff.mp hmX
  unfold LkDecodeEnvData.mem at hE
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hE; rcases hE with ⟨hsl, htk, hfull⟩
    unfold lkEnvFullMem lkEnvStructMem at hfull
    have hm1 := sep_iff.mpr ⟨mE, mR, huE, hdE, hfull, hR⟩
    refine ⟨cell64 (env + 16#64) d.len ⋆ cell64 (env + 24#64) d.tombs ⋆
      cell (t := i32) (env + 36#64) d.tl ⋆ cell64 (env + 40#64) d.ver ⋆ R_x,
      by rw [hes]; framecalc using hm1, fun qi' upGen' mY hmY => ?_⟩
    have hm2 : (lkEnvFullMem env 0#64 d.cap d.len d.tombs qi' d.tl d.ver 0#64 upGen' ⋆ R_x) mY := by
      unfold lkEnvFullMem lkEnvStructMem; rw [hes] at hmY; framecalc using hmY
    exact sep_mono (fun _ h => by
      unfold LkDecodeEnvData.mem; dsimp only; rw [ite_eq_left hes]; exact ⟨hsl, htk, h⟩) hm2
  · rw [ite_eq_right hes] at hE
    cases htok : d.tokEs with
    | none => rw [htok] at hE; exact False.elim hE
    | some allocSz =>
      rw [htok] at hE; rcases hE with ⟨hsl, hrl, hfull⟩
      unfold lkEnvFullMem lkEnvStructMem at hfull
      have hm1 := sep_iff.mpr ⟨mE, mR, huE, hdE, hfull, hR⟩
      refine ⟨cell64 (env + 16#64) d.len ⋆ cell64 (env + 24#64) d.tombs ⋆
        cell (t := i32) (env + 36#64) d.tl ⋆ cell64 (env + 40#64) d.ver ⋆
        lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ R_x,
        by framecalc using hm1, fun qi' upGen' mY hmY => ?_⟩
      have hm2 : ((lkEnvFullMem env d.es d.cap d.len d.tombs qi' d.tl d.ver 0#64 upGen' ⋆
          lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
          R_x) mY := by unfold lkEnvFullMem lkEnvStructMem; framecalc using hmY
      exact sep_mono (fun _ h => by
        unfold LkDecodeEnvData.mem; dsimp only; rw [ite_eq_right hes]
        simpa [htok] using And.intro hsl (And.intro hrl h)) hm2

private theorem g4_envFindSlot_some_occ {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {h mask pos : BitVec 64} {qnm : LkName} {fuel j : Nat}
    (hfs : lkEnvFindSlot slots kns h qnm mask pos fuel = some j) :
    ∃ hj : j < slots.length, ((slots[j]'hj).state &&& 3#64) = 1#64 := by
  induction fuel generalizing pos with
  | zero => simp [lkEnvFindSlot] at hfs
  | succ f ihf =>
    unfold lkEnvFindSlot at hfs
    cases hget : slots[pos.toNat]? with
    | none => rw [hget] at hfs; cases hfs
    | some ent =>
      rw [hget] at hfs; dsimp only at hfs
      have hltP : pos.toNat < slots.length := Classical.byContradiction fun hge => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hent : slots[pos.toNat]'hltP = ent := by
        rw [List.getElem?_eq_getElem hltP] at hget; exact Option.some.inj hget
      by_cases hst0 : (ent.state &&& 3#64) = 0#64
      · rw [ite_eq_left hst0] at hfs; cases hfs
      · rw [ite_eq_right hst0] at hfs
        by_cases hm1 : (ent.state &&& 3#64) = 1#64 ∧ ent.hash = h ∧ kns pos.toNat = some qnm
        · rw [ite_eq_left hm1] at hfs; injection hfs with hjp; subst hjp
          exact ⟨hltP, hent ▸ hm1.1⟩
        · rw [ite_eq_right hm1] at hfs; exact ihf hfs

/-- **Gate 2 Total No-UB Safety (`lkSfVerifyEnvPinned_decode_total_safe`):**
discharges REAL `lkSfVerifyEnvPinnedRealSpec` (`lk_sf_verify_env_pinned`) over `lkDecodeModel.inv`
+ `sfSafeEnvInv` + `univPinArrayMem pins pes` (`ModeVBlobDen`), preserving `lkDecodeModel.inv`,
`sfSafeEnvInv st env envData'` (`envData'.bag = envData.bag`), `univPinArrayMem`, and `F`! -/
theorem lkSfVerifyEnvPinned_decode_total_safe
    {rt env pins np : BitVec 64} {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hPinsDen : PinsDen lkDecodeModel st pes mvPins)
    (hEnvSafe : sfSafeEnvInv st env envData)
    (hm : (lkDecodeModel.inv rt st roots ⋆ envData.mem st env ⋆
           univPinArrayMem pins pes ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (m' : Mem 64),
      envData'.bag = envData.bag →
      sfSafeEnvInv st env envData' →
      (lkDecodeModel.inv rt st roots ⋆ envData'.mem st env ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (ok, ()) m') :
    lkCps lkSfVerifyEnvPinnedRealSpec (rt, env, pins, np, ()) Q m := by
  dsimp only [lkSfVerifyEnvPinnedRealSpec, lkSfVerifyEnvPinnedSpec, lkCps]
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0]; exact hOut 0#32 envData m rfl hEnvSafe hm
  rw [ite_eq_right h0]; have ⟨hrt0, henv0⟩ := not_or.mp h0
  obtain ⟨R0, hmUp0⟩ := envData.upEnv_zero (m := m) (R := lkDecodeModel.inv rt st roots ⋆
    univPinArrayMem pins pes ⋆ F) (by framecalc using hm)
  refine ⟨0#64, R0, hmUp0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  by_cases hpn : pins = 0#64 ∨ np = 0#64
  · rw [ite_eq_left hpn]; exact hOut 0#32 envData m rfl hEnvSafe hm
  rw [ite_eq_right hpn]; have ⟨hpins0, hnp0⟩ := not_or.mp hpn
  have hnpLe65 : (65535#64 : BitVec 64).ult np = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]
    rw [show (65535#64 : BitVec 64).toNat = 65535 from rfl]; omega
  have hSlow : ∀ (pinKey : BitVec 64),
      lkSfVerifyEnvPinnedSlow lkEnvPinsCacheSetSpec c0MheapMallocSpec c0MheapFreeSpec
        lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec rt env pins np pinKey m Q := by
    intro pinKey
    obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hm :
      (lkDecodeModel.inv rt st roots ⋆ (envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F)) m)
    refine g4_mheap_malloc_free_le64 (by framecalc using hmSp)
      (fun regs' m1 hm1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact hOut 0#32 envData m1 rfl hEnvSafe
          (by have h := hRepack regs' (envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) m1
                (by framecalc using hm1); fperm h))
      fun raw cap regs' m1 hraw0 _ h2072 _ hm1 hFree => ?_
    dsimp only; rw [ite_eq_right hraw0]
    have hsp24 := g4_region_split (a := raw) (n₁ := 24) (n₂ := 2048) (by decide)
      (by fperm hm1 : (region raw (24 + 2048) ⋆ _) m1)
    obtain ⟨wsHdr, hwsHL, hm1a⟩ := g4_region_split_u64s (m := m1) (base := raw) (n := 3) (by decide)
      (by framecalc using hsp24)
    rcases wsHdr with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try (simp at hwsHL)
    simp only [array64, sep_emp, BitVec.add_assoc] at hm1a
    refine ⟨w0, w1, w2, _, by unfold lkSfWorklistMem; framecalc using hm1a, fun m2 hm2 => ?_⟩
    obtain ⟨wsP, hwsPL, hm2p⟩ := g4_region_split_u64s (m := m2) (base := raw + 24#64) (n := 256)
      (by decide) (by framecalc using hm2)
    have hm2w : (worklistMem raw (raw + 24#64) 128#64 65536#64 wsP ⋆
        MultiHeapInv rt regs' (w.live.insert raw cap) ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        Eq mObj ⋆ region (raw + 2072#64) (cap - 2072) ⋆
        envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) m2 := by
      unfold lkSfWorklistMem at hm2p; unfold worklistMem; framecalc using hm2p
    let psTriples := pes.map fun e => (e.1, e.2.1, e.2.2.1)
    refine ⟨psTriples, by simp [psTriples, hpesLen], by omega, ?_⟩
    have hAfterLoop : ∀ (ok : BitVec 32) (ws' : List (BitVec 64)) (m3 : Mem 64),
        ws'.length = 256 →
        (worklistMem raw (raw + 24#64) 128#64 65536#64 ws' ⋆
         MultiHeapInv rt regs' (w.live.insert raw cap) ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         Eq mObj ⋆ region (raw + 2072#64) (cap - 2072) ⋆
         envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) m3 →
        lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
          if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
            lkCps lkEnvPinsCacheSetSpec (env, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
          else Q (ok, ()) m4) m3 := by
      intro ok ws' m3 hwsL' hm3
      unfold worklistMem at hm3
      have hreg24 : (region raw 24 ⋆ _) m3 := g4_array64_to_region (by simp)
        (show (array64 raw [raw + 24#64, 128#64, 65536#64] ⋆ _) m3 by
          simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hm3)
      have hreg2048 := g4_array64_to_region (m := m3) (a := raw + 24#64) (vs := ws') (by omega)
        (by framecalc using hreg24)
      rw [hwsL'] at hreg2048
      have hreg2072 := g4_region_merge (a := raw) (n₁ := 24) (n₂ := 2048) (by decide)
        (by fperm hreg2048)
      refine hFree _ m3 (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mObj ⋆ envData.mem st env ⋆
          univPinArrayMem pins pes ⋆ F) (by framecalc using hreg2072) fun regs'' m4 hm4 => ?_
      have hm4' : (lkDecodeModel.inv rt st roots ⋆ envData.mem st env ⋆
          univPinArrayMem pins pes ⋆ F) m4 := by
        have h := hRepack regs'' (envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) m4
          (by framecalc using hm4); fperm h
      by_cases hset : ok ≠ 0#32 ∧ pinKey ≠ 0#64
      · rw [ite_eq_left hset]; dsimp only [lkEnvPinsCacheSetSpec, lkCps]; rw [ite_eq_right henv0]
        obtain ⟨Rem, hmES, hReE⟩ := g4_envData_split_cells (by framecalc using hm4' :
          (envData.mem st env ⋆ _) m4)
        refine ⟨0#64, _, by framecalc using hmES, ?_⟩
        rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
        rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hset.2 h; exact hnp0 h
                             exact absurd h (by rw [hnpLe65]; decide))]
        refine ⟨envData.qi, envData.upGen, _, by framecalc using hmES, ?_⟩
        by_cases hcv0 : (envData.qi &&& 0x100#32) = 0#32
        · rw [ite_eq_left hcv0]; exact hOut ok envData m4 rfl hEnvSafe hm4'
        · rw [ite_eq_right hcv0]; intro m5 hm5
          let fl' := ((envData.qi &&& 0xFFFF#32) ||| 0x200#32) ||| (np.setWidth 32 <<< 16#32)
          exact hOut ok { envData with qi := fl', upGen := pinKey } m5 rfl hEnvSafe
            (by have h := hReE fl' pinKey m5 (by framecalc using hm5); framecalc using h)
      · rw [ite_eq_right hset]; exact hOut ok envData m4 rfl hEnvSafe hm4'
    have hfuel : ∀ (n idx : Nat), pes.length - idx ≤ n →
        ∀ wsCur mCur, idx ≤ pes.length → wsCur.length = 256 →
        (worklistMem raw (raw + 24#64) 128#64 65536#64 wsCur ⋆
         MultiHeapInv rt regs' (w.live.insert raw cap) ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         Eq mObj ⋆ region (raw + 2072#64) (cap - 2072) ⋆
         envData.mem st env ⋆ univPinArrayMem pins pes ⋆ F) mCur →
        lkSfPinLoopSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec env pins raw idx
          (psTriples.drop idx) mCur (fun (ok, ()) m3 =>
            lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
              if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
                lkCps lkEnvPinsCacheSetSpec (env, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
              else Q (ok, ()) m4) m3) := by
      intro n; induction n with
      | zero =>
        intro idx hidx wsCur mCur _ hwsL hmC
        rw [List.drop_eq_nil_of_le (by simp [psTriples]; omega)]
        exact hAfterLoop 1#32 wsCur mCur hwsL hmC
      | succ k ih =>
        intro idx hidx wsCur mCur hle hwsL hmC
        by_cases hlt : idx < pes.length
        · have hltT : idx < psTriples.length := by simpa [psTriples] using hlt
          rw [List.drop_eq_getElem_cons hltT]
          have hpeAt := g4_pinEntriesAt_of_univPinArray (m := mCur) (pins := pins) (pes := pes)
            (by framecalc using hmC)
          have hgetP : ∀ (base i : Nat) (ps : List (BitVec 64 × BitVec 64 × BitVec 32)),
              lkSfPinEntriesAt pins base ps mCur → (hi : i < ps.length) →
              ∃ Rp, (cell64 (pins + BitVec.ofNat 64 ((base + i) * 32)) (ps[i]'hi).1 ⋆
                cell64 (pins + BitVec.ofNat 64 ((base + i) * 32) + 8#64) (ps[i]'hi).2.1 ⋆
                cell (t := i32) (pins + BitVec.ofNat 64 ((base + i) * 32) + 16#64)
                  (ps[i]'hi).2.2 ⋆ Rp) mCur := by
            intro base i ps; induction ps generalizing base i with
            | nil => intro _ hi; simp at hi
            | cons hd tl ihp =>
              intro hpa hi; cases i with
              | zero => simpa using hpa.1
              | succ j =>
                have := ihp (base + 1) j hpa.2 (by simpa using hi)
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
          obtain ⟨Rp, hmPin⟩ := hgetP 0 idx psTriples hpeAt hltT
          simp only [Nat.zero_add] at hmPin
          have hElemEq : psTriples[idx]'hltT =
              ((pes[idx]'hlt).1, (pes[idx]'hlt).2.1, (pes[idx]'hlt).2.2.1) := by simp [psTriples]
          rw [hElemEq] at hmPin ⊢
          dsimp only [lkSfPinLoopSpec]
          refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
          have hpesEq : pes.length = mvPins.length := hPinsDen.1
          obtain ⟨hnmNe, _, _, _, hnmDen, hciExpDen, _⟩ := hPinsDen.2 idx hlt (by omega)
          dsimp only [lkSfEnvFindLocalSpec, lkCps]
          rw [ite_eq_right (fun h => h.elim henv0 hnmNe)]
          obtain ⟨Rem, hmES, _⟩ := g4_envData_split_cells (by framecalc using hmC :
            (envData.mem st env ⋆ _) mCur)
          refine ⟨envData.es, envData.cap, _, by framecalc using hmES, ?_⟩
          by_cases hloc : envData.cap ≠ 0#64 ∧ envData.es ≠ 0#64
          · rw [ite_eq_left hloc]
            obtain ⟨_, hpow, hcapLt, hslLen, ⟨_, htok, _⟩, hSlotsOk⟩ := hEnvSafe.2.2 hloc.2
            have hmObjC : (Eq mObj ⋆ (worklistMem raw (raw + 24#64) 128#64 65536#64 wsCur ⋆
                MultiHeapInv rt regs' (w.live.insert raw cap) ⋆ lkRtMetaMem rt w.rm ⋆
                lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
                region (raw + 2072#64) (cap - 2072) ⋆ envData.mem st env ⋆
                univPinArrayMem pins pes ⋆ F)) mCur := by framecalc using hmC
            have hmSl : ∃ Rs, (lkEnvSlots envData.es envData.slots ⋆ Rs) mCur := by
              obtain ⟨mE, mR, huE, hdE, hE, hR⟩ := sep_iff.mp (by fperm hmC :
                (envData.mem st env ⋆ _) mCur)
              unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hloc.2, htok] at hE
              have h1 := sep_iff.mpr ⟨mE, mR, huE, hdE, hE.2.2, hR⟩
              exact ⟨_, by framecalc using h1⟩
            obtain ⟨Rs, hmSl⟩ := hmSl
            let kns : Nat → Option LkName := fun j =>
              if hj : j < envData.slots.length then
                if hst : ((envData.slots[j]'hj).state &&& 3#64) = 1#64 then
                  some (hSlotsOk (envData.slots[j]'hj) (List.getElem_mem hj) hst).1.choose
                else none
              else none
            have hMeta : LkEnvSlotsMeta mCur envData.slots kns := fun j hj hst => by
              have hsp := (hSlotsOk (envData.slots[j]'hj) (List.getElem_mem hj) hst).1.choose_spec
              exact ⟨_, by simp [kns, hj, hst], hsp.1,
                lkDecodeLiveName_to_upNameAt hRo hmObjC hsp.2⟩
            refine ⟨envData.slots, kns, (mvPins[idx]'(by omega)).name, Rs, hpow, hcapLt, hslLen,
              hmSl, lkDecodeLiveName_to_upNameAt hRo hmObjC hnmDen.2, hMeta, ?_⟩
            cases hfs : lkEnvFindSlot envData.slots kns (mvPins[idx]'(by omega)).name.hash
                (mvPins[idx]'(by omega)).name (envData.cap - 1#64)
                ((mvPins[idx]'(by omega)).name.hash &&& (envData.cap - 1#64)) envData.cap.toNat with
            | none =>
              dsimp only; rw [ite_eq_left rfl]; exact hAfterLoop 0#32 wsCur mCur hwsL hmC
            | some j =>
              dsimp only
              obtain ⟨hjLt, hjSt⟩ := g4_envFindSlot_some_occ hfs
              have hgetEq : envData.slots[j]! = envData.slots[j]'hjLt := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
              rw [hgetEq]
              obtain ⟨gotCiVal, hGotDen, _⟩ :=
                (hSlotsOk (envData.slots[j]'hjLt) (List.getElem_mem hjLt) hjSt).2
              rw [ite_eq_right hGotDen.1]
              refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
              refine ⟨mObj, lkConstInfoToRo gotCiVal,
                lkConstInfoToRo (mvPins[idx]'(by omega)).expected,
                raw + 24#64, 128#64, 65536#64, wsCur, _,
                lkDecodeObjsRo_roConstInfo hRo hGotDen.2,
                lkDecodeObjsRo_roConstInfo hRo hciExpDen.2,
                hraw0, by rw [hwsL]; decide, by decide, by framecalc using hmC,
                fun pok ws' m2 hwsL' _ _ hm2 => ?_⟩
              dsimp only
              by_cases hpok : pok = 0#32
              · rw [ite_eq_left hpok]
                exact hAfterLoop 0#32 ws' m2 (by omega) (by framecalc using hm2)
              · rw [ite_eq_right hpok]
                exact ih (idx + 1) (by omega) ws' m2 (by omega) (by omega) (by framecalc using hm2)
          · rw [ite_eq_right hloc]; rw [ite_eq_left rfl]
            exact hAfterLoop 0#32 wsCur mCur hwsL hmC
        · rw [List.drop_eq_nil_of_le (by simp [psTriples]; omega)]
          exact hAfterLoop 1#32 wsCur mCur hwsL hmC
    exact hfuel pes.length 0 (by omega) wsP m2 (Nat.zero_le _) hwsPL hm2w
  obtain ⟨Rem, hmES, _⟩ :=
    g4_envData_split_cells (by framecalc using hm : (envData.mem st env ⋆ _) m)
  dsimp only [lkEnvCleanValidSpec]; rw [ite_eq_right henv0]
  refine ⟨0#64, _, by framecalc using hmES, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨envData.qi, _, by framecalc using hmES, ?_⟩
  by_cases hcv : (if (envData.qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) ≠ 0#32 ∧
      np.ule 65535#64 = true
  · rw [ite_eq_left hcv]
    refine ⟨pes.map fun e => (e.1, e.2.1, e.2.2.1), by simp [hpesLen],
      g4_pinEntriesAt_of_univPinArray (by framecalc using hm), ?_⟩
    dsimp only [lkEnvPinsCacheHitSpec]; rw [ite_eq_right henv0]
    refine ⟨0#64, _, by framecalc using hmES, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    have hpkNe : lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1)) ≠ 0#64 := by
      intro hz; unfold lkSfPinsDigest at hz
      have hb := congrArg (fun x : BitVec 64 => x.getLsbD 0) hz; simp at hb
    rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hpkNe h; exact hnp0 h
                         exact absurd h (by rw [hnpLe65]; decide))]
    refine ⟨envData.qi, _, by framecalc using hmES, ?_⟩
    by_cases hfl : (envData.qi &&& 0x100#32) = 0#32 ∨ (envData.qi &&& 0x200#32) = 0#32
    · rw [ite_eq_left hfl]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hfl]
    by_cases hcnt : (envData.qi >>> 16#32).zeroExtend 64 ≠ np
    · rw [ite_eq_left hcnt]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hcnt]
    refine ⟨envData.upGen, _, by framecalc using hmES, ?_⟩
    by_cases hhit : envData.upGen = lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1))
    · rw [ite_eq_left hhit]; rw [ite_eq_left (by decide)]
      exact hOut 1#32 envData m rfl hEnvSafe hm
    · rw [ite_eq_right hhit]; rw [ite_eq_right (by decide)]; exact hSlow _
  · rw [ite_eq_right hcv]; exact hSlow 0#64

/-! ## 3. Gate 3: Total Safety of `lk_sf_check_expr_std3` over `lkDecodeModel.inv` -/

private theorem g4_roExpr_isPtr {m_ro : Mem 64} {p : BitVec 64} {ex : RoExprVal}
    (h : RoExpr m_ro p ex) :
    ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
      (11#32).ult (hdrTag hdr) = false ∧ (hdrNumObjs hdr).toNat ≤ 4 ∧
      RoCell64 m_ro p hdr ∧
      RoCell64 m_ro (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) ex.data := by
  cases ex with
  | bvar _ _ | fvar _ _ | mvar _ _ | sort _ _ | lit _ _ =>
    rcases h with ⟨_, ⟨hdr, h1, h2, ht, ho, hcH, hcD⟩, _⟩
    exact ⟨hdr, h1, h2, by rw [ht]; decide, by rw [ho]; decide, hcH, by rw [ho]; exact hcD⟩
  | const _ _ _ | app _ _ _ | mdata _ _ =>
    rcases h with ⟨_, _, ⟨hdr, h1, h2, ht, ho, hcH, hcD⟩, _⟩
    exact ⟨hdr, h1, h2, by rw [ht]; decide, by rw [ho]; decide, hcH, by rw [ho]; exact hcD⟩
  | lam _ _ _ _ _ | forallE _ _ _ _ _ | proj _ _ _ _ =>
    rcases h with ⟨_, _, _, ⟨hdr, h1, h2, ht, ho, hcH, hcD⟩, _⟩
    exact ⟨hdr, h1, h2, by rw [ht]; decide, by rw [ho]; decide, hcH, by rw [ho]; exact hcD⟩
  | letE _ _ _ _ _ _ =>
    rcases h with ⟨_, _, _, _, ⟨hdr, h1, h2, ht, ho, hcH, hcD⟩, _⟩
    exact ⟨hdr, h1, h2, by rw [ht]; decide, by rw [ho]; decide, hcH, by rw [ho]; exact hcD⟩

private theorem g4_roConstInfo_fields {m_ro : Mem 64} {ciP : BitVec 64} {ci : RoConstInfoVal}
    (h : RoConstInfo m_ro ciP ci) :
    ∃ (hdr v cvP nmP lpsP : BitVec 64) (nm : RoNameVal),
      ciP ≠ 0#64 ∧ (ciP &&& 1#64) = 0#64 ∧
      RoCell64 m_ro ciP hdr ∧ RoCell64 m_ro (ciP + 8#64) v ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell64 m_ro (cvP + 8#64) nmP ∧
      RoCell64 m_ro (cvP + 16#64) lpsP ∧ RoName m_ro nmP nm ∧
      (hdrTag hdr = 0#32 → ∃ cv isU, ci = .axInfo cv isU) := by
  cases ci with
  | axInfo cv isU =>
    rcases h with ⟨hdr, v, cvP, h1, h2, ht, _, _, hcH, hcV, hcC, _,
      ⟨np, lp, _, _, _, hcN, hcL, _, hnm, _⟩⟩
    exact ⟨hdr, v, cvP, np, lp, cv.name, h1, h2, hcH, hcV, hcC, hcN, hcL, hnm,
      fun _ => ⟨cv, isU, rfl⟩⟩
  | defnInfo cv _ _ _ _ =>
    rcases h with ⟨hdr, v, cvP, _, _, _, h1, h2, ht, _, _, hcH, hcV, hcC, _, _, _, _,
      ⟨np, lp, _, _, _, hcN, hcL, _, hnm, _⟩, _⟩
    exact ⟨hdr, v, cvP, np, lp, cv.name, h1, h2, hcH, hcV, hcC, hcN, hcL, hnm,
      fun h0 => by rw [ht] at h0; cases h0⟩
  | thmInfo cv =>
    rcases h with ⟨hdr, v, cvP, h1, h2, ht, _, _, hcH, hcV, hcC,
      ⟨np, lp, _, _, _, hcN, hcL, _, hnm, _⟩⟩
    exact ⟨hdr, v, cvP, np, lp, cv.name, h1, h2, hcH, hcV, hcC, hcN, hcL, hnm,
      fun h0 => by rw [ht] at h0; cases h0⟩
  | opaqueInfo cv =>
    rcases h with ⟨hdr, v, cvP, h1, h2, ht, _, _, hcH, hcV, hcC,
      ⟨np, lp, _, _, _, hcN, hcL, _, hnm, _⟩⟩
    exact ⟨hdr, v, cvP, np, lp, cv.name, h1, h2, hcH, hcV, hcC, hcN, hcL, hnm,
      fun h0 => by rw [ht] at h0; cases h0⟩
  | quotInfo cv _ =>
    rcases h with ⟨hdr, v, cvP, h1, h2, ht, _, _, hcH, hcV, hcC, _,
      ⟨np, lp, _, _, _, hcN, hcL, _, hnm, _⟩⟩
    exact ⟨hdr, v, cvP, np, lp, cv.name, h1, h2, hcH, hcV, hcC, hcN, hcL, hnm,
      fun h0 => by rw [ht] at h0; cases h0⟩
  | inductInfo cv _ _ _ _ _ _ _ _ =>
    rcases h with ⟨hdr, v, cvP, _, _, _, _, _, h1, h2, ht, _, _, hcH, hcV, hcC, _, _, _, _, _, _,
      _, _, ⟨np, lp, _, _, _, hcN, hcL, _, hnm, _⟩, _⟩
    exact ⟨hdr, v, cvP, np, lp, cv.name, h1, h2, hcH, hcV, hcC, hcN, hcL, hnm,
      fun h0 => by rw [ht] at h0; cases h0⟩
  | ctorInfo cv _ _ _ _ _ =>
    rcases h with ⟨hdr, v, cvP, _, _, _, _, h1, h2, ht, _, _, hcH, hcV, hcC, _, _, _, _, _,
      ⟨np, lp, _, _, _, hcN, hcL, _, hnm, _⟩, _⟩
    exact ⟨hdr, v, cvP, np, lp, cv.name, h1, h2, hcH, hcV, hcC, hcN, hcL, hnm,
      fun h0 => by rw [ht] at h0; cases h0⟩
  | recInfo cv _ _ _ _ _ _ _ _ =>
    rcases h with ⟨hdr, v, cvP, _, _, _, _, _, _, h1, h2, ht, _, _, hcH, hcV, hcC, _, _, _, _, _, _,
      _, _, ⟨np, lp, _, _, _, hcN, hcL, _, hnm, _⟩, _⟩
    exact ⟨hdr, v, cvP, np, lp, cv.name, h1, h2, hcH, hcV, hcC, hcN, hcL, hnm,
      fun h0 => by rw [ht] at h0; cases h0⟩

/-- Loop-carried DFS table invariant inside `lk_sf_check_expr_std3`'s `13408`-byte scratch block. -/
private def G4DfsStateOk (mObj : Mem 64) (sl ds : BitVec 64)
    (snW ssW dsW : List (BitVec 64)) : Prop :=
  sl.toNat ≤ 256 ∧ ds.toNat ≤ 512 ∧
  snW.length = 256 ∧ ssW.length = 256 ∧ dsW.length = 512 ∧
  (∀ i (_hi : i < sl.toNat) (his : i < snW.length),
    ∃ rnm, RoName mObj (snW[i]'his) rnm ∧ rnm.depth ≤ 64) ∧
  (∀ i (_hi : i < ds.toNat) (hid : i < dsW.length),
    ((dsW[i]'hid) &&& 0x7FFFFFFFFFFFFFFF#64).toNat < sl.toNat)

private theorem g4_bit63_clear_lt {x : BitVec 64} (hlt : x.toNat < 512) :
    (x &&& 0x7FFFFFFFFFFFFFFF#64) = x ∧
    ((x ||| 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64) = x := by
  have hx63 : x.getLsbD 63 = false := by
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (by omega)
  have h7f : ∀ i, i < 63 → (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD i = true :=
    fun i hi => (by decide : ∀ k : Fin 63, (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD k.val = true)
      ⟨i, hi⟩
  have h80 : ∀ i, i < 63 → (0x8000000000000000#64 : BitVec 64).getLsbD i = false := fun i hi =>
    (by decide : ∀ k : Fin 63, (0x8000000000000000#64 : BitVec 64).getLsbD k.val = false) ⟨i, hi⟩
  constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i _hi; by_cases h63 : i = 63)
  · subst h63; rw [BitVec.getLsbD_and, hx63]; rfl
  · simp [BitVec.getLsbD_and, h7f i (by omega)]
  · subst h63; rw [BitVec.getLsbD_and, BitVec.getLsbD_or, hx63]; rfl
  · simp [BitVec.getLsbD_and, BitVec.getLsbD_or, h7f i (by omega), h80 i (by omega)]

private theorem g4_std3_seen_find {mObj m : Mem 64} {seen sl nm : BitVec 64} {rnm : RoNameVal}
    {snW : List (BitVec 64)} {R : Mem 64 → Prop} {K : Post [i64]}
    (hsl : sl.toNat ≤ 256) (hsnL : snW.length = 256)
    (hSnOk : ∀ i (_hi : i < sl.toNat) (his : i < snW.length),
      ∃ r, RoName mObj (snW[i]'his) r ∧ r.depth ≤ 64)
    (hNm : RoName mObj nm rnm)
    (hm : (Eq mObj ⋆ array64 seen snW ⋆ R) m)
    (hK : ∀ j : BitVec 64, (j.ult sl = true → j.toNat < sl.toNat) → K (j, ()) m) :
    lkCps (lkSfSeenFindSpec lkRoNameEqSpec) (seen, sl, nm, ()) K m := by
  refine ⟨snW.take sl.toNat, by simp [hsnL, hsl], by omega, ?_⟩
  have hlp : ∀ (n idx : Nat), sl.toNat - idx ≤ n → idx ≤ sl.toNat →
      lkSfSeenFindLoopSpec lkRoNameEqSpec seen nm sl idx ((snW.take sl.toNat).drop idx) m K := by
    intro n; induction n with
    | zero =>
      intro idx hidx _
      rw [List.drop_eq_nil_of_le (by simp [hsnL]; omega)]
      exact hK sl (fun hu => by simp [BitVec.ult] at hu)
    | succ f ih =>
      intro idx hidx hle
      by_cases hlt : idx < sl.toNat
      · have hltT : idx < (snW.take sl.toNat).length := by simp [hsnL]; omega
        rw [List.drop_eq_getElem_cons hltT]
        have hEqE : (snW.take sl.toNat)[idx]'hltT = snW[idx]'(by omega) := List.getElem_take
        rw [hEqE]
        obtain ⟨Rc, hmc⟩ := g4_array64_get_cell (m := m) (by omega : idx < snW.length)
          (by framecalc using hm)
        refine ⟨⟨Rc, hmc⟩, ?_⟩
        have hBvLt : (BitVec.ofNat 64 idx).toNat < sl.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt
        by_cases heq : snW[idx]'(by omega) = nm
        · rw [ite_eq_left heq]; exact hK (BitVec.ofNat 64 idx) (fun _ => hBvLt)
        · rw [ite_eq_right heq]
          obtain ⟨ri, hri, _⟩ := hSnOk idx hlt (by omega)
          refine ⟨mObj, ri, rnm, array64 seen snW ⋆ R, hri, hNm, by fperm hm, fun eq _ _ _ => ?_⟩
          dsimp only
          by_cases heq0 : eq ≠ 0#32
          · rw [ite_eq_left heq0]; exact hK (BitVec.ofNat 64 idx) (fun _ => hBvLt)
          · rw [ite_eq_right heq0]; exact ih (idx + 1) (by omega) (by omega)
      · rw [List.drop_eq_nil_of_le (by simp [hsnL]; omega)]
        exact hK sl (fun hu => by simp [BitVec.ult] at hu)
  simpa using hlp sl.toNat 0 (by omega) (Nat.zero_le _)

private theorem g4_std3_push_deps {raw vl : BitVec 64} {mO : Mem 64} {FRest : Mem 64 → Prop}
    {visA snA ssA dsA : List (BitVec 64)} {visNms : List RoNameVal}
    {sl0 ds0 : BitVec 64} {m : Mem 64} {K : Post [i32]}
    (hvisL : visA.length = 128) (hVisOk : PgVisOk mO visA vl.toNat visNms)
    (hInv0 : G4DfsStateOk mO sl0 ds0 snA ssA dsA)
    (hm : (Eq mO ⋆ array64 (raw + 2128#64) visA ⋆ array64 (raw + 5200#64) snA ⋆
           array64 (raw + 7248#64) ssA ⋆ array64 (raw + 9296#64) dsA ⋆
           cell64 (raw + 13392#64) sl0 ⋆ cell64 (raw + 13400#64) ds0 ⋆ FRest) m)
    (hOut : ∀ (ok : BitVec 32) (sl' ds' : BitVec 64) (sn' ss' dsW' : List (BitVec 64))
        (sdS' sdD' : BitVec 64) (m' : Mem 64),
      G4DfsStateOk mO sl' ds' sn' ss' dsW' →
      (ok ≠ 0#32 → sdS' = sl' ∧ sdD' = ds') →
      (Eq mO ⋆ array64 (raw + 2128#64) visA ⋆ array64 (raw + 5200#64) sn' ⋆
       array64 (raw + 7248#64) ss' ⋆ array64 (raw + 9296#64) dsW' ⋆
       cell64 (raw + 13392#64) sdS' ⋆ cell64 (raw + 13400#64) sdD' ⋆ FRest) m' →
      K (ok, ()) m') :
    lkCps (lkSfDfsPushDepsSpec (lkSfSeenFindSpec lkRoNameEqSpec)) (raw, vl, ()) K m := by
  have hvlLe : vl.toNat ≤ 128 := by have := hVisOk.1; omega
  refine ⟨sl0, ds0, _, vl.toNat, by framecalc using hm, ?_⟩
  have hlp : ∀ (fuel : Nat) (sl ds k : BitVec 64) (sn ss dsW : List (BitVec 64)) (mC : Mem 64),
      vl.toNat - k.toNat ≤ fuel → k.toNat ≤ vl.toNat →
      G4DfsStateOk mO sl ds sn ss dsW →
      (Eq mO ⋆ array64 (raw + 2128#64) visA ⋆ array64 (raw + 5200#64) sn ⋆
       array64 (raw + 7248#64) ss ⋆ array64 (raw + 9296#64) dsW ⋆
       cell64 (raw + 13392#64) sl0 ⋆ cell64 (raw + 13400#64) ds0 ⋆ FRest) mC →
      lkSfDfsPushLoopSpec (lkSfSeenFindSpec lkRoNameEqSpec) raw vl fuel sl ds k mC K := by
    intro fuel; induction fuel with
    | zero =>
      intro sl ds k sn ss dsW mC hfl hkle hInv hmC
      have hu : k.ult vl = false := by simp [BitVec.ult]; omega
      refine ⟨hu, sl0, ds0, _, by framecalc using hmC, fun m' hm' =>
        hOut 1#32 sl ds sn ss dsW sl ds m' hInv (fun _ => ⟨rfl, rfl⟩) (by framecalc using hm')⟩
    | succ f ih =>
      intro sl ds k sn ss dsW mC hfl hkle hInv hmC
      dsimp only [lkSfDfsPushLoopSpec]
      rcases hInv with ⟨hslLe, hdsLe, hsnL, hssL, hdsL, hSnOk, hDsOk⟩
      by_cases hu : k.ult vl = false
      · rw [ite_eq_left hu]
        refine ⟨sl0, ds0, _, by framecalc using hmC, fun m' hm' =>
          hOut 1#32 sl ds sn ss dsW sl ds m' ⟨hslLe, hdsLe, hsnL, hssL, hdsL, hSnOk, hDsOk⟩
            (fun _ => ⟨rfl, rfl⟩) (by framecalc using hm')⟩
      rw [ite_eq_right hu]
      have hkLt : k.toNat < vl.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, not_lt] at hu; omega
      have hk1Tn : (k + 1#64).toNat = k.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hmCvis : (array64 (raw + 2128#64) visA ⋆ (Eq mO ⋆ array64 (raw + 5200#64) sn ⋆
          array64 (raw + 7248#64) ss ⋆ array64 (raw + 9296#64) dsW ⋆
          cell64 (raw + 13392#64) sl0 ⋆ cell64 (raw + 13400#64) ds0 ⋆ FRest)) mC := by
        framecalc using hmC
      obtain ⟨Rd, hmd⟩ := g4_array64_get_cell (by omega : k.toNat < visA.length) hmCvis
      rw [← g4_bv64_mul8 k (by omega)] at hmd
      let dep := visA[k.toNat]'(by omega)
      have hvnLt : k.toNat < visNms.length := by rw [hVisOk.2.1]; exact hkLt
      obtain ⟨hDepRo, hDepD⟩ := hVisOk.2.2 k.toNat dep (visNms[k.toNat]'hvnLt) hkLt
        (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem hvnLt)
      refine ⟨dep, Rd, hmd, g4_std3_seen_find hslLe hsnL hSnOk hDepRo (by framecalc using hmC)
        fun j hjLt => ?_⟩
      by_cases hj : j.ult sl = true
      · rw [ite_eq_left hj]
        have hjNat : j.toNat < sl.toNat := hjLt hj
        have hmCss : (array64 (raw + 7248#64) ss ⋆ (Eq mO ⋆ array64 (raw + 2128#64) visA ⋆
            array64 (raw + 5200#64) sn ⋆ array64 (raw + 9296#64) dsW ⋆
            cell64 (raw + 13392#64) sl0 ⋆ cell64 (raw + 13400#64) ds0 ⋆ FRest)) mC := by
          framecalc using hmC
        obtain ⟨Rs, hms⟩ := g4_array64_get_cell (by omega : j.toNat < ss.length) hmCss
        rw [← g4_bv64_mul8 j (by omega)] at hms
        refine ⟨ss[j.toNat]'(by omega), Rs, hms, ?_⟩
        by_cases hs1 : ss[j.toNat]'(by omega) = 1#64
        · rw [ite_eq_left hs1]
          exact hOut 0#32 sl ds sn ss dsW sl0 ds0 mC
            ⟨hslLe, hdsLe, hsnL, hssL, hdsL, hSnOk, hDsOk⟩ (fun h => absurd rfl h) hmC
        rw [ite_eq_right hs1]
        by_cases hs0 : ss[j.toNat]'(by omega) = 0#64
        · rw [ite_eq_left hs0]
          by_cases hcap : (512#64 : BitVec 64).ule ds = true
          · rw [ite_eq_left hcap]
            exact hOut 0#32 sl ds sn ss dsW sl0 ds0 mC
              ⟨hslLe, hdsLe, hsnL, hssL, hdsL, hSnOk, hDsOk⟩ (fun h => absurd rfl h) hmC
          rw [ite_eq_right hcap]
          have hdsLt : ds.toNat < 512 := by
            simp only [BitVec.ule, decide_eq_true_eq] at hcap
            rw [show (512#64 : BitVec 64).toNat = 512 from rfl] at hcap; omega
          have hds1Tn : (ds + 1#64).toNat = ds.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨Rds, hdsEq1, hdsEq2⟩ := g4_array64_set_cell_eq (a := raw + 9296#64)
            (by omega : ds.toNat < dsW.length)
          rw [hdsEq1] at hmC; rw [← g4_bv64_mul8 ds (by omega)] at hmC
          refine ⟨dsW[ds.toNat]'(by omega), _, by framecalc using hmC, fun m2 hm2 => ?_⟩
          rw [g4_bv64_mul8 ds (by omega)] at hm2
          have hm2' : (Eq mO ⋆ array64 (raw + 2128#64) visA ⋆ array64 (raw + 5200#64) sn ⋆
              array64 (raw + 7248#64) ss ⋆ array64 (raw + 9296#64) (dsW.set ds.toNat j) ⋆
              cell64 (raw + 13392#64) sl0 ⋆ cell64 (raw + 13400#64) ds0 ⋆ FRest) m2 := by
            rw [hdsEq2 j]; framecalc using hm2
          refine ih sl (ds + 1#64) (k + 1#64) sn ss (dsW.set ds.toNat j) m2
            (by omega) (by omega) ⟨hslLe, by omega, hsnL, hssL, by simp [hdsL], hSnOk,
              fun i hi hid => ?_⟩ hm2'
          by_cases hiD : i = ds.toNat
          · subst hiD; rw [List.getElem_set_self, (g4_bit63_clear_lt (by omega)).1]; exact hjNat
          · rw [List.getElem_set_ne (Ne.symm hiD)]; exact hDsOk i (by omega) (by simpa using hid)
        · rw [ite_eq_right hs0]
          exact ih sl ds (k + 1#64) sn ss dsW mC (by omega) (by omega)
            ⟨hslLe, hdsLe, hsnL, hssL, hdsL, hSnOk, hDsOk⟩ hmC
      · rw [ite_eq_right hj]
        by_cases hcap : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
        · rw [ite_eq_left hcap]
          exact hOut 0#32 sl ds sn ss dsW sl0 ds0 mC
            ⟨hslLe, hdsLe, hsnL, hssL, hdsL, hSnOk, hDsOk⟩ (fun h => absurd rfl h) hmC
        rw [ite_eq_right hcap]
        have ⟨hc1, hc2⟩ := not_or.mp hcap
        have hslLt : sl.toNat < 256 := by
          simp only [BitVec.ule, decide_eq_true_eq] at hc1
          rw [show (256#64 : BitVec 64).toNat = 256 from rfl] at hc1; omega
        have hdsLt : ds.toNat < 512 := by
          simp only [BitVec.ule, decide_eq_true_eq] at hc2
          rw [show (512#64 : BitVec 64).toNat = 512 from rfl] at hc2; omega
        have hsl1Tn : (sl + 1#64).toNat = sl.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hds1Tn : (ds + 1#64).toNat = ds.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        obtain ⟨Rsn, hsnEq1, hsnEq2⟩ := g4_array64_set_cell_eq (a := raw + 5200#64)
          (by omega : sl.toNat < sn.length)
        obtain ⟨Rss, hssEq1, hssEq2⟩ := g4_array64_set_cell_eq (a := raw + 7248#64)
          (by omega : sl.toNat < ss.length)
        obtain ⟨Rds, hdsEq1, hdsEq2⟩ := g4_array64_set_cell_eq (a := raw + 9296#64)
          (by omega : ds.toNat < dsW.length)
        rw [hsnEq1, hssEq1, hdsEq1] at hmC
        rw [← g4_bv64_mul8 sl (by omega), ← g4_bv64_mul8 ds (by omega)] at hmC
        refine ⟨sn[sl.toNat]'(by omega), ss[sl.toNat]'(by omega), dsW[ds.toNat]'(by omega), _,
          by framecalc using hmC, fun m2 hm2 => ?_⟩
        rw [g4_bv64_mul8 sl (by omega), g4_bv64_mul8 ds (by omega)] at hm2
        have hm2' : (Eq mO ⋆ array64 (raw + 2128#64) visA ⋆
            array64 (raw + 5200#64) (sn.set sl.toNat dep) ⋆
            array64 (raw + 7248#64) (ss.set sl.toNat 0#64) ⋆
            array64 (raw + 9296#64) (dsW.set ds.toNat sl) ⋆
            cell64 (raw + 13392#64) sl0 ⋆ cell64 (raw + 13400#64) ds0 ⋆ FRest) m2 := by
          rw [hsnEq2 dep, hssEq2 0#64, hdsEq2 sl]; framecalc using hm2
        refine ih (sl + 1#64) (ds + 1#64) (k + 1#64) (sn.set sl.toNat dep)
          (ss.set sl.toNat 0#64) (dsW.set ds.toNat sl) m2 (by omega) (by omega)
          ⟨by omega, by omega, by simp [hsnL], by simp [hssL], by simp [hdsL],
           fun i hi his => ?_, fun i hi hid => ?_⟩ hm2'
        · by_cases hiS : i = sl.toNat
          · subst hiS; rw [List.getElem_set_self]; exact ⟨_, hDepRo, hDepD⟩
          · rw [List.getElem_set_ne (Ne.symm hiS)]; exact hSnOk i (by omega) (by simpa using his)
        · by_cases hiD : i = ds.toNat
          · subst hiD; rw [List.getElem_set_self, (g4_bit63_clear_lt (by omega)).1]; omega
          · rw [List.getElem_set_ne (Ne.symm hiD)]
            have := hDsOk i (by omega) (by simpa using hid); omega
  exact hlp vl.toNat sl0 ds0 0#64 snA ssA dsA m (by simp) (Nat.zero_le _) hInv0 hm

private theorem g4_std3_seed_loop {mObj : Mem 64} {raw vl0 : BitVec 64} {FRest : Mem 64 → Prop}
    {visA snA ssA dsA : List (BitVec 64)} {visNms : List RoNameVal} {m : Mem 64}
    {K_fail : Mem 64 → Prop} {K_done : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hvisL : visA.length = 128) (hVisOk : PgVisOk mObj visA vl0.toNat visNms)
    (hsnL : snA.length = 256) (hssL : ssA.length = 256) (hdsL : dsA.length = 512)
    (hm : (Eq mObj ⋆ cell64 (raw + 40#64) vl0 ⋆ array64 (raw + 2128#64) visA ⋆
           array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
           array64 (raw + 9296#64) dsA ⋆ FRest) m)
    (hDone : ∀ (sl ds : BitVec 64) (sn' ss' ds' : List (BitVec 64)) (m' : Mem 64),
      G4DfsStateOk mObj sl ds sn' ss' ds' →
      (Eq mObj ⋆ cell64 (raw + 40#64) vl0 ⋆ array64 (raw + 2128#64) visA ⋆
       array64 (raw + 5200#64) sn' ⋆ array64 (raw + 7248#64) ss' ⋆
       array64 (raw + 9296#64) ds' ⋆ FRest) m' →
      K_done sl ds m') :
    lkSfSeedLoopSpec raw vl0.toNat 0#64 0#64 0#64 m K_fail K_done := by
  have hvlLe : vl0.toNat ≤ 128 := by have := hVisOk.1; omega
  have hlp : ∀ (fuel : Nat) (k : BitVec 64) (sn ss dsW : List (BitVec 64)) (mC : Mem 64),
      vl0.toNat - k.toNat ≤ fuel → k.toNat ≤ vl0.toNat →
      G4DfsStateOk mObj k k sn ss dsW →
      (Eq mObj ⋆ cell64 (raw + 40#64) vl0 ⋆ array64 (raw + 2128#64) visA ⋆
       array64 (raw + 5200#64) sn ⋆ array64 (raw + 7248#64) ss ⋆
       array64 (raw + 9296#64) dsW ⋆ FRest) mC →
      lkSfSeedLoopSpec raw fuel k k k mC K_fail K_done := by
    intro fuel; induction fuel with
    | zero =>
      intro k sn ss dsW mC hfl hkle hInv hmC
      have hu : k.ult vl0 = false := by simp [BitVec.ult]; omega
      exact ⟨vl0, _, by framecalc using hmC, hu, hDone k k sn ss dsW mC hInv hmC⟩
    | succ f ih =>
      intro k sn ss dsW mC hfl hkle hInv hmC
      dsimp only [lkSfSeedLoopSpec]
      refine ⟨vl0, _, by framecalc using hmC, ?_⟩
      by_cases hu : k.ult vl0 = false
      · rw [ite_eq_left hu]; exact hDone k k sn ss dsW mC hInv hmC
      rw [ite_eq_right hu]
      have hkLt : k.toNat < vl0.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, not_lt] at hu; omega
      have hcapF : ¬ ((256#64 : BitVec 64).ule k = true ∨ (512#64 : BitVec 64).ule k = true) := by
        intro hc; rcases hc with h1 | h2
        · simp only [BitVec.ule, decide_eq_true_eq] at h1
          rw [show (256#64 : BitVec 64).toNat = 256 from rfl] at h1; omega
        · simp only [BitVec.ule, decide_eq_true_eq] at h2
          rw [show (512#64 : BitVec 64).toNat = 512 from rfl] at h2; omega
      rw [ite_eq_right hcapF]
      rcases hInv with ⟨_, _, hsnL', hssL', hdsL', hSnOk, hDsOk⟩
      have hk1Tn : (k + 1#64).toNat = k.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      obtain ⟨Rsn, hsnEq1, hsnEq2⟩ := g4_array64_set_cell_eq (a := raw + 5200#64)
        (by omega : k.toNat < sn.length)
      obtain ⟨Rss, hssEq1, hssEq2⟩ := g4_array64_set_cell_eq (a := raw + 7248#64)
        (by omega : k.toNat < ss.length)
      obtain ⟨Rds, hdsEq1, hdsEq2⟩ := g4_array64_set_cell_eq (a := raw + 9296#64)
        (by omega : k.toNat < dsW.length)
      obtain ⟨Rvis, hvisEq1, _⟩ := g4_array64_set_cell_eq (a := raw + 2128#64)
        (by omega : k.toNat < visA.length)
      let dep := visA[k.toNat]'(by omega)
      have hvnLt : k.toNat < visNms.length := by rw [hVisOk.2.1]; exact hkLt
      obtain ⟨hDepRo, hDepD⟩ := hVisOk.2.2 k.toNat dep (visNms[k.toNat]'hvnLt) hkLt
        (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem hvnLt)
      rw [hvisEq1, hsnEq1, hssEq1, hdsEq1, ← g4_bv64_mul8 k (by omega)] at hmC
      refine ⟨dep, sn[k.toNat]'(by omega), ss[k.toNat]'(by omega), dsW[k.toNat]'(by omega), _,
        by framecalc using hmC, fun m1 hm1 => ?_⟩
      rw [g4_bv64_mul8 k (by omega)] at hm1
      have hm1' : (Eq mObj ⋆ cell64 (raw + 40#64) vl0 ⋆ array64 (raw + 2128#64) visA ⋆
          array64 (raw + 5200#64) (sn.set k.toNat dep) ⋆
          array64 (raw + 7248#64) (ss.set k.toNat 0#64) ⋆
          array64 (raw + 9296#64) (dsW.set k.toNat k) ⋆ FRest) m1 := by
        rw [hvisEq1, hsnEq2 dep, hssEq2 0#64, hdsEq2 k]; framecalc using hm1
      refine ih (k + 1#64) (sn.set k.toNat dep) (ss.set k.toNat 0#64) (dsW.set k.toNat k) m1
        (by omega) (by omega)
        ⟨by omega, by omega, by simp [hsnL'], by simp [hssL'], by simp [hdsL'],
         fun i hi his => ?_, fun i hi hid => ?_⟩ hm1'
      · by_cases hiK : i = k.toNat
        · subst hiK; rw [List.getElem_set_self]; exact ⟨_, hDepRo, hDepD⟩
        · rw [List.getElem_set_ne (Ne.symm hiK)]; exact hSnOk i (by omega) (by simpa using his)
      · by_cases hiK : i = k.toNat
        · subst hiK; rw [List.getElem_set_self, (g4_bit63_clear_lt (by omega)).1]; omega
        · rw [List.getElem_set_ne (Ne.symm hiK)]
          have := hDsOk i (by omega) (by simpa using hid); omega
  exact hlp vl0.toNat 0#64 snA ssA dsA m (by simp) (Nat.zero_le _)
    ⟨by decide, by decide, hsnL, hssL, hdsL, fun _ h _ => by simp at h,
     fun _ h _ => by simp at h⟩ hm

private theorem g4_std3_dfs_loop {H : LkHeapMap} {mObj : Mem 64} {rt env raw : BitVec 64}
    {FRest : Mem 64 → Prop} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo H mObj)
    (hEnvIsClean : ∀ (nmP : BitVec 64) (rnm : RoNameVal) (mX : Mem 64) (P : Mem 64 → Prop),
      RoName mObj nmP rnm → (Eq mObj ⋆ P ⋆ FRest) mX →
      ∀ (K : Post [i32]), (∀ icl, (icl = 0#32 ∨ icl = 1#32) → K (icl, ()) mX) →
        lkCps lkEnvIsEntryCleanRoSpec (0#64, env, nmP, ()) K mX)
    (hEnvFind : ∀ (nmP : BitVec 64) (rnm : RoNameVal) (mX : Mem 64) (P : Mem 64 → Prop),
      RoName mObj nmP rnm → (Eq mObj ⋆ P ⋆ FRest) mX →
      ∀ (K : Post [i64]),
        K (0#64, ()) mX →
        (∀ ciP (ciVal : LkConstInfo), LiveCInfoIn H ciP ciVal → lkConstInfoNamesDepthOk ciVal →
          K (ciP, ()) mX) →
        lkCps lkSfEnvFindLocalRoSpec (0#64, env, nmP, ()) K mX)
    (hFreeScratch : ∀ (ok : BitVec 32) (espA vlA : BitVec 64)
        (stkA visA wlA snA ssA dsA : List (BitVec 64)) (sdS sdD : BitVec 64) (mX : Mem 64),
      stkA.length = 256 → visA.length = 128 → wlA.length = 256 →
      snA.length = 256 → ssA.length = 256 → dsA.length = 512 →
      (Eq mObj ⋆
       proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
         (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
       array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
       array64 (raw + 9296#64) dsA ⋆ cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆
       FRest) mX →
      lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mX) :
    ∀ (fuel : Nat) (steps sl ds espA vlA sdS sdD : BitVec 64)
      (stkA visA wlA snA ssA dsA : List (BitVec 64)) (mC : Mem 64),
      steps.toNat ≤ 65536 → 65537 - steps.toNat ≤ fuel →
      stkA.length = 256 → visA.length = 128 → wlA.length = 256 →
      G4DfsStateOk mObj sl ds snA ssA dsA →
      (Eq mObj ⋆
       proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
         (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
       array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
       array64 (raw + 9296#64) dsA ⋆ cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆
       FRest) mC →
      lkSfDfsLoopSpec lkSfStd3RoSpecs env raw fuel steps sl ds mC
        (fun (ok, ()) mF =>
          lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mF) := by
  have hCellLift : ∀ {a v}, RoCell64 mObj a v → ∀ mX (RX : Mem 64 → Prop), (Eq mObj ⋆ RX) mX →
      ∃ R', (cell64 a v ⋆ R') mX := fun ⟨Rc, hmc⟩ mX RX hmX =>
    ⟨Rc ⋆ RX, by have h1 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmc) hmX; fperm h1⟩
  intro fuel; induction fuel with
  | zero => intro steps _ _ _ _ _ _ _ _ _ _ _ _ _ hst65 hle; exfalso; omega
  | succ f ih =>
    intro steps sl ds espA vlA sdS sdD stkA visA wlA snA ssA dsA mC hst65 hfuel
      hstkL hvisL hwlL hInv hmC
    dsimp only [lkSfDfsLoopSpec]
    rcases hInv with ⟨hslLe, hdsLe, hsnL, hssL, hdsL, hSnOk, hDsOk⟩
    by_cases hds0 : ds = 0#64
    · rw [ite_eq_left hds0]
      exact hFreeScratch 1#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD mC
        hstkL hvisL hwlL hsnL hssL hdsL hmC
    rw [ite_eq_right hds0]
    by_cases hlim : (65536#64 : BitVec 64).ule steps = true
    · rw [ite_eq_left hlim]
      exact hFreeScratch 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD mC
        hstkL hvisL hwlL hsnL hssL hdsL hmC
    rw [ite_eq_right hlim]
    have hstLt : steps.toNat < 65536 := by
      simp only [BitVec.ule, decide_eq_true_eq] at hlim
      rw [show (65536#64 : BitVec 64).toNat = 65536 from rfl] at hlim; omega
    have hst1Tn : (steps + 1#64).toNat = steps.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hdsPos : 0 < ds.toNat :=
      Classical.byContradiction fun h0 => hds0 (BitVec.eq_of_toNat_eq (by simp; omega))
    have hds1Tn : (ds - 1#64).toNat = ds.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega)]; rfl
    have hds1Lt : (ds - 1#64).toNat < dsA.length := by rw [hds1Tn]; omega
    have hmCds : (array64 (raw + 9296#64) dsA ⋆ (Eq mObj ⋆
        proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
          (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
        array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
        cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆ FRest)) mC := by
      framecalc using hmC
    obtain ⟨Ri, hmi⟩ := g4_array64_get_cell hds1Lt hmCds
    rw [← g4_bv64_mul8 (ds - 1#64) (by rw [hds1Tn]; omega)] at hmi
    let item := dsA[(ds - 1#64).toNat]'hds1Lt
    have hItemBnd : (item &&& 0x7FFFFFFFFFFFFFFF#64).toNat < sl.toNat :=
      hDsOk (ds - 1#64).toNat (by rw [hds1Tn]; omega) hds1Lt
    refine ⟨item, Ri, hmi, ?_⟩
    by_cases hhi : (item &&& 0x8000000000000000#64) ≠ 0#64
    · rw [ite_eq_left hhi]
      let cidx := item &&& 0x7FFFFFFFFFFFFFFF#64
      have hcBnd : cidx.toNat < sl.toNat := hItemBnd
      obtain ⟨Rss, hssEq1, hssEq2⟩ := g4_array64_set_cell_eq (a := raw + 7248#64)
        (by omega : cidx.toNat < ssA.length)
      rw [hssEq1, ← g4_bv64_mul8 cidx (by omega)] at hmC
      refine ⟨ssA[cidx.toNat]'(by omega), _, by framecalc using hmC, fun m1 hm1 => ?_⟩
      rw [g4_bv64_mul8 cidx (by omega)] at hm1
      exact ih (steps + 1#64) sl (ds - 1#64) espA vlA sdS sdD stkA visA wlA snA
        (ssA.set cidx.toNat 2#64) dsA m1 (by omega) (by omega) hstkL hvisL hwlL
        ⟨hslLe, by omega, hsnL, by simp [hssL], hdsL, hSnOk,
         fun i hi hid => hDsOk i (by omega) hid⟩
        (by rw [hssEq2 2#64]; framecalc using hm1)
    rw [ite_eq_right hhi]
    have hItemEq : item = item &&& 0x7FFFFFFFFFFFFFFF#64 := by
      have hhi0 : (item &&& 0x8000000000000000#64) = 0#64 := Classical.not_not.mp hhi
      apply BitVec.eq_of_getLsbD_eq; intro bi hbi
      by_cases h63 : bi = 63
      · subst h63
        have hb := congrArg (fun x : BitVec 64 => x.getLsbD 63) hhi0
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb ⊢
        have h80 : (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true := by decide
        have h7f : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD 63 = false := by decide
        rw [h80, Bool.and_true] at hb; rw [h7f, Bool.and_false]; exact hb
      · have h7f : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD bi = true :=
          (by decide : ∀ k : Fin 63, (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD k.val = true)
            ⟨bi, by omega⟩
        simp [BitVec.getLsbD_and, h7f]
    have hItLtSl : item.toNat < sl.toNat := by rw [hItemEq]; exact hItemBnd
    have hItLtSs : item.toNat < ssA.length := by omega
    have hItLt61 : item.toNat < 2 ^ 61 := by omega
    have hmCss : (array64 (raw + 7248#64) ssA ⋆ (Eq mObj ⋆
        proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
          (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
        array64 (raw + 5200#64) snA ⋆ array64 (raw + 9296#64) dsA ⋆
        cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆ FRest)) mC := by
      framecalc using hmC
    obtain ⟨Rst, hmst⟩ := g4_array64_get_cell hItLtSs hmCss
    rw [← g4_bv64_mul8 item hItLt61] at hmst
    refine ⟨ssA[item.toNat]'hItLtSs, Rst, hmst, ?_⟩
    by_cases hs2 : ssA[item.toNat]'hItLtSs = 2#64
    · rw [ite_eq_left hs2]
      exact ih (steps + 1#64) sl (ds - 1#64) espA vlA sdS sdD stkA visA wlA snA ssA dsA mC
        (by omega) (by omega) hstkL hvisL hwlL
        ⟨hslLe, by omega, hsnL, hssL, hdsL, hSnOk, fun i hi hid => hDsOk i (by omega) hid⟩ hmC
    rw [ite_eq_right hs2]
    by_cases hs1 : ssA[item.toNat]'hItLtSs = 1#64
    · rw [ite_eq_left hs1]
      exact hFreeScratch 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD mC
        hstkL hvisL hwlL hsnL hssL hdsL hmC
    rw [ite_eq_right hs1]
    have hItLtSn : item.toNat < snA.length := by omega
    have hmCsn : (array64 (raw + 5200#64) snA ⋆ (Eq mObj ⋆
        proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
          (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
        array64 (raw + 7248#64) ssA ⋆ array64 (raw + 9296#64) dsA ⋆
        cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆ FRest)) mC := by
      framecalc using hmC
    obtain ⟨Rnm, hmnm⟩ := g4_array64_get_cell hItLtSn hmCsn
    rw [← g4_bv64_mul8 item hItLt61] at hmnm
    let nm := snA[item.toNat]'hItLtSn
    obtain ⟨rnm, hNmRo, _⟩ := hSnOk item.toNat hItLtSl hItLtSn
    refine ⟨nm, Rnm, hmnm, hEnvIsClean nm rnm mC _ hNmRo (by framecalc using hmC) _ fun icl _ => ?_⟩
    by_cases hic : icl ≠ 0#32
    · rw [ite_eq_left hic]
      obtain ⟨Rss, hssEq1, hssEq2⟩ := g4_array64_set_cell_eq (a := raw + 7248#64) hItLtSs
      rw [hssEq1, ← g4_bv64_mul8 item hItLt61] at hmC
      refine ⟨ssA[item.toNat]'hItLtSs, _, by framecalc using hmC, fun mCl2 hmCl2 => ?_⟩
      rw [g4_bv64_mul8 item hItLt61] at hmCl2
      exact ih (steps + 1#64) sl (ds - 1#64) espA vlA sdS sdD stkA visA wlA snA
        (ssA.set item.toNat 2#64) dsA mCl2 (by omega) (by omega) hstkL hvisL hwlL
        ⟨hslLe, by omega, hsnL, by simp [hssL], hdsL, hSnOk,
         fun i hi hid => hDsOk i (by omega) hid⟩
        (by rw [hssEq2 2#64]; framecalc using hmCl2)
    rw [ite_eq_right hic]
    refine hEnvFind nm rnm mC _ hNmRo (by framecalc using hmC) _
      (by dsimp only; rw [ite_eq_left rfl]
          exact hFreeScratch 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD mC
            hstkL hvisL hwlL hsnL hssL hdsL hmC)
      fun ci ciVal hciLive hciDep => ?_
    dsimp only
    have hCiRo := lkDecodeObjsRo_roConstInfo hRo hciLive
    obtain ⟨ciHdr, ciV, ciCv, ciNmP, ciLpsP, ciNmR, hciNe, hciEv, hciCellH, hciCellV,
      hciCellCv, hciCellNm, hciCellLps, hCiNmRo, hCiTagAx⟩ := g4_roConstInfo_fields hCiRo
    rw [ite_eq_right hciNe]
    let qkOpt : Option (BitVec 8) := match lkConstInfoToRo ciVal with
      | .quotInfo _ qk => some qk | _ => none
    have hmCobj : (Eq mObj ⋆ (proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64)
        128#64 vlA 65536#64 (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
        array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
        array64 (raw + 9296#64) dsA ⋆ cell64 (raw + 13392#64) sdS ⋆
        cell64 (raw + 13400#64) sdD ⋆ FRest)) mC := by framecalc using hmC
    refine ⟨mObj, lkConstInfoToRo ciVal, qkOpt, _, hCiRo,
      fun _ qk heq => by dsimp only [qkOpt]; rw [heq], hmCobj, ?_⟩
    dsimp only
    by_cases hsf :
        (if roConstInfoIsSafeDecl (lkConstInfoToRo ciVal) qkOpt then 1#32 else 0#32) = 0#32
    · rw [ite_eq_left hsf]
      exact hFreeScratch 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD mC
        hstkL hvisL hwlL hsnL hssL hdsL hmC
    rw [ite_eq_right hsf]
    obtain ⟨Rv1, hmv1⟩ := hCellLift hciCellV mC _ hmCobj
    obtain ⟨Rv2, hmv2⟩ := hCellLift hciCellCv mC _ hmCobj
    obtain ⟨Rv3, hmv3⟩ := hCellLift hciCellNm mC _ hmCobj
    refine ⟨ciV, ciCv, ciNmP, Rv1, Rv2, Rv3, hmv1, hmv2, hmv3, ?_⟩
    refine ⟨mObj, ciNmR, rnm, _, hCiNmRo, hNmRo, hmCobj, fun neq _ _ _ => ?_⟩
    dsimp only
    by_cases hne : neq = 0#32
    · rw [ite_eq_left hne]
      exact hFreeScratch 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD mC
        hstkL hvisL hwlL hsnL hssL hdsL hmC
    rw [ite_eq_right hne]
    obtain ⟨RhCi, hmHCi⟩ := hCellLift hciCellH mC _ hmCobj
    refine Or.inr (Or.inr ⟨ciHdr, RhCi, hciNe, hciEv, hmHCi, ?_⟩)
    have hAfterCol : ∀ (ds2 : BitVec 64) (ssB dsB : List (BitVec 64)) (mCol : Mem 64),
        G4DfsStateOk mObj sl ds2 snA ssB dsB →
        (Eq mObj ⋆
         proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
           (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
         array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssB ⋆
         array64 (raw + 9296#64) dsB ⋆ cell64 (raw + 13392#64) sdS ⋆
         cell64 (raw + 13400#64) sdD ⋆ FRest) mCol →
        lkSfDfsAfterColorSpec lkSfStd3RoSpecs raw (steps + 1#64) sl ds2 ci mCol
          (fun (ok, ()) mF => lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mF)
          (fun stp' sl' ds' mN => lkSfDfsLoopSpec lkSfStd3RoSpecs env raw f stp' sl' ds' mN
            (fun (ok, ()) mF => lkCps c0MheapFreeSpec (rt, raw, ())
              (fun () m6 => Q (ok, ()) m6) mF)) := by
      intro ds2 ssB dsB mCol hInvB hmCol
      have hssBL := hInvB.2.2.2.1; have hdsBL := hInvB.2.2.2.2.1
      refine ⟨sdS, sdD, _, by framecalc using hmCol, fun mPd hmPd => ?_⟩
      dsimp only [lkSfDfsScanCinfoRealSpec, lkSfDfsScanCinfoSpec, lkSfDfsScanRealSpecs, lkCps]
      unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hmPd
      refine ⟨vlA, _, by framecalc using hmPd, fun mC1 hmC1 => ?_⟩
      refine ⟨mObj, lkConstInfoToRo ciVal, visA, 0#64, [], _, hCiRo, hciDep.1, hvisL, by decide,
        ⟨Nat.zero_le _, rfl, fun k _ _ hk => by simp at hk⟩, by framecalc using hmC1,
        fun eok visE vlE visNmsE mE hvisEL _ hVisOkE _ _ hmE => ?_⟩
      dsimp only
      by_cases heok : eok = 0#32
      · rw [ite_eq_left heok]; rw [ite_eq_left rfl]
        exact hFreeScratch 0#32 espA vlE stkA visE wlA snA ssB dsB sl ds2 mE
          hstkL (by omega) hwlL hsnL hssBL hdsBL
          (by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem; framecalc using hmE)
      rw [ite_eq_right heok]
      refine ⟨espA, _, by framecalc using hmE, fun mE1 hmE1 => ?_⟩
      refine ⟨mObj, lkConstInfoToRo ciVal, lkConstInfoThmValToRo ciVal, stkA, 0#64, _,
        hCiRo, fun _ hthm => (by
          cases ciVal with
          | thmInfo tv => exact ⟨lkExprToRo tv.value, rfl, lkDecodeObjsRo_roThmValAt hRo hciLive⟩
          | axInfo _ | defnInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _
          | recInfo _ => cases hthm),
        hstkL, by decide, Nat.zero_le _, by framecalc using hmE1,
        fun pok stkP spP mP hstkPL hpokOr hPushOk hmP => ?_⟩
      dsimp only
      by_cases hpok : pok = 0#32
      · rw [ite_eq_left hpok]; rw [ite_eq_left rfl]
        exact hFreeScratch 0#32 spP vlE stkP visE wlA snA ssB dsB sl ds2 mP
          (by omega) (by omega) hwlL hsnL hssBL hdsBL
          (by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem; framecalc using hmP)
      rw [ite_eq_right hpok]
      have hpok1 : pok = 1#32 := hpokOr.resolve_left hpok
      obtain ⟨hspPeq, hspPle, _, hStkEl⟩ := hPushOk hpok1
      obtain ⟨Rc1, hmc1⟩ := hCellLift hciCellV mP _ (by fperm hmP)
      obtain ⟨Rc2, hmc2⟩ := hCellLift hciCellCv mP _ (by fperm hmP)
      obtain ⟨Rc3, hmc3⟩ := hCellLift hciCellLps mP _ (by fperm hmP)
      refine ⟨ciV, Rc1, by simpa using hmc1, ciCv, Rc2, by simpa using hmc2, ciLpsP, Rc3,
        by simpa [show ciCv + 8#64 + 8#64 = ciCv + 16#64 by bv_omega] using hmc3, ?_⟩
      let pushed := roConstInfoDeclExprs (lkConstInfoToRo ciVal) (lkConstInfoThmValToRo ciVal)
      have h256 : (256#64 : BitVec 64).toNat = 256 := rfl
      have h128 : (128#64 : BitVec 64).toNat = 128 := rfl
      have h65536 : (65536#64 : BitVec 64).toNat = 65536 := rfl
      have h0bv : (0#64 : BitVec 64).toNat = 0 := rfl
      have hspEqP : spP.toNat = pushed.length := by
        dsimp only [pushed]; rw [hspPeq, h0bv, Nat.zero_add]
      have hPgStkP : PgExprStkOk mObj stkP spP.toNat pushed :=
        ⟨by omega, by omega, fun k p ex hk hp hex =>
          ⟨hStkEl k p ex (by simpa using hp) hex,
           hciDep.2 ex (by
             have hlt : k < pushed.length := by omega
             rw [List.getElem?_eq_getElem hlt] at hex
             injection hex with he; subst he; exact List.getElem_mem hlt)⟩⟩
      refine ⟨mObj, raw + 80#64, 256#64, spP, raw + 2128#64, 128#64, vlE, 65536#64,
        raw + 3152#64, 128#64, 65536#64, stkP, visE, wlA, pushed, visNmsE, _,
        by omega, by decide, by omega, by decide, by omega, by decide, by omega,
        hPgStkP, hVisOkE,
        by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem; framecalc using hmP,
        fun steps2 esp2 vl2 stk2 vis2 wl2 visNms2 mSc hstk2L hvis2L hwl2L hstLe2 hstMax2
          hVisOk2 _ _ hmSc => ?_⟩
      have hmSc' : (Eq mObj ⋆
          proofGateScratchMem raw (raw + 80#64) 256#64 esp2 (raw + 2128#64) 128#64 vl2 65536#64
            (raw + 3152#64) 128#64 65536#64 stk2 vis2 wl2 ⋆
          array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssB ⋆
          array64 (raw + 9296#64) dsB ⋆ cell64 (raw + 13392#64) sl ⋆
          cell64 (raw + 13400#64) ds2 ⋆ FRest) mSc := by framecalc using hmSc
      refine ⟨esp2, _, by
        unfold proofGateScratchMem proofGateScratchHdrMem at hmSc'; framecalc using hmSc', ?_⟩
      by_cases he2 : esp2 ≠ 0#64
      · rw [ite_eq_left he2]; rw [ite_eq_left rfl]
        exact hFreeScratch 0#32 esp2 vl2 stk2 vis2 wl2 snA ssB dsB sl ds2 mSc
          (by omega) (by omega) (by omega) hsnL hssBL hdsBL hmSc'
      rw [ite_eq_right he2]
      refine ⟨vl2, _, by
        unfold proofGateScratchMem proofGateScratchHdrMem at hmSc'; framecalc using hmSc', ?_⟩
      unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hmSc'
      refine g4_std3_push_deps (by omega) hVisOk2 hInvB (by framecalc using hmSc')
        fun dok sl' ds' sn' ss' dsW' sdS' sdD' mD hInv' hDokEq hmD => ?_
      have hmD' : (Eq mObj ⋆
          proofGateScratchMem raw (raw + 80#64) 256#64 esp2 (raw + 2128#64) 128#64 vl2 65536#64
            (raw + 3152#64) 128#64 65536#64 stk2 vis2 wl2 ⋆
          array64 (raw + 5200#64) sn' ⋆ array64 (raw + 7248#64) ss' ⋆
          array64 (raw + 9296#64) dsW' ⋆ cell64 (raw + 13392#64) sdS' ⋆
          cell64 (raw + 13400#64) sdD' ⋆ FRest) mD := by
        unfold proofGateScratchMem proofGateScratchHdrMem worklistMem; framecalc using hmD
      by_cases hdok : dok = 0#32
      · rw [ite_eq_left hdok]; rw [ite_eq_left rfl]
        exact hFreeScratch 0#32 esp2 vl2 stk2 vis2 wl2 sn' ss' dsW' sdS' sdD' mD
          (by omega) (by omega) (by omega) hInv'.2.2.1 hInv'.2.2.2.1 hInv'.2.2.2.2.1 hmD'
      rw [ite_eq_right hdok]; dsimp only
      obtain ⟨hsdS, hsdD⟩ := hDokEq hdok
      rw [hsdS, hsdD] at hmD'
      by_cases hsent : steps2 = 0xFFFFFFFFFFFFFFFF#64
      · rw [ite_eq_left hsent]
        exact hFreeScratch 0#32 esp2 vl2 stk2 vis2 wl2 sn' ss' dsW' sl' ds' mD
          (by omega) (by omega) (by omega) hInv'.2.2.1 hInv'.2.2.2.1 hInv'.2.2.2.2.1 hmD'
      rw [ite_eq_right hsent]
      refine ⟨sl', ds', _, by framecalc using hmD',
        ih steps2 sl' ds' esp2 vl2 sl' ds' stk2 vis2 wl2 sn' ss' dsW' mD
          hstMax2 (by omega) (by omega) (by omega) (by omega) hInv' hmD'⟩
    have hAfterTag : lkSfDfsAfterTagSpec lkSfStd3RoSpecs raw (steps + 1#64) sl (ds - 1#64)
        item ci (hdrTag ciHdr) mC
        (fun (ok, ()) mF => lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mF)
        (fun stp' sl' ds' mN => lkSfDfsLoopSpec lkSfStd3RoSpecs env raw f stp' sl' ds' mN
          (fun (ok, ()) mF => lkCps c0MheapFreeSpec (rt, raw, ())
            (fun () m6 => Q (ok, ()) m6) mF)) := by
      dsimp only [lkSfDfsAfterTagSpec]
      by_cases hdt : hdrTag ciHdr = 1#32 ∨ hdrTag ciHdr = 2#32
      · rw [ite_eq_left hdt]
        by_cases hcap : (512#64 : BitVec 64).ule (ds - 1#64) = true
        · rw [ite_eq_left hcap]
          exact hFreeScratch 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD mC
            hstkL hvisL hwlL hsnL hssL hdsL hmC
        rw [ite_eq_right hcap]
        obtain ⟨Rss, hssEq1, hssEq2⟩ := g4_array64_set_cell_eq (a := raw + 7248#64) hItLtSs
        obtain ⟨Rds, hdsEq1, hdsEq2⟩ := g4_array64_set_cell_eq (a := raw + 9296#64) hds1Lt
        rw [hssEq1, hdsEq1, ← g4_bv64_mul8 item hItLt61,
          ← g4_bv64_mul8 (ds - 1#64) (by rw [hds1Tn]; omega)] at hmC
        refine ⟨ssA[item.toNat]'hItLtSs, dsA[(ds - 1#64).toNat]'hds1Lt, _,
          by framecalc using hmC, fun mCol hmCol => ?_⟩
        rw [g4_bv64_mul8 item hItLt61, g4_bv64_mul8 (ds - 1#64) (by rw [hds1Tn]; omega)] at hmCol
        have hdsBack : ds - 1#64 + 1#64 = ds := by bv_omega
        rw [hdsBack]
        refine hAfterCol ds (ssA.set item.toNat 1#64)
          (dsA.set (ds - 1#64).toNat (item ||| 0x8000000000000000#64)) mCol
          ⟨hslLe, hdsLe, hsnL, by simp [hssL], by simp [hdsL], hSnOk, fun i hi hid => ?_⟩
          (by rw [hssEq2 1#64, hdsEq2 (item ||| 0x8000000000000000#64)]; framecalc using hmCol)
        by_cases hiD : i = (ds - 1#64).toNat
        · subst hiD; rw [List.getElem_set_self, (g4_bit63_clear_lt (by omega)).2]; exact hItLtSl
        · rw [List.getElem_set_ne (Ne.symm hiD)]; exact hDsOk i hi (by simpa using hid)
      · rw [ite_eq_right hdt]
        obtain ⟨Rss, hssEq1, hssEq2⟩ := g4_array64_set_cell_eq (a := raw + 7248#64) hItLtSs
        rw [hssEq1, ← g4_bv64_mul8 item hItLt61] at hmC
        refine ⟨ssA[item.toNat]'hItLtSs, _, by framecalc using hmC, fun mCol hmCol => ?_⟩
        rw [g4_bv64_mul8 item hItLt61] at hmCol
        exact hAfterCol (ds - 1#64) (ssA.set item.toNat 2#64) dsA mCol
          ⟨hslLe, by omega, hsnL, by simp [hssL], hdsL, hSnOk,
           fun i hi hid => hDsOk i (by omega) hid⟩
          (by rw [hssEq2 2#64]; framecalc using hmCol)
    dsimp only
    by_cases ht0 : hdrTag ciHdr = 0#32
    · rw [ite_eq_left ht0]
      obtain ⟨cvA, isUA, haxEq⟩ := hCiTagAx ht0
      refine Or.inr (Or.inr ⟨mObj, cvA, isUA, _, haxEq ▸ hCiRo, hmCobj, fun axOk _ _ _ => ?_⟩)
      dsimp only
      by_cases hax : axOk = 0#32
      · rw [ite_eq_left hax]
        exact hFreeScratch 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD mC
          hstkL hvisL hwlL hsnL hssL hdsL hmC
      · rw [ite_eq_right hax]; exact hAfterTag
    rw [ite_eq_right ht0]
    by_cases ht4 : hdrTag ciHdr = 4#32
    · rw [ite_eq_left ht4]
      refine ⟨mObj, rnm, _, hNmRo, hmCobj, ?_⟩
      dsimp only
      by_cases hq : (if roNameIsStdQuotPure rnm then 1#32 else 0#32) = 0#32
      · rw [ite_eq_left hq]
        exact hFreeScratch 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD mC
          hstkL hvisL hwlL hsnL hssL hdsL hmC
      · rw [ite_eq_right hq]; exact hAfterTag
    · rw [ite_eq_right ht4]
      refine ⟨mObj, rnm, _, hNmRo, hmCobj, ?_⟩
      dsimp only
      by_cases hq : (if roNameIsStdQuotPure rnm then 1#32 else 0#32) ≠ 0#32
      · rw [ite_eq_left hq]
        exact hFreeScratch 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD mC
          hstkL hvisL hwlL hsnL hssL hdsL hmC
      · rw [ite_eq_right hq]; exact hAfterTag

/-- **Gate 3 (`mObj`-Split Form):** discharges REAL compiled `lkSfCheckExprStd3RoSpec` directly
over `MultiHeapInv rt regs live ⋆ Eq mObj ⋆ envData.mem st env ⋆ F`, keeping `Eq mObj` fixed! -/
theorem lkSfCheckExprStd3_mObj_total_safe
    {rt env proofO : BitVec 64} {ex : RoExprVal} {envData : LkDecodeEnvData}
    {st : DecodeSt} {regs : List RegionEntry} {live : AllocMap} {mObj : Mem 64}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnvSafe : sfSafeEnvInv st env envData)
    (hRo : LkDecodeObjsRo st.1 mObj)
    (hExRo : RoExpr mObj proofO ex)
    (hProofDep : roExprNamesDepthOk ex)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mObj ⋆ envData.mem st env ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
      (MultiHeapInv rt regs' live ⋆ Eq mObj ⋆ envData.mem st env ⋆ F) m' →
      Q (ok, ()) m') :
    lkCps lkSfCheckExprStd3RoSpec (rt, env, proofO, ()) Q m := by
  dsimp only [lkSfCheckExprStd3RoSpec, lkSfCheckExprStd3Spec, lkSfStd3RoSpecs, lkCps]
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0]; exact hOut 0#32 regs m hm
  rw [ite_eq_right h0]; have ⟨hrt0, henv0⟩ := not_or.mp h0
  obtain ⟨R0, hmUp⟩ := envData.upEnv_zero (m := m) (R := MultiHeapInv rt regs live ⋆ Eq mObj ⋆ F)
    (by framecalc using hm)
  refine ⟨0#64, R0, hmUp, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  obtain ⟨pHdr, hpNe, hpEv, hpTagLe, hpNoLe, hpCellH, hpCellD⟩ := g4_roExpr_isPtr hExRo
  have hmObjAll : (Eq mObj ⋆ (MultiHeapInv rt regs live ⋆ envData.mem st env ⋆ F)) m := by
    framecalc using hm
  have hCellLift : ∀ {a v}, RoCell64 mObj a v → ∀ mX (RX : Mem 64 → Prop), (Eq mObj ⋆ RX) mX →
      ∃ R', (cell64 a v ⋆ R') mX := fun ⟨Rc, hmc⟩ mX RX hmX =>
    ⟨Rc ⋆ RX, by have h1 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmc) hmX; fperm h1⟩
  dsimp only [lkRoIsPtrSpec]
  have hpPtr : (proofO != 0#64 && (proofO &&& 1#64) == 0#64) = true := by
    simp [bne_iff_ne.mpr hpNe, hpEv]
  rw [hpPtr, ite_eq_left rfl]
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  -- `lkRoExprIsGroundSpec` via `lkDecodeRoCell64_sep_of_off` (off ∈ [8, 40])!
  have hOffBnd : 8 ≤ (8#64 + ((hdrNumObjs pHdr).setWidth 64 <<< (3 : BitVec 64))).toNat ∧
      (8#64 + ((hdrNumObjs pHdr).setWidth 64 <<< (3 : BitVec 64))).toNat + 8 ≤ 2 ^ 64 := by
    have hsh : ((hdrNumObjs pHdr).setWidth 64 <<< (3 : BitVec 64)).toNat =
        (hdrNumObjs pHdr).toNat * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hsh, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hpCellD' : RoCell64 mObj
      (proofO + (8#64 + ((hdrNumObjs pHdr).setWidth 64 <<< (3 : BitVec 64)))) ex.data := by
    rwa [← BitVec.add_assoc]
  obtain ⟨R2, hm2CellsObj⟩ := lkDecodeRoCell64_sep_of_off hOffBnd.1 hOffBnd.2 hpCellH hpCellD'
  have hm2Cells : (cell64 proofO pHdr ⋆
      cell64 (proofO + 8#64 + ((hdrNumObjs pHdr).setWidth 64 <<< (3 : BitVec 64))) ex.data ⋆
      (R2 ⋆ (MultiHeapInv rt regs live ⋆ envData.mem st env ⋆ F))) m := by
    rw [← BitVec.add_assoc] at hm2CellsObj
    have h1 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hm2CellsObj) hmObjAll
    framecalc using h1
  refine Or.inr (Or.inr ⟨pHdr, ex.data, _, hpNe, hpEv, hm2Cells, hpTagLe, ?_⟩)
  by_cases hgnd : exprDataIsGround ex.data = false
  · rw [hgnd]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hOut 0#32 regs m hm
  have hgndT : exprDataIsGround ex.data = true := by cases h : exprDataIsGround ex.data <;> simp_all
  rw [hgndT]; simp only [↓reduceIte, show ¬ ((1#32 : BitVec 32) = 0#32) by decide]
  -- Environment lookup helpers for fast-path and DFS
  have hEnvCleanValid : ∀ mX (RX : Mem 64 → Prop), (envData.mem st env ⋆ RX) mX →
      ∀ (K : Post [i32]), (∀ cv, (cv = 0#32 ∨ cv = 1#32) → K (cv, ()) mX) →
        lkCps lkEnvCleanValidSpec (env, ()) K mX := by
    intro mX RX hmX K hK; dsimp only [lkEnvCleanValidSpec, lkCps]; rw [ite_eq_right henv0]
    obtain ⟨Rem, hmES, _⟩ := g4_envData_split_cells hmX
    refine ⟨0#64, _, by framecalc using hmES, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    refine ⟨envData.qi, _, by framecalc using hmES, ?_⟩
    by_cases hc : (envData.qi &&& 0x100#32) ≠ 0#32
    · rw [ite_eq_left hc]; exact hK 1#32 (Or.inr rfl)
    · rw [ite_eq_right hc]; exact hK 0#32 (Or.inl rfl)
  have hEnvIsClean : ∀ (nmP : BitVec 64) (rnm : RoNameVal) (mX : Mem 64) (RX : Mem 64 → Prop),
      RoName mObj nmP rnm → (Eq mObj ⋆ envData.mem st env ⋆ RX) mX →
      ∀ (K : Post [i32]), (∀ icl, (icl = 0#32 ∨ icl = 1#32) → K (icl, ()) mX) →
        lkCps lkEnvIsEntryCleanRoSpec (0#64, env, nmP, ()) K mX := by
    intro nmP rnm mX RX hnmRo hmX K hK; dsimp only [lkEnvIsEntryCleanRoSpec, lkCps]
    refine hEnvCleanValid mX (Eq mObj ⋆ RX) (by framecalc using hmX) _ fun cv _ => ?_
    by_cases hc0 : cv = 0#32; · rw [ite_eq_left hc0]; exact hK 0#32 (Or.inl rfl)
    rw [ite_eq_right hc0]; dsimp only [lkEnvFindEntryStateRoSpec, lkCps]
    by_cases hnm0 : env = 0#64 ∨ nmP = 0#64; · rw [ite_eq_left hnm0]; exact hK 0#32 (Or.inl rfl)
    rw [ite_eq_right hnm0]
    obtain ⟨Rem, hmES, _⟩ :=
      g4_envData_split_cells (by framecalc using hmX : (envData.mem st env ⋆ _) mX)
    refine ⟨0#64, _, by framecalc using hmES, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    refine ⟨envData.es, envData.cap, _, by framecalc using hmES, ?_⟩
    by_cases hce : envData.cap = 0#64 ∨ envData.es = 0#64
    · rw [ite_eq_left hce]; exact hK 0#32 (Or.inl rfl)
    rw [ite_eq_right hce]; have ⟨_, hesNe⟩ := not_or.mp hce
    obtain ⟨_, hpow, hcapLt, hslLen, ⟨_, htok, _⟩, hSlotsOk⟩ := hEnvSafe.2.2 hesNe
    have hmSl : ∃ Rs, (lkEnvSlots envData.es envData.slots ⋆ Rs) mX := by
      obtain ⟨mE, mR, huE, hdE, hE, hR⟩ := sep_iff.mp (by fperm hmX : (envData.mem st env ⋆ _) mX)
      unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hesNe, htok] at hE
      have h1 := sep_iff.mpr ⟨mE, mR, huE, hdE, hE.2.2, hR⟩; exact ⟨_, by framecalc using h1⟩
    obtain ⟨Rs, hmSl⟩ := hmSl
    refine ⟨mObj, envData.slots, rnm, Rs, envData.mem st env ⋆ RX, hpow, hcapLt, hslLen, hmSl,
      by fperm hmX, hnmRo,
      fun s hs hst => let ⟨snm, hsnm⟩ := (hSlotsOk s hs hst).1
        ⟨lkNameToRo snm, lkDecodeObjsRo_roName hRo hsnm.2⟩,
      fun stW => by
        by_cases hbit : (stW &&& 0x0000000100000000#64) ≠ 0#64
        · rw [ite_eq_left hbit]; exact hK 1#32 (Or.inr rfl)
        · rw [ite_eq_right hbit]; exact hK 0#32 (Or.inl rfl)⟩
  have hEnvFind : ∀ (nmP : BitVec 64) (rnm : RoNameVal) (mX : Mem 64) (RX : Mem 64 → Prop),
      RoName mObj nmP rnm → (Eq mObj ⋆ envData.mem st env ⋆ RX) mX →
      ∀ (K : Post [i64]), K (0#64, ()) mX →
        (∀ ciP (ciVal : LkConstInfo), LiveCInfoIn st.1 ciP ciVal → lkConstInfoNamesDepthOk ciVal →
          K (ciP, ()) mX) →
        lkCps lkSfEnvFindLocalRoSpec (0#64, env, nmP, ()) K mX := by
    intro nmP rnm mX RX hnmRo hmX K hK0 hKci; dsimp only [lkSfEnvFindLocalRoSpec, lkCps]
    by_cases hnm0 : env = 0#64 ∨ nmP = 0#64; · rw [ite_eq_left hnm0]; exact hK0
    rw [ite_eq_right hnm0]
    obtain ⟨Rem, hmES, _⟩ :=
      g4_envData_split_cells (by framecalc using hmX : (envData.mem st env ⋆ _) mX)
    refine ⟨envData.es, envData.cap, _, by framecalc using hmES, ?_⟩
    by_cases hloc : envData.cap ≠ 0#64 ∧ envData.es ≠ 0#64
    · rw [ite_eq_left hloc]
      obtain ⟨_, hpow, hcapLt, hslLen, ⟨_, htok, _⟩, hSlotsOk⟩ := hEnvSafe.2.2 hloc.2
      have hmSl : ∃ Rs, (lkEnvSlots envData.es envData.slots ⋆ Rs) mX := by
        obtain ⟨mE, mR, huE, hdE, hE, hR⟩ := sep_iff.mp (by fperm hmX : (envData.mem st env ⋆ _) mX)
        unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hloc.2, htok] at hE
        have h1 := sep_iff.mpr ⟨mE, mR, huE, hdE, hE.2.2, hR⟩; exact ⟨_, by framecalc using h1⟩
      obtain ⟨Rs, hmSl⟩ := hmSl
      refine ⟨mObj, envData.slots, rnm, Rs, envData.mem st env ⋆ RX, hpow, hcapLt, hslLen, hmSl,
      by fperm hmX, hnmRo,
        fun s hs hst => let ⟨snm, hsnm⟩ := (hSlotsOk s hs hst).1
          ⟨lkNameToRo snm, lkDecodeObjsRo_roName hRo hsnm.2⟩,
        hK0, fun s hs hst => let ⟨ciVal, hciD, hciDep⟩ := (hSlotsOk s hs hst).2
          hKci s.cinfo ciVal hciD.2 hciDep⟩
    · rw [ite_eq_right hloc]; exact hK0
  -- Slow path: `malloc(13408)` → `scan_expr_stk` → `g4_std3_seed_loop` → `g4_std3_dfs_loop`!
  have hSlow :
      lkCps c0MheapMallocSpec (rt, 13408#64, ()) (fun (raw, ()) m3 =>
        if raw = 0#64 then Q (0#32, ()) m3
        else ∃ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 : BitVec 64) (Rs : Mem 64 → Prop),
          (lkSfPgScratchMem raw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 ⋆ cell64 (raw + 80#64) e0 ⋆ Rs) m3 ∧
          ∀ m4, (lkSfPgScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64) 128#64 0#64
              65536#64 (raw + 3152#64) 128#64 65536#64 ⋆ cell64 (raw + 80#64) proofO ⋆ Rs) m4 →
            lkCps lkRoScanExprStkSpec (raw, 0x00000F0000000000#64, 0#64, ()) (fun (steps0, ()) m5 =>
              ∃ (esp : BitVec 64) (R5 : Mem 64 → Prop), (cell64 (raw + 16#64) esp ⋆ R5) m5 ∧
              let kFreeFail (mF : Mem 64) : Prop :=
                lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (0#32, ()) m6) mF
              let kFin : Post [i32] := fun (ok, ()) mF =>
                lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mF
              if esp ≠ 0#64 then kFreeFail m5
              else ∃ (seedFuel : Nat), lkSfSeedLoopSpec raw seedFuel 0#64 0#64 0#64 m5 kFreeFail
                (fun sl0 ds0 m6 => ∃ (dfsFuel : Nat),
                  lkSfDfsLoopSpec lkSfStd3RoSpecs env raw dfsFuel steps0 sl0 ds0 m6 kFin))
              m4) m := by
    refine g4_mheap_malloc_free_le64 (by framecalc using hm)
      (fun regs' m3 hm3 => by
        dsimp only; rw [ite_eq_left rfl]; exact hOut 0#32 regs' m3 (by framecalc using hm3))
      fun raw cap regs' m3 hraw0 _ _ _ hm3 hFree => ?_
    dsimp only; rw [ite_eq_right hraw0]
    have hsp1 := g4_region_split (a := raw) (n₁ := 80) (n₂ := 13328) (by decide)
      (by fperm hm3 : (region raw (80 + 13328) ⋆ _) m3)
    have hsp2 := g4_region_split (a := raw + 80#64) (n₁ := 2048) (n₂ := 11280) (by decide)
      (by fperm hsp1 : (region (raw + 80#64) (2048 + 11280) ⋆ _) m3)
    have hsp3 := g4_region_split (a := raw + 2128#64) (n₁ := 1024) (n₂ := 10256) (by decide)
      (by rw [show raw + 80#64 + 2048#64 = raw + 2128#64 by bv_omega] at hsp2
          fperm hsp2 : (region (raw + 2128#64) (1024 + 10256) ⋆ _) m3)
    have hsp4 := g4_region_split (a := raw + 3152#64) (n₁ := 2048) (n₂ := 8208) (by decide)
      (by rw [show raw + 2128#64 + 1024#64 = raw + 3152#64 by bv_omega] at hsp3
          fperm hsp3 : (region (raw + 3152#64) (2048 + 8208) ⋆ _) m3)
    have hsp5 := g4_region_split (a := raw + 5200#64) (n₁ := 2048) (n₂ := 6160) (by decide)
      (by rw [show raw + 3152#64 + 2048#64 = raw + 5200#64 by bv_omega] at hsp4
          fperm hsp4 : (region (raw + 5200#64) (2048 + 6160) ⋆ _) m3)
    have hsp6 := g4_region_split (a := raw + 7248#64) (n₁ := 2048) (n₂ := 4112) (by decide)
      (by rw [show raw + 5200#64 + 2048#64 = raw + 7248#64 by bv_omega] at hsp5
          fperm hsp5 : (region (raw + 7248#64) (2048 + 4112) ⋆ _) m3)
    have hsp7 := g4_region_split (a := raw + 9296#64) (n₁ := 4096) (n₂ := 16) (by decide)
      (by rw [show raw + 7248#64 + 2048#64 = raw + 9296#64 by bv_omega] at hsp6
          fperm hsp6 : (region (raw + 9296#64) (4096 + 16) ⋆ _) m3)
    rw [show raw + 9296#64 + 4096#64 = raw + 13392#64 by bv_omega] at hsp7
    obtain ⟨wsSc, hwsScL, hmA⟩ := g4_region_split_u64s (m := m3) (base := raw) (n := 10)
      (by decide) (by framecalc using hsp7)
    obtain ⟨wsStk, hwsStkL, hmB⟩ := g4_region_split_u64s (m := m3) (base := raw + 80#64) (n := 256)
      (by decide) (by framecalc using hmA)
    obtain ⟨wsVis, hwsVisL, hmC⟩ :=
      g4_region_split_u64s (m := m3) (base := raw + 2128#64) (n := 128) (by decide)
        (by framecalc using hmB)
    obtain ⟨wsWl, hwsWlL, hmD⟩ := g4_region_split_u64s (m := m3) (base := raw + 3152#64) (n := 256)
      (by decide) (by framecalc using hmC)
    obtain ⟨wsSn, hwsSnL, hmE⟩ := g4_region_split_u64s (m := m3) (base := raw + 5200#64) (n := 256)
      (by decide) (by framecalc using hmD)
    obtain ⟨wsSs, hwsSsL, hmF⟩ := g4_region_split_u64s (m := m3) (base := raw + 7248#64) (n := 256)
      (by decide) (by framecalc using hmE)
    obtain ⟨wsDs, hwsDsL, hmG⟩ := g4_region_split_u64s (m := m3) (base := raw + 9296#64) (n := 512)
      (by decide) (by framecalc using hmF)
    obtain ⟨wsTail, hwsTailL, hmH⟩ :=
      g4_region_split_u64s (m := m3) (base := raw + 13392#64) (n := 2) (by decide)
        (by framecalc using hmG)
    rcases wsSc with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ |
      ⟨s8, _ | ⟨s9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hwsScL)
    rcases wsStk with _ | ⟨e0, stkTl⟩; · simp at hwsStkL
    rcases wsTail with _ | ⟨sdS0, _ | ⟨sdD0, _ | _⟩⟩ <;> try (simp at hwsTailL)
    simp only [array64, sep_emp, BitVec.add_assoc] at hmH
    let FRest : Mem 64 → Prop :=
      MultiHeapInv rt regs' (live.insert raw cap) ⋆
      region (raw + 13408#64) (cap - 13408) ⋆ envData.mem st env ⋆ F
    have hFreeScratch : ∀ (ok : BitVec 32) (espA vlA : BitVec 64)
        (stkA visA wlA snA ssA dsA : List (BitVec 64)) (sdS sdD : BitVec 64) (mX : Mem 64),
        stkA.length = 256 → visA.length = 128 → wlA.length = 256 →
        snA.length = 256 → ssA.length = 256 → dsA.length = 512 →
        (Eq mObj ⋆
         proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
           (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
         array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
         array64 (raw + 9296#64) dsA ⋆ cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆
         FRest) mX →
        lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mX := by
      intro ok espA vlA stkA visA wlA snA ssA dsA sdS sdD mX h1 h2 h3 h4 h5 h6 hmX
      unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hmX
      have hrSc : (region raw 80 ⋆ _) mX := g4_array64_to_region (m := mX) (by simp)
        (show (array64 raw [raw + 80#64, 256#64, espA, raw + 2128#64, 128#64, vlA, 65536#64,
          raw + 3152#64, 128#64, 65536#64] ⋆ _) mX by
          simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hmX)
      have hrStk := g4_array64_to_region (m := mX) (a := raw + 80#64) (vs := stkA) (by omega)
        (by framecalc using hrSc); rw [h1] at hrStk
      have hrVis := g4_array64_to_region (m := mX) (a := raw + 2128#64) (vs := visA) (by omega)
        (by framecalc using hrStk); rw [h2] at hrVis
      have hrWl := g4_array64_to_region (m := mX) (a := raw + 3152#64) (vs := wlA) (by omega)
        (by framecalc using hrVis); rw [h3] at hrWl
      have hrSn := g4_array64_to_region (m := mX) (a := raw + 5200#64) (vs := snA) (by omega)
        (by framecalc using hrWl); rw [h4] at hrSn
      have hrSs := g4_array64_to_region (m := mX) (a := raw + 7248#64) (vs := ssA) (by omega)
        (by framecalc using hrSn); rw [h5] at hrSs
      have hrDs := g4_array64_to_region (m := mX) (a := raw + 9296#64) (vs := dsA) (by omega)
        (by framecalc using hrSs); rw [h6] at hrDs
      have hrTl : (region (raw + 13392#64) 16 ⋆ _) mX := g4_array64_to_region (m := mX) (by simp)
        (show (array64 (raw + 13392#64) [sdS, sdD] ⋆ _) mX by
          simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hrDs)
      have hm7 := g4_region_merge (a := raw + 9296#64) (n₁ := 4096) (n₂ := 16) (by decide)
        (by rw [show raw + 9296#64 + 4096#64 = raw + 13392#64 by bv_omega]; fperm hrTl)
      have hm6 := g4_region_merge (a := raw + 7248#64) (n₁ := 2048) (n₂ := 4112) (by decide)
        (by rw [show raw + 7248#64 + 2048#64 = raw + 9296#64 by bv_omega]; fperm hm7)
      have hm5 := g4_region_merge (a := raw + 5200#64) (n₁ := 2048) (n₂ := 6160) (by decide)
        (by rw [show raw + 5200#64 + 2048#64 = raw + 7248#64 by bv_omega]; fperm hm6)
      have hm4 := g4_region_merge (a := raw + 3152#64) (n₁ := 2048) (n₂ := 8208) (by decide)
        (by rw [show raw + 3152#64 + 2048#64 = raw + 5200#64 by bv_omega]; fperm hm5)
      have hm3' := g4_region_merge (a := raw + 2128#64) (n₁ := 1024) (n₂ := 10256) (by decide)
        (by rw [show raw + 2128#64 + 1024#64 = raw + 3152#64 by bv_omega]; fperm hm4)
      have hm2' := g4_region_merge (a := raw + 80#64) (n₁ := 2048) (n₂ := 11280) (by decide)
        (by rw [show raw + 80#64 + 2048#64 = raw + 2128#64 by bv_omega]; fperm hm3')
      have hm1' := g4_region_merge (a := raw) (n₁ := 80) (n₂ := 13328) (by decide) (by fperm hm2')
      refine hFree _ mX (Eq mObj ⋆ envData.mem st env ⋆ F)
        (by framecalc using hm1') fun regs'' m6 hm6' =>
        hOut ok regs'' m6 (by framecalc using hm6')
    refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, e0,
      array64 (raw + 80#64 + 8#64) stkTl ⋆ array64 (raw + 2128#64) wsVis ⋆
        array64 (raw + 3152#64) wsWl ⋆ array64 (raw + 5200#64) wsSn ⋆
        array64 (raw + 7248#64) wsSs ⋆ array64 (raw + 9296#64) wsDs ⋆
        cell64 (raw + 13392#64) sdS0 ⋆ cell64 (raw + 13400#64) sdD0 ⋆ Eq mObj ⋆ FRest,
      by unfold lkSfPgScratchMem lkSfWorklistMem; dsimp only [FRest]; framecalc using hmH,
      fun m4 hm4 => ?_⟩
    have hm4pg : (Eq mObj ⋆ proofGateScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64)
        128#64 0#64 65536#64 (raw + 3152#64) 128#64 65536#64 (proofO :: stkTl) wsVis wsWl ⋆
        array64 (raw + 5200#64) wsSn ⋆ array64 (raw + 7248#64) wsSs ⋆
        array64 (raw + 9296#64) wsDs ⋆ cell64 (raw + 13392#64) sdS0 ⋆ cell64 (raw + 13400#64) sdD0 ⋆
        FRest) m4 := by
      unfold proofGateScratchMem proofGateScratchHdrMem worklistMem
      unfold lkSfPgScratchMem lkSfWorklistMem at hm4
      have hArrStk : array64 (raw + 80#64) (proofO :: stkTl) =
          (cell64 (raw + 80#64) proofO ⋆ array64 (raw + 80#64 + 8#64) stkTl) := rfl
      rw [hArrStk]; framecalc using hm4
    refine ⟨mObj, raw + 80#64, 256#64, 1#64, raw + 2128#64, 128#64, 0#64, 65536#64,
      raw + 3152#64, 128#64, 65536#64, proofO :: stkTl, wsVis, wsWl, [ex], [],
      array64 (raw + 5200#64) wsSn ⋆ array64 (raw + 7248#64) wsSs ⋆ array64 (raw + 9296#64) wsDs ⋆
        cell64 (raw + 13392#64) sdS0 ⋆ cell64 (raw + 13400#64) sdD0 ⋆ FRest,
      by simpa using hwsStkL, by decide, hwsVisL, by decide, hwsWlL, by decide, by decide,
      ⟨by simp, rfl, fun k p eX hk hp heX => by
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp heX
          subst hp; subst heX; exact ⟨hExRo, hProofDep⟩
        | succ _ => simp at hk⟩,
      ⟨Nat.zero_le _, rfl, fun k _ _ hk => by simp at hk⟩,
      by framecalc using hm4pg,
      fun steps0 esp0 vl0 stk1 vis1 wl1 visNms1 m5 hstk1L hvis1L hwl1L _ hst0Le hVisOk1 _ _
        hm5 => ?_⟩
    have hm5' : (Eq mObj ⋆
        proofGateScratchMem raw (raw + 80#64) 256#64 esp0 (raw + 2128#64) 128#64 vl0 65536#64
          (raw + 3152#64) 128#64 65536#64 stk1 vis1 wl1 ⋆
        array64 (raw + 5200#64) wsSn ⋆ array64 (raw + 7248#64) wsSs ⋆
        array64 (raw + 9296#64) wsDs ⋆ cell64 (raw + 13392#64) sdS0 ⋆ cell64 (raw + 13400#64) sdD0 ⋆
        FRest) m5 := by framecalc using hm5
    refine ⟨esp0, _, by
      unfold proofGateScratchMem proofGateScratchHdrMem at hm5'; framecalc using hm5', ?_⟩
    by_cases hesp : esp0 ≠ 0#64
    · rw [ite_eq_left hesp]
      exact hFreeScratch 0#32 esp0 vl0 stk1 vis1 wl1 wsSn wsSs wsDs sdS0 sdD0 m5
        (by rw [hstk1L]; simpa using hwsStkL) (by omega) (by omega) hwsSnL hwsSsL hwsDsL hm5'
    rw [ite_eq_right hesp]
    refine ⟨vl0.toNat, ?_⟩
    unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hm5'
    let FSeedRest : Mem 64 → Prop :=
      cell64 raw (raw + 80#64) ⋆ cell64 (raw + 8#64) 256#64 ⋆ cell64 (raw + 16#64) esp0 ⋆
      cell64 (raw + 24#64) (raw + 2128#64) ⋆ cell64 (raw + 32#64) 128#64 ⋆
      cell64 (raw + 48#64) 65536#64 ⋆ cell64 (raw + 56#64) (raw + 3152#64) ⋆
      cell64 (raw + 64#64) 128#64 ⋆ cell64 (raw + 72#64) 65536#64 ⋆
      array64 (raw + 80#64) stk1 ⋆ array64 (raw + 3152#64) wl1 ⋆
      cell64 (raw + 13392#64) sdS0 ⋆ cell64 (raw + 13400#64) sdD0 ⋆ FRest
    refine g4_std3_seed_loop (FRest := FSeedRest) (by omega) hVisOk1 hwsSnL hwsSsL hwsDsL
      (by dsimp only [FSeedRest]; framecalc using hm5')
      fun sl0 ds0 sn1 ss1 ds1 m6 hInv1 hm6 => ⟨65537 - steps0.toNat, ?_⟩
    refine g4_std3_dfs_loop hRo
      (fun nmP rnm mX P hnm hmX K hK => hEnvIsClean nmP rnm mX
        (P ⋆ MultiHeapInv rt regs' (live.insert raw cap) ⋆
         region (raw + 13408#64) (cap - 13408) ⋆ F) hnm
        (by dsimp only [FRest] at hmX; framecalc using hmX) K hK)
      (fun nmP rnm mX P hnm hmX K hK0 hKci => hEnvFind nmP rnm mX
        (P ⋆ MultiHeapInv rt regs' (live.insert raw cap) ⋆
         region (raw + 13408#64) (cap - 13408) ⋆ F) hnm
        (by dsimp only [FRest] at hmX; framecalc using hmX) K hK0 hKci)
      hFreeScratch (65537 - steps0.toNat) steps0 sl0 ds0 esp0 vl0 sdS0 sdD0
      stk1 vis1 wl1 sn1 ss1 ds1 m6 hst0Le (Nat.le_refl _) (by rw [hstk1L]; simpa using hwsStkL)
      (by omega) (by omega) hInv1
      (by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem
          dsimp only [FSeedRest] at hm6; framecalc using hm6)
  -- Fast-path O(1) clean-bit check!
  refine hEnvCleanValid m _ (by framecalc using hm) _ fun cv _ => ?_
  by_cases hcv : cv = 0#32; · rw [ite_eq_left hcv]; exact hSlow
  rw [ite_eq_right hcv]
  obtain ⟨Rh0, hmH0⟩ := hCellLift hpCellH m _ hmObjAll
  refine Or.inr (Or.inr ⟨pHdr, Rh0, hpNe, hpEv, hmH0, ?_⟩)
  dsimp only
  by_cases hpt : hdrTag pHdr ≠ 4#32; · rw [ite_eq_left hpt]; exact hSlow
  rw [ite_eq_right hpt]
  have hpt4 : hdrTag pHdr = 4#32 := Classical.not_not.mp hpt
  cases ex with
  | const _ hnm _ =>
    rcases hExRo with ⟨np0, usp0, _, hcNp, hcUsp, hNm0, _⟩
    obtain ⟨Ru, hmu⟩ := hCellLift hcUsp m _ hmObjAll
    refine ⟨usp0, Ru,
      by simpa [show proofO + 8#64 + 8#64 = proofO + 16#64 by bv_omega] using hmu, ?_⟩
    dsimp only
    by_cases hpu : usp0 ≠ 1#64; · rw [ite_eq_left hpu]; exact hSlow
    rw [ite_eq_right hpu]
    obtain ⟨Rn, hmn⟩ := hCellLift hcNp m _ hmObjAll
    refine ⟨np0, Rn, by simpa using hmn, ?_⟩
    refine hEnvIsClean np0 hnm m _ hNm0 (by framecalc using hmObjAll) _ fun icl _ => ?_
    by_cases hic : icl ≠ 0#32
    · rw [ite_eq_left hic]; exact hOut 1#32 regs m hm
    · rw [ite_eq_right hic]; exact hSlow
  | bvar _ _ | fvar _ _ | mvar _ _ | sort _ _ | app _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _
  | letE _ _ _ _ _ _ | lit _ _ | mdata _ _ | proj _ _ _ =>
    rw [g4_roExpr_hdrTag hExRo hpCellH] at hpt4; cases hpt4

/-- **Gate 3 Total No-UB Safety (`lkSfCheckExprStd3_decode_total_safe`):**
discharges REAL compiled `lkSfCheckExprStd3RoSpec` (`SF-E2c`'s `lk_sf_check_expr_std3`) over
`lkDecodeModel.inv` + `sfSafeEnvInv`, preserving `lkDecodeModel.inv`, `envData.mem`, `Eq mObj`,
and outer frame `F` across EVERY branch! -/
theorem lkSfCheckExprStd3_decode_total_safe
    {rt env proofO : BitVec 64} {ex : RoExprVal} {envData : LkDecodeEnvData}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnvSafe : sfSafeEnvInv st env envData)
    (hProofRo : ∀ mObj, LkDecodeObjsRo st.1 mObj → RoExpr mObj proofO ex)
    (hProofDep : roExprNamesDepthOk ex)
    (hm : (lkDecodeModel.inv rt st roots ⋆ envData.mem st env ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (m' : Mem 64),
      (lkDecodeModel.inv rt st roots ⋆ envData.mem st env ⋆ F) m' →
      Q (ok, ()) m') :
    lkCps lkSfCheckExprStd3RoSpec (rt, env, proofO, ()) Q m := by
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆ (envData.mem st env ⋆ F)) m)
  refine lkSfCheckExprStd3_mObj_total_safe hEnvSafe hRo (hProofRo mObj hRo) hProofDep
    (by framecalc using hmSp) fun ok regs' m' hm' =>
    hOut ok m' (by have h := hRepack regs' (envData.mem st env ⋆ F) m'
                     (by framecalc using hm'); fperm h)

/-! ## 4. Gate 4: Total Safety of `lk_sf_nb_recognize_trigger` over `lkDecodeModel.inv` -/

/-- Real compiled specs for the `5` `lk_sf_nb_recognize_trigger` helper layers. -/
@[expose] def lkSfNbStrEqSliceRealSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  lkSfNbStrEqSliceSpec ro lkRoIsPtrSpec lkRoObjTagSpec
@[expose] def lkSfNbRoNameEqDottedRealSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  lkSfNbRoNameEqDottedSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro)
@[expose] def lkSfNbTableFindRealSpec (ro : RoState) : Spec [i64, i64, i64] [i64] :=
  lkSfNbTableFindSpec ro (lkSfNbRoNameEqDottedRealSpec ro)
@[expose] def lkSfNbExtractArgsRealSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  lkSfNbExtractArgsSpec lkRoExtractNatLitSpec lkRoNatToU64Spec lkRoSizedBytesLenSpec
    lkRoIsPtrSpec lkRoExprIsGroundSpec
@[expose] def lkSfNbRecognizeTriggerRealSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  lkSfNbRecognizeTriggerSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec lkRoCtorGetSpec
    (lkSfNbTableFindRealSpec ro) lkSfNbExtractArgsRealSpec

/-- Read-only `.data.rel.ro` dispatch table realization of `bins : List VerifiedNativeBin` at
`tbl` inside `ro : RoState` (`40` B per `LkSfNativeBinEntry` plus dotted trigger UTF-8 bytes). -/
@[expose] def SfNativeBinTableRo (ro : RoState) (bins : List VerifiedNativeBin)
    (tbl : BitVec 64) : Prop :=
  bins.length ≤ 1024 ∧
  ∀ i (hi : i < bins.length),
    let bin := bins[i]'hi
    ∃ (e : NativeBinEntryVal) (trigBs : List UInt8) (Rro Rtr : Mem 64 → Prop),
      ro.codeAddr bin.fn = some e.fnPtr ∧
      e.maxWork = BitVec.ofNat 64 bin.maxWorkCap ∧
      e.outLen = 0#64 ∧
      trigBs.length = e.trigLen.toNat ∧ e.trigLen.toNat < 2 ^ 64 ∧
      (∀ m, (lkSfNativeBinEntryMem (tbl + BitVec.ofNat 64 (i * 40)) e ⋆ Rro)
        (roLoadMem ro.mem m)) ∧
      (∀ m, (bytes e.trigPtr trigBs ⋆ Rtr) (roLoadMem ro.mem m))

end

private theorem g4_findSegStart_le (bs : List UInt8) : ∀ n, findSegStartPure bs n ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold findSegStartPure; split
    · exact Nat.le_refl _
    · exact Nat.le_trans (g4_findSegStart_le bs k) (Nat.le_succ k)

private theorem g4_bytes_slice {s : BitVec 64} {bs : List UInt8} {a l : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hle : a + l ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) (hm : (bytes s bs ⋆ R) m) :
    ∃ Rs, ((bs.drop a).take l).length = l ∧
      (bytes (s + BitVec.ofNat 64 a) ((bs.drop a).take l) ⋆ Rs) m := by
  have h1 : bs = bs.take a ++ bs.drop a := (List.take_append_drop a bs).symm
  have h2 : bs.drop a = (bs.drop a).take l ++ (bs.drop a).drop l :=
    (List.take_append_drop l (bs.drop a)).symm
  have hla : (bs.take a).length = a := List.length_take_of_le (by omega)
  have hll : ((bs.drop a).take l).length = l := by simp [List.length_take, List.length_drop]; omega
  rw [h1, bytes_append_split s (bs.take a) (bs.drop a) a hla (by rw [← h1]; exact hfit)] at hm
  rw [h2, bytes_append_split (s + BitVec.ofNat 64 a) ((bs.drop a).take l) ((bs.drop a).drop l) l
    hll (by rw [← h2, List.length_drop]; omega)] at hm
  exact ⟨_, hll, by framecalc using hm⟩

private theorem g4_nb_roNameEqDotted_safe {ro : RoState} {mObj m : Mem 64}
    {nmPtr s len : BitVec 64} {rnm : RoNameVal} {bs : List UInt8} {R Rtr : Mem 64 → Prop}
    {K : Post [i32]}
    (hbsL : bs.length = len.toNat) (_hlenLt : len.toNat < 2 ^ 64)
    (hNm : RoName mObj nmPtr rnm) (hmObj : (Eq mObj ⋆ R) m)
    (hmRo : (bytes s bs ⋆ Rtr) (roLoadMem ro.mem m))
    (hK : ∀ eq : BitVec 32, (eq = 0#32 ∨ eq = 1#32) → K (eq, ()) m) :
    lkCps (lkSfNbRoNameEqDottedRealSpec ro) (nmPtr, s, len, ()) K m := by
  dsimp only [lkSfNbRoNameEqDottedRealSpec, lkSfNbRoNameEqDottedSpec, lkCps]
  by_cases h0 : s = 0#64 ∨ len = 0#64; · rw [ite_eq_left h0]; exact hK 0#32 (Or.inl rfl)
  rw [ite_eq_right h0]
  have hLift64 : ∀ {a v}, RoCell64 mObj a v → ∃ R', (cell64 a v ⋆ R') m := fun ⟨Rc, hmc⟩ =>
    ⟨Rc ⋆ R, by have h1 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmc) hmObj; fperm h1⟩
  have hlp : ∀ (rem : Nat) (nmP pos : BitVec 64) (rn : RoNameVal),
      pos.toNat ≤ bs.length → RoName mObj nmP rn →
      lkSfNbRoNameEqLoopSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
        (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro) s rem nmP pos m K := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _; exact hK 0#32 (Or.inl rfl)
    | succ r ih =>
      intro nmP pos rn hple hrn; dsimp only [lkSfNbRoNameEqLoopSpec, lkRoIsPtrSpec, lkCps]
      cases rn with
      | anon =>
        rw [hrn]; simp only [show ((1#64 : BitVec 64) != 0#64 && (1#64 &&& 1#64) == 0#64) = false
          by decide, Bool.false_eq_true, ↓reduceIte]; exact hK 0#32 (Or.inl rfl)
      | num pre _ _ =>
        rcases hrn with ⟨hdr, _, _, hne, hev, ht, hcH, _⟩
        rw [show (nmP != 0#64 && (nmP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
          ite_eq_left rfl]
        rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rh, hmh⟩ := hLift64 hcH
        refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
        rw [ht, ite_eq_left (by decide)]; exact hK 0#32 (Or.inl rfl)
      | str pre sBs _ =>
        rcases hrn with ⟨hdr, preP, strP, hne, hev, ht, hcH, hcPre, hcStr, _, hPreRo, hStrRo⟩
        rw [show (nmP != 0#64 && (nmP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
          ite_eq_left rfl]
        rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rh, hmh⟩ := hLift64 hcH
        refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
        rw [ht, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
        refine ⟨bs, Rtr, hple, by omega, hmRo, ?_⟩; dsimp only
        let segStart : BitVec 64 := BitVec.ofNat 64 (findSegStartPure bs pos.toNat)
        have hssLe : findSegStartPure bs pos.toNat ≤ pos.toNat := g4_findSegStart_le bs pos.toNat
        have hssTn : segStart.toNat = findSegStartPure bs pos.toNat := by
          dsimp only [segStart]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases hsl0 : pos - segStart = 0#64
        · rw [ite_eq_left hsl0]; exact hK 0#32 (Or.inl rfl)
        rw [ite_eq_right hsl0]
        obtain ⟨Rst, hmst⟩ := hLift64 hcStr
        refine ⟨strP, Rst,
          by simpa [show nmP + 8#64 + 8#64 = nmP + 16#64 by bv_omega] using hmst, ?_⟩
        dsimp only [lkSfNbStrEqSliceRealSpec, lkSfNbStrEqSliceSpec, lkRoIsPtrSpec, lkCps]
        by_cases hmax : pos - segStart = 0xFFFFFFFFFFFFFFFF#64
        · rw [ite_eq_left hmax]; rw [ite_eq_left rfl]; exact hK 0#32 (Or.inl rfl)
        rw [ite_eq_right hmax]
        rcases hStrRo with ⟨sHdr, hsNe, hsEv, hsTag, hsLen, hsCellH, hsCellSz, hsBytes⟩
        rw [show (strP != 0#64 && (strP &&& 1#64) == 0#64) = true by
            simp [bne_iff_ne.mpr hsNe, hsEv], ite_eq_left rfl]
        rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rsh, hmsh⟩ := hLift64 hsCellH
        refine Or.inr (Or.inr ⟨sHdr, Rsh, hsNe, hsEv, hmsh, ?_⟩); dsimp only
        rw [hsTag, ite_eq_right (by decide : ¬ (249#32 : BitVec 32) ≠ 249#32)]
        obtain ⟨Rsz, hmsz⟩ := hLift64 hsCellSz
        refine ⟨BitVec.ofNat 64 sBs.length, Rsz, hmsz, ?_⟩
        have hCont : ∀ eq : BitVec 32, (eq = 0#32 ∨ eq = 1#32) →
            (if eq = 0#32 then K (0#32, ()) m
             else lkCps lkRoCtorGetSpec (nmP, 0#32, ()) (fun (pre', ()) m6 =>
               if segStart = 0#64 then K (if pre' = 1#64 then 1#32 else 0#32, ()) m6
               else if segStart - 1#64 = 0#64 then K (0#32, ()) m6
               else lkSfNbRoNameEqLoopSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
                 (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro) s r pre'
                 (segStart - 1#64) m6 K) m) := by
          intro eq heq; rcases heq with rfl | rfl
          · rw [ite_eq_left rfl]; exact hK 0#32 (Or.inl rfl)
          · rw [ite_eq_right (by decide)]
            obtain ⟨Rpr, hmpr⟩ := hLift64 hcPre
            refine ⟨preP, Rpr, by simpa using hmpr, ?_⟩; dsimp only
            by_cases hss0 : segStart = 0#64
            · rw [ite_eq_left hss0]
              by_cases hp1 : preP = 1#64
              · rw [ite_eq_left hp1]; exact hK 1#32 (Or.inr rfl)
              · rw [ite_eq_right hp1]; exact hK 0#32 (Or.inl rfl)
            rw [ite_eq_right hss0]
            by_cases hp0 : segStart - 1#64 = 0#64
            · rw [ite_eq_left hp0]; exact hK 0#32 (Or.inl rfl)
            rw [ite_eq_right hp0]
            have hssPos : 0 < segStart.toNat :=
              Classical.byContradiction fun h0 => hss0 (BitVec.eq_of_toNat_eq (by simp; omega))
            have hsm1 : (segStart - 1#64).toNat = segStart.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega)]; rfl
            exact ih preP (segStart - 1#64) pre (by omega) hPreRo
        by_cases hszNe : BitVec.ofNat 64 sBs.length ≠ pos - segStart + 1#64
        · rw [ite_eq_left hszNe]; exact hCont 0#32 (Or.inl rfl)
        rw [ite_eq_right hszNe]
        have hszEq : BitVec.ofNat 64 sBs.length = pos - segStart + 1#64 :=
          Classical.not_not.mp hszNe
        have hslTn : (pos - segStart).toNat = pos.toNat - segStart.toNat := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
        have hslLtMax : (pos - segStart).toNat + 1 < 2 ^ 64 := by
          have hne : (pos - segStart).toNat ≠ 2 ^ 64 - 1 := fun heq =>
            hmax (BitVec.eq_of_toNat_eq (by rw [heq]; rfl))
          have hlt := (pos - segStart).isLt; omega
        have hsBsLen : sBs.length = (pos - segStart).toNat + 1 := by
          have ht := congrArg BitVec.toNat hszEq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsLen, BitVec.toNat_add,
            show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hslLtMax] at ht
          exact ht
        obtain ⟨Rdb, hmdb⟩ := hsBytes
        have hmdb' : (bytes (strP + 32#64) sBs ⋆ (Rdb ⋆ R)) m := by
          have h1 := sep_mono (P := Eq mObj)
            (fun _ heq => heq ▸ (show (bytes (strP + 32#64) sBs ⋆ Rdb) mObj from hmdb)) hmObj
          fperm h1
        obtain ⟨Rsl, hslL, hmsl⟩ := g4_bytes_slice (a := segStart.toNat)
          (l := (pos - segStart).toNat) (by omega) (by omega) hmRo
        rw [BitVec.ofNat_toNat] at hmsl
        refine ⟨sBs, (bs.drop segStart.toNat).take (pos - segStart).toNat, Rdb ⋆ R, Rsl,
          hsBsLen, hslL, hmdb', hmsl, ?_⟩
        by_cases heqB : sBs = (bs.drop segStart.toNat).take (pos - segStart).toNat ++ [0]
        · rw [ite_eq_left heqB]; exact hCont 1#32 (Or.inr rfl)
        · rw [ite_eq_right heqB]; exact hCont 0#32 (Or.inl rfl)
  exact hlp 64 nmPtr len rnm (by omega) hNm

private theorem g4_nb_tableFind_safe {ro : RoState} {bins : List VerifiedNativeBin}
    {tbl hNmP : BitVec 64} {hNm : LkName} {H : LkHeapMap} {mObj m : Mem 64} {R : Mem 64 → Prop}
    {K : Post [i64]}
    (hTbl : SfNativeBinTableRo ro bins tbl) (hRo : LkDecodeObjsRo H mObj)
    (hNmLive : LiveNameIn H hNmP hNm) (hmObj : (Eq mObj ⋆ R) m)
    (hKMiss : K (BitVec.ofNat 64 bins.length, ()) m)
    (hKHit : ∀ (i : Nat), i < bins.length → K (BitVec.ofNat 64 i, ()) m) :
    lkCps (lkSfNbTableFindRealSpec ro) (tbl, BitVec.ofNat 64 bins.length, hNmP, ()) K m := by
  have hLenLe : bins.length ≤ 1024 := hTbl.1
  let es : List NativeBinEntryVal :=
    (List.finRange bins.length).map fun idx => (hTbl.2 idx.val idx.isLt).choose
  have hesLen : es.length = (BitVec.ofNat 64 bins.length).toNat := by
    simp [es, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bins.length < 2 ^ 64)]
  refine ⟨es, hesLen, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, ?_⟩
  have hlp : ∀ (n idx : Nat), bins.length - idx ≤ n → idx ≤ bins.length →
      lkSfNbTableFindLoopSpec ro (lkSfNbRoNameEqDottedRealSpec ro) tbl
        (BitVec.ofNat 64 bins.length) hNmP idx (es.drop idx) m K := by
    intro n; induction n with
    | zero =>
      intro idx hidx _
      rw [List.drop_eq_nil_of_le (by simp [es]; omega)]; exact hKMiss
    | succ f ih =>
      intro idx hidx hle
      by_cases hlt : idx < bins.length
      · have hltE : idx < es.length := by simp [es, hlt]
        rw [List.drop_eq_getElem_cons hltE]
        have hsp := (hTbl.2 idx hlt).choose_spec
        obtain ⟨trigBs, Rro, Rtr, _, _, _, htbL, htlLt, hMemE, hMemTr⟩ := hsp
        have heEq : es[idx]'hltE = (hTbl.2 idx hlt).choose := by simp [es]
        rw [heEq]; dsimp only [lkSfNbTableFindLoopSpec]
        refine ⟨⟨Rro, hMemE m⟩, ?_⟩
        by_cases hact : (hTbl.2 idx hlt).choose.fnPtr ≠ 0#64 ∧ (hTbl.2 idx hlt).choose.outLen = 0#64
        · rw [ite_eq_left hact]
          refine g4_nb_roNameEqDotted_safe htbL htlLt (lkDecodeObjsRo_roName hRo hNmLive)
            hmObj (hMemTr m) fun eq _ => ?_
          dsimp only
          by_cases heq0 : eq ≠ 0#32
          · rw [ite_eq_left heq0]; exact hKHit idx hlt
          · rw [ite_eq_right heq0]; exact ih (idx + 1) (by omega) (by omega)
        · rw [ite_eq_right hact]; exact ih (idx + 1) (by omega) (by omega)
      · rw [List.drop_eq_nil_of_le (by simp [es]; omega)]; exact hKMiss
  simpa using hlp bins.length 0 (by omega) (Nat.zero_le _)

private theorem g4_nb_extractNatLit_safe {H : LkHeapMap} {mObj m : Mem 64} {a outP old : BitVec 64}
    {e : LkExpr} {R : Mem 64 → Prop} {K : Post [i32]}
    (hRo : LkDecodeObjsRo H mObj) (hE : LiveExprIn H a e)
    (hm : (Eq mObj ⋆ cell64 outP old ⋆ R) m)
    (hFail : K (0#32, ()) m)
    (hOk : ∀ (nP : BitVec 64) (n : Nat) (m' : Mem 64),
      LiveNatIn H nP n → (Eq mObj ⋆ cell64 outP nP ⋆ R) m' → K (1#32, ()) m') :
    lkCps lkRoExtractNatLitSpec (a, outP, ()) K m := by
  have hERo := lkDecodeObjsRo_roExpr hRo hE
  cases e with
  | lit l =>
    rcases hE with ⟨lp, hctE, hl⟩
    obtain ⟨eHdr, heNe, heEv, heTag, _, hcEH, harrE, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctE
    have hcEL : RoCell64 mObj (a + 8#64) lp := by
      rcases harrE with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
    cases l with
    | strVal _ =>
      rcases hl with ⟨sp, hctL, _⟩
      obtain ⟨lHdr, hlNe, hlEv, hlTag, _, hcLH, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctL
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mObj, eHdr, lp, lHdr,
        cell64 outP old ⋆ R, heNe, heEv, hlNe, hlEv, hcEH, hcEL, hcLH,
        by rw [heTag], by rw [hlTag]; decide, by fperm hm, hFail⟩))))))
    | natVal n =>
      rcases hl with ⟨nP, hctL, hn⟩
      obtain ⟨lHdr, hlNe, hlEv, hlTag, _, hcLH, harrL, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctL
      have hcLN : RoCell64 mObj (lp + 8#64) nP := by
        rcases harrL with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mObj, eHdr, lp, lHdr, nP, old,
        R, heNe, heEv, hlNe, hlEv, hcEH, hcEL, hcLH, hcLN, by rw [heTag], by rw [hlTag],
        by framecalc using hm, fun m' hm' => hOk nP n m' hn (by framecalc using hm')⟩))))))
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    obtain ⟨hdr, hne, hev, _, _, hcH, _⟩ := g4_roExpr_isPtr hERo
    have htagNe : hdrTag hdr ≠ 9#32 := by
      rw [g4_roExpr_hdrTag hERo hcH]; dsimp only [lkExprToRo, g4_roExprTag]; decide
    rcases hcH with ⟨Rh, hmh⟩
    have hLift := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmh) (by fperm hm : (Eq mObj ⋆ _) m)
    exact Or.inr (Or.inl ⟨hdr, _, hne, hev, by framecalc using hLift, htagNe, hFail⟩)

private theorem g4_roExprIsGround_safe {mObj m : Mem 64} {p : BitVec 64} {ex : RoExprVal}
    {R : Mem 64 → Prop} {K : Post [i32]} (hEx : RoExpr mObj p ex) (hm : (Eq mObj ⋆ R) m)
    (hK : K (if exprDataIsGround ex.data then 1#32 else 0#32, ()) m) :
    lkCps lkRoExprIsGroundSpec (p, ()) K m := by
  obtain ⟨hdr, hne, hev, htle, hno, hcH, hcD⟩ := g4_roExpr_isPtr hEx
  have hOffBnd : 8 ≤ (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat ∧
      (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat + 8 ≤ 2 ^ 64 := by
    have hsh :
        ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)).toNat = (hdrNumObjs hdr).toNat * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hsh, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hcD' : RoCell64 mObj (p + (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))))
      ex.data := by rwa [← BitVec.add_assoc]
  obtain ⟨R2, hm2⟩ := lkDecodeRoCell64_sep_of_off hOffBnd.1 hOffBnd.2 hcH hcD'
  rw [← BitVec.add_assoc] at hm2
  have hLift := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hm2) hm
  exact Or.inr (Or.inr ⟨hdr, ex.data, _, hne, hev, by framecalc using hLift, htle, hK⟩)

public section

/-- **Gate 4 Total No-UB Safety (`lkSfNbRecognizeTrigger_decode_total_safe`):**
discharges `lkSfNbRecognizeTriggerRealSpec ro (e, tbl, bins.length, trBuf, ())` over
`lkDecodeModel.inv` + `SfNativeBinTableRo`, returning either `0#32` (preserving `trBuf` length `8`
and `lkDecodeModel.inv`) OR `1#32` with concrete `bin = bins[i]`, `(b0, b1, workCap)` satisfying
`encodeBytesU8` & `b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧ workCap ≤ bin.maxWorkCap`, and
live `proofExpr` with `roExprNamesDepthOk`! -/
theorem lkSfNbRecognizeTrigger_decode_total_safe {ro : RoState} {bins : List VerifiedNativeBin}
    {rt e tbl trBuf : BitVec 64} {eE : LkExpr} {trW : List (BitVec 64)}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hTbl : SfNativeBinTableRo ro bins tbl) (htrL : trW.length = 8)
    (hE : lkDecodeModel.den st e (.expr eE)) (hEdep : roExprNamesDepthOk (lkExprToRo eE))
    (hm : (lkDecodeModel.inv rt st roots ⋆ array64 trBuf trW ⋆ F) m)
    (hFail : ∀ (trW' : List (BitVec 64)) (m' : Mem 64), trW'.length = 8 →
      (lkDecodeModel.inv rt st roots ⋆ array64 trBuf trW' ⋆ F) m' → Q (0#32, ()) m')
    (hHit : ∀ (i : Nat) (hi : i < bins.length) (b0N b1N proofE t7 : BitVec 64)
       (b0 b1 : ByteArray) (workCap n0 n1 : Nat) (proofExpr : LkExpr) (m' : Mem 64),
       let bin := bins[i]'hi
       b0.size + b1.size + workCap ≤ qbe3MaxBytes → workCap ≤ bin.maxWorkCap →
       lkDecodeModel.den st b0N (.nat n0) → lkDecodeModel.den st b1N (.nat n1) →
       encodeBytesU8 b0.data.toList = n0 → encodeBytesU8 b1.data.toList = n1 →
       lkDecodeModel.den st proofE (.expr proofExpr) →
       roExprNamesDepthOk (lkExprToRo proofExpr) →
       (lkDecodeModel.inv rt st roots ⋆
        array64 trBuf [BitVec.ofNat 64 i, b0N, b1N, BitVec.ofNat 64 b0.size,
          BitVec.ofNat 64 b1.size, BitVec.ofNat 64 workCap, proofE, t7] ⋆ F) m' →
       Q (1#32, ()) m') :
    lkCps (lkSfNbRecognizeTriggerRealSpec ro)
      (e, tbl, BitVec.ofNat 64 bins.length, trBuf, ()) Q m := by
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆ (array64 trBuf trW ⋆ F)) m)
  rcases trW with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ |
    ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at htrL)
  have hBack : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) (m' : Mem 64),
      (Eq mObj ⋆ cell64 trBuf a0 ⋆ cell64 (trBuf + 8#64) a1 ⋆ cell64 (trBuf + 16#64) a2 ⋆
       cell64 (trBuf + 24#64) a3 ⋆ cell64 (trBuf + 32#64) a4 ⋆ cell64 (trBuf + 40#64) a5 ⋆
       cell64 (trBuf + 48#64) a6 ⋆ cell64 (trBuf + 56#64) a7 ⋆
       MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F) m' →
      (lkDecodeModel.inv rt st roots ⋆ array64 trBuf [a0, a1, a2, a3, a4, a5, a6, a7] ⋆ F) m' := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 m' hm'
    have h := hRepack w.regs (array64 trBuf [a0, a1, a2, a3, a4, a5, a6, a7] ⋆ F) m'
      (by simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hm')
    fperm h
  have hm0 : (Eq mObj ⋆ cell64 trBuf w0 ⋆ cell64 (trBuf + 8#64) w1 ⋆ cell64 (trBuf + 16#64) w2 ⋆
      cell64 (trBuf + 24#64) w3 ⋆ cell64 (trBuf + 32#64) w4 ⋆ cell64 (trBuf + 40#64) w5 ⋆
      cell64 (trBuf + 48#64) w6 ⋆ cell64 (trBuf + 56#64) w7 ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F) m := by
    simp only [array64, sep_emp, BitVec.add_assoc] at hmSp; framecalc using hmSp
  have hStepApp : ∀ {p : BitVec 64} {ex : LkExpr} (K : BitVec 64 → BitVec 64 → Prop),
      LiveExprIn st.1 p ex →
      (∀ (fnP argP : BitVec 64) (fnE argE : LkExpr),
        ex = .app fnE argE → LiveExprIn st.1 fnP fnE → LiveExprIn st.1 argP argE → K fnP argP) →
      lkCps lkRoIsPtrSpec (p, ()) (fun (ip, ()) m1 =>
        if ip = 0#32 then Q (0#32, ()) m1
        else lkCps lkRoObjTagSpec (p, ()) (fun (tg, ()) m2 =>
          if tg ≠ 5#32 then Q (0#32, ()) m2
          else lkCps lkRoCtorGetSpec (p, 1#32, ()) (fun (aP, ()) m3 =>
            lkCps lkRoCtorGetSpec (p, 0#32, ()) (fun (fP, ()) _ => K fP aP) m3) m2) m1) m := by
    intro p ex K hEx hK
    have hRoEx := lkDecodeObjsRo_roExpr hRo hEx
    obtain ⟨hdr, hne, hev, _, _, hcH, _⟩ := g4_roExpr_isPtr hRoEx
    dsimp only [lkRoIsPtrSpec, lkCps]
    rw [show (p != 0#64 && (p &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
      ite_eq_left rfl]
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    rcases hcH with ⟨Rh, hmh⟩
    have hLH := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmh) (by fperm hm0 : (Eq mObj ⋆ _) m)
    refine Or.inr (Or.inr ⟨hdr, _, hne, hev, by framecalc using hLH, ?_⟩); dsimp only
    cases ex with
    | app fnE argE =>
      rcases hEx with ⟨fnP, argP, hct, hfn, harg⟩
      obtain ⟨hdr', _, _, ht', _, hcH', harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
      have hheq := g4_roCell64_det ⟨Rh, hmh⟩ hcH'
      rw [hheq, ht', ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
      rcases harr with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
      have hLA := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hma) (by fperm hm0 : (Eq mObj ⋆ _) m)
      refine ⟨argP, _, by simpa [show p + 8#64 + 8#64 = p + 16#64 by bv_omega] using
        (show (cell64 (p + 16#64) argP ⋆ _) m by framecalc using hLA),
        fnP, _, by simpa using (show (cell64 (p + 8#64) fnP ⋆ _) m by framecalc using hLA),
        hK fnP argP fnE argE rfl hfn harg⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      have htNe5 : hdrTag hdr ≠ 5#32 := by
        rw [g4_roExpr_hdrTag hRoEx ⟨Rh, hmh⟩]; dsimp only [lkExprToRo, g4_roExprTag]; decide
      rw [ite_eq_left htNe5]; exact hFail _ m rfl hm
  -- Walk the 4-arg `.app` spine (`e → e1 → e2 → e3 → hd`)!
  dsimp only [lkSfNbRecognizeTriggerRealSpec, lkSfNbRecognizeTriggerSpec, lkRoIsPtrSpec, lkCps]
  have hRoE := lkDecodeObjsRo_roExpr hRo hE.2
  obtain ⟨eHdr, heNe, heEv, _, _, hcEH, _⟩ := g4_roExpr_isPtr hRoE
  rw [show (e != 0#64 && (e &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr heNe, heEv],
    ite_eq_left rfl]
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  rcases hcEH with ⟨ReH, hmeH⟩
  have hLEH := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmeH) (by fperm hm0 : (Eq mObj ⋆ _) m)
  refine Or.inr (Or.inr ⟨eHdr, _, heNe, heEv, by framecalc using hLEH, ?_⟩); dsimp only
  cases hEqE : eE with
  | app e1E aHwpE =>
    rw [hEqE] at hE hEdep hRoE
    rcases hE.2 with ⟨e1P, aHwpP, hct0, he1L, haHwpL⟩
    obtain ⟨hdr0, _, _, ht0, _, hcH0, harr0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct0
    have heqH0 := g4_roCell64_det ⟨ReH, hmeH⟩ hcH0
    rw [heqH0, ht0, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
    refine g4_roExprIsGround_safe hRoE (by fperm hm0) ?_; dsimp only
    by_cases hg0 :
        (if exprDataIsGround (lkExprToRo (.app e1E aHwpE)).data then 1#32 else 0#32) = 0#32
    · rw [ite_eq_left hg0]; exact hFail _ m rfl hm
    rw [ite_eq_right hg0]
    rcases harr0 with ⟨Ra0, hma0⟩; simp only [array64, BitVec.add_assoc] at hma0
    have hLA0 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hma0) (by fperm hm0 : (Eq mObj ⋆ _) m)
    refine ⟨aHwpP, _, by simpa [show e + 8#64 + 8#64 = e + 16#64 by bv_omega] using
      (show (cell64 (e + 16#64) aHwpP ⋆ _) m by framecalc using hLA0),
      e1P, _, by simpa using (show (cell64 (e + 8#64) e1P ⋆ _) m by framecalc using hLA0), ?_⟩
    refine hStepApp _ he1L fun e2P aWcapP e2E aWcapE _ he2L haWcapL => ?_
    refine hStepApp _ he2L fun e3P aB1P e3E aB1E _ he3L haB1L => ?_
    refine hStepApp _ he3L fun hdP aB0P hdE aB0E _ hhdL haB0L => ?_
    have hRoHd := lkDecodeObjsRo_roExpr hRo hhdL
    obtain ⟨hdHdr, hhdNe, hhdEv, _, _, hcHdH, _⟩ := g4_roExpr_isPtr hRoHd
    rw [show (hdP != 0#64 && (hdP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hhdNe, hhdEv],
      ite_eq_left rfl]; dsimp only
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    rcases hcHdH with ⟨RhdH, hmhdH⟩
    have hLHd := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmhdH) (by fperm hm0 : (Eq mObj ⋆ _) m)
    refine Or.inr (Or.inr ⟨hdHdr, _, hhdNe, hhdEv, by framecalc using hLHd, ?_⟩); dsimp only
    cases hdE with
    | const hNm us =>
      rcases hhdL with ⟨hNmP, usP, hctHd, hNmL, husL, _⟩
      obtain ⟨hdrHd', _, _, htHd', _, hcHd', harrHd, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctHd
      have heqHd := g4_roCell64_det ⟨RhdH, hmhdH⟩ hcHd'
      rw [heqHd, htHd', ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
      rcases harrHd with ⟨RaH, hmaH⟩; simp only [array64, BitVec.add_assoc] at hmaH
      have hLAH :=
        sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmaH) (by fperm hm0 : (Eq mObj ⋆ _) m)
      refine ⟨usP, _, by simpa [show hdP + 8#64 + 8#64 = hdP + 16#64 by bv_omega] using
        (show (cell64 (hdP + 16#64) usP ⋆ _) m by framecalc using hLAH), ?_⟩; dsimp only
      by_cases hus1 : usP ≠ 1#64; · rw [ite_eq_left hus1]; exact hFail _ m rfl hm
      rw [ite_eq_right hus1]
      refine ⟨hNmP, _,
        by simpa using (show (cell64 (hdP + 8#64) hNmP ⋆ _) m by framecalc using hLAH), ?_⟩
      refine g4_nb_tableFind_safe hTbl hRo hNmL (by fperm hm0)
        (by dsimp only; rw [ite_eq_left (by simp [BitVec.ult])]; exact hFail _ m rfl hm)
        fun idx hidx => ?_
      dsimp only
      have hultT : (BitVec.ofNat 64 idx).ult (BitVec.ofNat 64 bins.length) = true := by
        have hlen := hTbl.1
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bins.length < 2 ^ 64)]; exact hidx
      rw [ite_eq_right (by rw [hultT]; decide)]
      refine ⟨w0, _, by framecalc using hm0, fun m23 hm23 => ?_⟩
      obtain ⟨ent, _, Rro, _, _, hMaxW, _, _, _, hMemE, _⟩ := hTbl.2 idx hidx
      have h40 : BitVec.ofNat 64 idx * 40#64 = BitVec.ofNat 64 (idx * 40) := by
        have hlen := hTbl.1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
          show (40#64 : BitVec 64).toNat = 40 from rfl,
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idx * 40 < 2 ^ 64)]
      refine ⟨ent.maxWork, cell64 (tbl + BitVec.ofNat 64 (idx * 40)) ent.trigPtr ⋆
          cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 8#64) ent.trigLen ⋆
          cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 16#64) ent.fnPtr ⋆
          cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 32#64) ent.outLen ⋆ Rro, ?_, ?_⟩
      · rw [h40]; have hme := hMemE m23; unfold lkSfNativeBinEntryMem at hme; fperm hme
      -- Now run `lkSfNbExtractArgsRealSpec`!
      dsimp only [lkSfNbExtractArgsRealSpec, lkSfNbExtractArgsSpec, lkCps]
      have hFB : ∀ {a0 a1 a2 a3 a4 a5 a6 a7 m'},
          (Eq mObj ⋆ cell64 trBuf a0 ⋆ cell64 (trBuf + 8#64) a1 ⋆ cell64 (trBuf + 16#64) a2 ⋆
           cell64 (trBuf + 24#64) a3 ⋆ cell64 (trBuf + 32#64) a4 ⋆ cell64 (trBuf + 40#64) a5 ⋆
           cell64 (trBuf + 48#64) a6 ⋆ cell64 (trBuf + 56#64) a7 ⋆
           MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
           lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F) m' →
          Q (0#32, ()) m' := fun hm' => hFail _ _ rfl (hBack _ _ _ _ _ _ _ _ _ hm')
      refine g4_nb_extractNatLit_safe hRo haB0L (by framecalc using hm23)
        (by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm23))
        fun b0N n0 m1 hb0L hm1 => ?_
      dsimp only; rw [ite_eq_right (by decide)]
      refine g4_nb_extractNatLit_safe hRo haB1L (by framecalc using hm1)
        (by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm1))
        fun b1N n1 m2 hb1L hm2 => ?_
      dsimp only; rw [ite_eq_right (by decide)]
      refine g4_nb_extractNatLit_safe hRo haWcapL (by framecalc using hm2)
        (by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm2))
        fun wNat nw m3 hwL hm3 => ?_
      dsimp only; rw [ite_eq_right (by decide)]
      refine ⟨wNat, _, by framecalc using hm3, fun m4 hm4 => ?_⟩
      refine Or.inr (Or.inr ⟨mObj, nw, 0#64, _, lkDecodeObjsRo_roNat hRo hwL,
        by framecalc using hm4, fun hnwLt m5 hm5 => ?_,
        fun _ => by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm4)⟩)
      dsimp only; rw [ite_eq_right (by decide)]
      refine ⟨BitVec.ofNat 64 nw, _, by framecalc using hm5, ?_⟩
      by_cases hmw : ent.maxWork.ult (BitVec.ofNat 64 nw) = true
      · rw [ite_eq_left hmw]; exact hFB (by framecalc using hm5)
      rw [ite_eq_right hmw]
      have hwcLe : nw ≤ (bins[idx]'hidx).maxWorkCap := by
        rw [hMaxW] at hmw; simp only [BitVec.ult, decide_eq_true_eq] at hmw
        have hnwTn : (BitVec.ofNat 64 nw).toNat = nw := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwLt]
        rw [hnwTn] at hmw
        have hmc : (BitVec.ofNat 64 (bins[idx]'hidx).maxWorkCap).toNat ≤
            (bins[idx]'hidx).maxWorkCap := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
        omega
      refine ⟨b0N, _, by framecalc using hm5, ?_⟩
      refine ⟨mObj, n0, w3, _, lkDecodeObjsRo_roNat hRo hb0L, by framecalc using hm5,
        fun l0 m6 hsz0 hl0Max hm6 => ?_,
        fun _ m6 hm6 => by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm6)⟩
      dsimp only; rw [ite_eq_right (by decide)]
      refine ⟨b1N, _, by framecalc using hm6, ?_⟩
      refine ⟨mObj, n1, w4, _, lkDecodeObjsRo_roNat hRo hb1L, by framecalc using hm6,
        fun l1 m7 hsz1 hl1Max hm7 => ?_,
        fun _ m7 hm7 => by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm7)⟩
      dsimp only; rw [ite_eq_right (by decide)]
      refine ⟨BitVec.ofNat 64 l0, BitVec.ofNat 64 l1, BitVec.ofNat 64 nw, _,
        by framecalc using hm7, ?_⟩
      let cap64 : BitVec 64 := 0x1000000000#64
      by_cases hov : cap64.ult (BitVec.ofNat 64 l0) = true ∨
          (cap64 - BitVec.ofNat 64 l0).ult (BitVec.ofNat 64 l1) = true ∨
          (cap64 - BitVec.ofNat 64 l0 - BitVec.ofNat 64 l1).ult (BitVec.ofNat 64 nw) = true
      · rw [ite_eq_left hov]; exact hFB (by framecalc using hm7)
      rw [ite_eq_right hov]
      have hfit3 : l0 + l1 + nw ≤ qbe3MaxBytes := by
        have ⟨ho1, ho23⟩ := not_or.mp hov; have ⟨ho2, ho3⟩ := not_or.mp ho23
        have hcapTn : cap64.toNat = qbe3MaxBytes := rfl
        have hl0Tn : (BitVec.ofNat 64 l0).toNat = l0 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl0Max (by decide))]
        have hl1Tn : (BitVec.ofNat 64 l1).toNat = l1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl1Max (by decide))]
        have hnwTn : (BitVec.ofNat 64 nw).toNat = nw := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwLt]
        simp only [BitVec.ult, decide_eq_true_eq] at ho1 ho2 ho3
        rw [hcapTn, hl0Tn] at ho1
        have hs1 : (cap64 - BitVec.ofNat 64 l0).toNat = qbe3MaxBytes - l0 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcapTn, hl0Tn]; omega), hcapTn, hl0Tn]
        rw [hs1, hl1Tn] at ho2
        have hs2 : (cap64 - BitVec.ofNat 64 l0 - BitVec.ofNat 64 l1).toNat =
            qbe3MaxBytes - l0 - l1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs1, hl1Tn]; omega), hs1, hl1Tn]
        rw [hs2, hnwTn] at ho3; omega
      have hRoPrf := lkDecodeObjsRo_roExpr hRo haHwpL
      obtain ⟨_, hprNe, hprEv, _, _, _, _⟩ := g4_roExpr_isPtr hRoPrf
      dsimp only [lkRoIsPtrSpec]
      rw [show (aHwpP != 0#64 && (aHwpP &&& 1#64) == 0#64) = true by
          simp [bne_iff_ne.mpr hprNe, hprEv], ite_eq_left rfl]
      rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      refine g4_roExprIsGround_safe hRoPrf (by framecalc using hm7) ?_; dsimp only
      by_cases hpg : (if exprDataIsGround (lkExprToRo aHwpE).data then 1#32 else 0#32) = 0#32
      · rw [ite_eq_left hpg]; exact hFB (by framecalc using hm7)
      rw [ite_eq_right hpg]
      refine ⟨w6, _, by framecalc using hm7, fun m10 hm10 => ?_⟩
      obtain ⟨_, hEnc0, hLen0⟩ := sizedBytesLen?_iff_native.mp hsz0
      obtain ⟨_, hEnc1, hLen1⟩ := sizedBytesLen?_iff_native.mp hsz1
      let b0 : ByteArray := ByteArray.mk (LeanQbe.T.Native.decodeBytes n0).toArray
      let b1 : ByteArray := ByteArray.mk (LeanQbe.T.Native.decodeBytes n1).toArray
      have hb0Sz : b0.size = l0 := by
        dsimp only [b0, ByteArray.size]
        rw [List.size_toArray, LeanQbe.T.Native.decodeBytes_length, hLen0]
      have hb1Sz : b1.size = l1 := by
        dsimp only [b1, ByteArray.size]
        rw [List.size_toArray, LeanQbe.T.Native.decodeBytes_length, hLen1]
      have hb0Enc : encodeBytesU8 b0.data.toList = n0 := by
        have heq : encodeBytesU8 (LeanQbe.T.Native.decodeBytes n0) =
            LeanQbe.T.Native.encodeBytes (LeanQbe.T.Native.decodeBytes n0) := by
          simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]
        simpa [b0, heq] using LeanQbe.T.Native.encodeBytes_decodeBytes hEnc0
      have hb1Enc : encodeBytesU8 b1.data.toList = n1 := by
        have heq : encodeBytesU8 (LeanQbe.T.Native.decodeBytes n1) =
            LeanQbe.T.Native.encodeBytes (LeanQbe.T.Native.decodeBytes n1) := by
          simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]
        simpa [b1, heq] using LeanQbe.T.Native.encodeBytes_decodeBytes hEnc1
      have hPrfDep : roExprNamesDepthOk (lkExprToRo aHwpE) := fun nm hnm =>
        hEdep nm (by simp only [lkExprToRo, roExprConsts, List.mem_append]; exact Or.inr hnm)
      have hb0Ne : b0N ≠ 0#64 := liveNatIn_ne_zero hb0L fun q o ho => by
        rcases hRo with ⟨_, _, _, owf, _, _⟩; exact (owf q o ho).1
      have hb1Ne : b1N ≠ 0#64 := liveNatIn_ne_zero hb1L fun q o ho => by
        rcases hRo with ⟨_, _, _, owf, _, _⟩; exact (owf q o ho).1
      refine hHit idx hidx b0N b1N aHwpP w7 b0 b1 nw n0 n1 aHwpE m10
        (by rw [hb0Sz, hb1Sz]; exact hfit3) hwcLe ⟨hb0Ne, hb0L⟩ ⟨hb1Ne, hb1L⟩
        hb0Enc hb1Enc ⟨hprNe, haHwpL⟩ hPrfDep ?_
      rw [hb0Sz, hb1Sz]; exact hBack _ _ _ _ _ _ _ _ m10 (by framecalc using hm10)
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      have htNe4 : hdrTag hdHdr ≠ 4#32 := by
        rw [g4_roExpr_hdrTag hRoHd ⟨RhdH, hmhdH⟩]; dsimp only [lkExprToRo, g4_roExprTag]; decide
      rw [ite_eq_left htNe4]; exact hFail _ m rfl hm
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    rw [hEqE] at hRoE
    have htNe5 : hdrTag eHdr ≠ 5#32 := by
      rw [g4_roExpr_hdrTag hRoE ⟨ReH, hmeH⟩]; dsimp only [lkExprToRo, g4_roExprTag]; decide
    rw [ite_eq_left htNe5]; exact hFail _ m rfl hm

/-! ## 5. Unified Disjoint-Hooks Callback Total-Safety Contract (`SfModeVAccelCbTotalSafe`) -/

/-- Every literal expression has ground cached `Expr.Data`. -/
theorem lkDataIsGround_lit (l : LkLiteral) : lkDataIsGround (LkExpr.lit l).data = true := by
  have hm : ∀ i (hi : i < 64), Env.Spec.lkNonGroundMask.getLsbD i = decide (40 ≤ i) := fun i hi =>
    (by decide : ∀ k : Fin 64, Env.Spec.lkNonGroundMask.getLsbD k.val = decide (40 ≤ k.val)) ⟨i, hi⟩
  unfold lkDataIsGround LkExpr.data lkExprMkData lkExprMkDataFlags lkExprFlagsWord
  rw [beq_iff_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm i hi]
  by_cases h40 : 40 ≤ i
  · simp [h40, BitVec.getLsbD_setWidth, show ¬ (i < 32) by omega]
  · simp [h40]

/-- Application of two expressions with ground cached `Expr.Data` has ground cached `Expr.Data`. -/
theorem lkDataIsGround_app {f a : LkExpr}
    (hf : lkDataIsGround f.data = true) (ha : lkDataIsGround a.data = true) :
    lkDataIsGround (LkExpr.app f a).data = true := by
  have hm : ∀ i (hi : i < 64), Env.Spec.lkNonGroundMask.getLsbD i = decide (40 ≤ i) := fun i hi =>
    (by decide : ∀ k : Fin 64, Env.Spec.lkNonGroundMask.getLsbD k.val = decide (40 ≤ k.val)) ⟨i, hi⟩
  have hbit0 : ∀ (x : BitVec 64), lkDataIsGround x = true →
      ∀ i, 40 ≤ i → i < 64 → x.getLsbD i = false := fun x hx i h40 h64 => by
    unfold lkDataIsGround at hx; rw [beq_iff_eq] at hx
    have h := congrArg (fun v : BitVec 64 => v.getLsbD i) hx
    rwa [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm i h64, decide_eq_true h40, Bool.and_true] at h
  have hsh0 : ∀ (x : BitVec 64), lkDataIsGround x = true → x >>> 44 = 0#64 := fun x hx => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases hlt : 44 + i < 64
    · exact hbit0 x hx (44 + i) (by omega) hlt
    · exact BitVec.getLsbD_of_ge x (44 + i) (by omega)
  have hdLe : ∀ (d : BitVec 64), d.toNat ≤ 255 → ∀ j, 8 ≤ j → j < 64 → d.getLsbD j = false :=
    fun d hd j hj _ => by
      have hlt : d.toNat < 2 ^ j :=
        Nat.lt_of_le_of_lt hd (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
          (Nat.pow_le_pow_right (by decide) hj))
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  unfold lkDataIsGround LkExpr.data lkExprMkAppData
  rw [hsh0 f.data hf, hsh0 a.data ha]
  simp only [BitVec.toNat_zero, Nat.lt_irrefl, ↓reduceIte, BitVec.zero_shiftLeft, BitVec.or_zero]
  rw [beq_iff_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm i hi]
  by_cases h40 : 40 ≤ i
  · simp only [h40, decide_true, Bool.and_true, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_of_ge _ i (by omega : 32 ≤ i), Bool.and_false, Bool.false_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hbit0 f.data hf i h40 hi,
      hbit0 a.data ha i h40 hi, Bool.or_self, Bool.false_and, Bool.or_false,
      show ¬ (i < 32) by omega, decide_false, Bool.not_false, Bool.true_and, hi]
    refine hdLe _ (?_ : (if _ < 254 then _ + 1#64 else 255#64).toNat ≤ 255) (i - 32)
      (by omega) (by omega)
    have hstep : ∀ md : BitVec 64, (if md.toNat < 254 then md + 1#64 else 255#64).toNat ≤ 255 :=
      fun md => by
        split
        · rename_i hlt; rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        · decide
    exact hstep _
  · simp [h40]

/-- **Unified Mode-V Callback Total-Safety Contract (`SfModeVAccelCbTotalSafe`):**
disjoint-hooks total-safety contract needed by `lk_tc_accel_dispatch` (where `lkAccelHooksMem` is
held with `inHook = 1#32` inside `F_cb` throughout the callback!), inhabited by BOTH
`lk_sf_mode_v_cb` (`lkDecodeModeVBlkBodyInv`) AND `lk_sf_native_bin_cb` (`SfNativeBinCtxInv`)! -/
@[expose] def SfModeVAccelCbTotalSafe (Ψ : CodeSpecEnv) (rt cb cbCtx : BitVec 64)
    (HookBodyInv : DecodeSt → Bag → Mem 64 → Prop) (RootsOk : Bag → Prop) : Prop :=
  ∀ (wctx e envP : BitVec 64)
    (wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64)
    (werr0 uc pi cpi : BitVec 32)
    (envData : LkDecodeEnvData)
    (st : DecodeSt) (roots hBag : Bag) (F_cb : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]),
    rt ≠ 0#64 → wctx ≠ 0#64 → cbCtx ≠ 0#64 → e ≠ 0#64 →
    RootsOk roots →
    (∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE)) →
    0 < roots e →
    (envP ≠ 0#64 → sfSafeEnvInv st envP envData) →
    (lkDecodeModel.inv rt st
        (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 werr0 uc pi cpi cenv cver ⋆
      (if envP = 0#64 then emp else envData.mem st envP) ⋆
      HookBodyInv st hBag ⋆ F_cb) m →
    (∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (envP ≠ 0#64 → sfSafeEnvInv st' envP envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
        isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        HookBodyInv st' hBag' ⋆ F_cb) m' →
      Q (rawR, ()) m') →
    Ψ cb [i64, i64, i64, i64] [i64] (rt, wctx, e, cbCtx, ()) m Q (fun _ _ _ _ => False)

end

/-! ## 6. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 roRecognizeWpTriggerPure_proofExpr_depth
#assert_std3 lkRoRecognizeWpTrigger_mObj_total_safe
#assert_std3 lkRoRecognizeWpTrigger_decode_total_safe
#assert_std3 lkSfVerifyEnvPinned_decode_total_safe
#assert_std3 lkSfCheckExprStd3_mObj_total_safe
#assert_std3 lkSfCheckExprStd3_decode_total_safe
#assert_std3 lkSfNbStrEqSliceRealSpec
#assert_std3 lkSfNbRoNameEqDottedRealSpec
#assert_std3 lkSfNbTableFindRealSpec
#assert_std3 lkSfNbExtractArgsRealSpec
#assert_std3 lkSfNbRecognizeTriggerRealSpec
#assert_std3 SfNativeBinTableRo
#assert_std3 lkSfNbRecognizeTrigger_decode_total_safe
#assert_std3 lkDataIsGround_lit
#assert_std3 lkDataIsGround_app
#assert_std3 SfModeVAccelCbTotalSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
