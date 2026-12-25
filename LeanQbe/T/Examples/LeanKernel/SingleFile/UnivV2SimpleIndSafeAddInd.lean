/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddIndPhases13
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Full Entrypoint (`32/32`) (`SingleFile/UnivV2SimpleIndSafeAddInd`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) total memory-safety verification of the top-level
`lk_sf_v2_ad_add_inductive` entrypoint (`v2_ai_init_st_wp` + `lk_sf_v2_ad_add_inductive_wp`). -/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddInd

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeDeclInd
open UnivV2SimpleIndSafeRecBase UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildRuleBase
open UnivV2SimpleIndSafeDeclRecBase UnivV2SimpleIndSafeCheckRecBase
open UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeAddIndPhases
open UnivV2SimpleIndSafeAddIndPhases13
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeAddInd leaked arch imports: {arch.toList}"

public section

/-! ## 1. Elementary Helpers: List Length Bound, Decl Specs, & Early-Return Store -/

private theorem nodup_nat_length_le : ∀ (n : Nat) (L : List Nat),
    L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hb => absurd (hb x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, L, hnd, hb => by
    by_cases hmem : n ∈ L
    · have hnd' : (L.erase n).Nodup := hnd.erase n
      have hNotMem : n ∉ L.erase n := by
        clear hb hnd' hmem
        induction L with
        | nil => simp
        | cons y ys ih =>
          rw [List.nodup_cons] at hnd
          by_cases hy : y == n
          · have hyeq : y = n := eq_of_beq hy
            subst hyeq; simp [List.erase_cons_head, hnd.1]
          · simp only [List.erase_cons_tail hy, List.mem_cons]
            rintro (rfl | h)
            · exact hy (beq_self_eq_true _)
            · exact ih hnd.2 h
      have hb' : ∀ x ∈ L.erase n, x < n := fun x hx => by
        have hlt := hb x (List.mem_of_mem_erase hx)
        have hne : x ≠ n := fun h => hNotMem (h ▸ hx)
        omega
      have hlen := nodup_nat_length_le n (L.erase n) hnd' hb'
      have her := List.length_erase_of_mem hmem
      omega
    · exact Nat.le_succ_of_le (nodup_nat_length_le n L hnd fun x hx => by
        have hlt := hb x hx; have hne : x ≠ n := fun h => hmem (h ▸ hx); omega)

private theorem v2_listRealizes_len_det {α : Type} {H : LkHeapMap}
    {P : α → BitVec 64 → Prop} :
    ∀ {xs1 xs2 : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs1 p →
      LkListRealizes H LkPersistMap.empty P xs2 p →
      xs1.length = xs2.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, p, h1, h2 => by
    subst h1; rcases h2 with ⟨_, _, hc, _, _⟩
    have hs := hc.2.1; simp [isTaggedScalar] at hs
  | _ :: _, [], p, h1, h2 => by
    subst h2; rcases h1 with ⟨_, _, hc, _, _⟩
    have hs := hc.2.1; simp [isTaggedScalar] at hs
  | _ :: t1, _ :: t2, p, h1, h2 => by
    rcases h1 with ⟨hp1, tp1, hc1, _, ht1⟩
    rcases h2 with ⟨hp2, tp2, hc2, _, ht2⟩
    rcases hc1.2.2 with ⟨o1, ho1, _, _, hp1'⟩ | ⟨_, hp1', _⟩
    · rcases hc2.2.2 with ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hp2', _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1'] at hp2'
        injection hp2' with hobjs _
        injection hobjs with _ htail
        injection htail with htpEq _
        subst htpEq
        simp only [List.length_cons, v2_listRealizes_len_det ht1 ht2]
      · simp [LkPersistMap.empty] at hp2'
    · simp [LkPersistMap.empty] at hp1'

private theorem v2_listRealizes_ptrs {α : Type} {H : LkHeapMap}
    {P : α → BitVec 64 → Prop} :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs p →
      ∃ ps : List (BitVec 64), ps.length = xs.length ∧ ps.Nodup ∧
        (∀ q ∈ ps, q ≠ 0#64 ∧ ∃ ys : List α, ys.length ≤ xs.length ∧
          LkListRealizes H LkPersistMap.empty P ys q)
  | [], p, h => ⟨[], rfl, List.nodup_nil, fun _ hq => nomatch hq⟩
  | x :: rest, p, h => by
    rcases h with ⟨hp, tp, hc, hx, hrest⟩
    obtain ⟨ps, hlen, hnd, hall⟩ := v2_listRealizes_ptrs hrest
    have hpNotMem : p ∉ ps := fun hmem => by
      obtain ⟨_, ys, hyl, hys⟩ := hall p hmem
      have heq := v2_listRealizes_len_det (xs1 := x :: rest) (xs2 := ys) ⟨hp, tp, hc, hx, hrest⟩ hys
      simp only [List.length_cons] at heq; omega
    refine ⟨p :: ps, by simp [hlen], List.nodup_cons.mpr ⟨hpNotMem, hnd⟩, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hc.1, x :: rest, Nat.le_refl _, ⟨hp, tp, hc, hx, hrest⟩⟩
    · obtain ⟨hne, ys, hyl, hys⟩ := hall q hq'
      exact ⟨hne, ys, Nat.le_succ_of_le hyl, hys⟩

private theorem v2_listRealizes_len_lt {α : Type} {H : LkHeapMap}
    {P : α → BitVec 64 → Prop} {xs : List α} {p : BitVec 64}
    (h : LkListRealizes H LkPersistMap.empty P xs p) : xs.length < 2 ^ 64 := by
  obtain ⟨ps, hlen, hnd, hall⟩ := v2_listRealizes_ptrs h
  let L : List Nat := ps.map (fun q => q.toNat - 1)
  have hndL : L.Nodup := by
    have hne0 : ∀ q ∈ ps, q ≠ 0#64 := fun q hq => (hall q hq).1
    clear hall hlen h
    induction ps with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      refine List.nodup_cons.mpr ⟨fun hm => ?_,
        ih hnd.2 (fun q hq => hne0 q (List.mem_cons_of_mem a hq))⟩
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
      have ha0 : a.toNat ≠ 0 := fun hz => hne0 a (List.mem_cons_self ..) (BitVec.eq_of_toNat_eq hz)
      have hb0 : b.toNat ≠ 0 := fun hz =>
        hne0 b (List.mem_cons_of_mem a hb) (BitVec.eq_of_toNat_eq hz)
      dsimp only at hba
      have heq : b = a := BitVec.eq_of_toNat_eq (by omega)
      exact hnd.1 (heq ▸ hb)
  have hbdL : ∀ x ∈ L, x < 2 ^ 64 - 1 := fun x hx => by
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have hq0 : q.toNat ≠ 0 := fun hz => (hall q hq).1 (BitVec.eq_of_toNat_eq hz)
    have hlt := q.isLt
    omega
  have hle := nodup_nat_length_le (2 ^ 64 - 1) L hndL hbdL
  have hLlen : L.length = xs.length := by simp [L, hlen]
  omega

private theorem liveCtor_sep {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {tg : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tg objs sc) :
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.toNat = tg ∧ hdr.other.toNat = objs.length ∧ True ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; simp only [LkObjPayload.atPtr] at hm
    exact ⟨o.hdr,
      region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ R,
      htag, hoth, trivial, by fperm hm⟩
  · cases hp

private theorem v2_region_split_arr64 {p : BitVec 64} {a b : Nat} (hab : a ≤ b)
    (hb : b < 2 ^ 64) (hk : ∃ k, a = 8 * k) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p b ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = a / 8 ∧
      (array64 p xs ⋆ region (p + BitVec.ofNat 64 a) (b - a) ⋆ R) m := by
  obtain ⟨k, rfl⟩ := hk
  rw [region_split_at (a := 8 * k) (b := b) hab (by omega)] at hm
  obtain ⟨m1, m2, hu, hd, hr1, hm2⟩ := sep_iff.mp (by fperm hm :
    (region p (8 * k) ⋆ (region (p + BitVec.ofNat 64 (8 * k)) (b - 8 * k) ⋆ R)) m)
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 k (by omega) hr1
  have h1 := sep_iff.mpr ⟨m1, m2, hu, hd, hxs, hm2⟩
  exact ⟨xs, by omega, by fperm h1⟩

private theorem v2_ai_cell64_mem_base {a v : BitVec 64} {m : Mem 64}
    (hm : cell64 a v m) : a ∈ m := by
  have h1 : m = (Int.toBytes 8 v.toInt).At a := hm.symm
  rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
    get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
  simp [BitVec.sub_self, Int.toBytes_length]

private theorem v2_ai_env_mem_mono_ext {d : LkDecodeEnvData} {envRaw : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, d.es ≠ 0#64 → extA d.es = some c → extB d.es = some c)
    {m : Mem 64} (h : d.mem (HA, extA) envRaw m) : d.mem (HB, extB) envRaw m := by
  unfold LkDecodeEnvData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => simp only [htok] at h ⊢
    | some c => simp only [htok] at h ⊢; exact ⟨h.1, ⟨hRaw c hes h.2.1.1, h.2.1.2⟩, h.2.2⟩

private theorem v2_listRealizes_to_memAt {α : Type} {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {P : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs p →
      lkListMemAt (fun _ _ => True) m xs p
  | [], _, h => h
  | _ :: _, p, h => by
    rcases h with ⟨hp, tp, hc, _, hrest⟩
    obtain ⟨hdr, R, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    refine ⟨hc.2.1, hdr, hp, tp, bytes (p + 24#64) [] ⋆ R, htag1, ?_, trivial,
      v2_listRealizes_to_memAt hinv hrest⟩
    have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) hp ⋆
        cell64 (p + 8#64 + 8#64) tp ⋆ (bytes (p + 24#64) [] ⋆ R)) m := by
      simp only [array64, List.length_cons, List.length_nil] at hm
      have h24 : BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = 24#64 := by decide
      rw [h24, show (8 : BitVec 64) = 8#64 from rfl] at hm; fperm hm
    rw [BitVec.add_assoc] at hm1
    exact hm1

private theorem v2_ctor_objTag_spec {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {tg : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tg objs sc)
    (htgLe : tg < 256) (Q : Post [i32]) (X : XPost)
    (hQ : Q (BitVec.ofNat 32 tg, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨hdr, R, htagEq, _, _, hm⟩ := liveCtor_sep hinv hc
  dsimp only [lkObjTagSpec]; rw [hc.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
  have ht32 : hdr.tag.setWidth 32 = BitVec.ofNat 32 tg := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, htagEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hdr, _, by fperm hm, by rw [ht32]; exact hQ⟩

private theorem v2_decl_unsafe_spec {rt decl lp npp tp : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {iu : Bool} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty decl 6 [lp, npp, tp] [if iu then 1 else 0])
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if iu then 1#32 else 0#32, ()) m) :
    lkDeclIsUnsafeInductSpec (decl, ()) m Q X := by
  obtain ⟨hdr, R, htagEq, _, _, hm⟩ := liveCtor_sep hinv hc
  have htag6 : hdr.tag = 6#8 := BitVec.eq_of_toNat_eq (by simpa using htagEq)
  have hsu := v2_ctor_scalar_u8 (rt := rt) hc (k := 0) (by simp) (by simp) m hinv Q X
  simp only [List.length_cons, List.length_nil] at hsu
  have hq' : Q ((BitVec.ofNat 8 (if iu then (1 : UInt8) else 0).toNat).setWidth 32, ()) m := by
    cases iu <;> simpa using hQ
  obtain ⟨u, Ru, hcell, hQu⟩ := hsu hq'
  refine ⟨hc.2.1, hdr, _, by fperm hm, ?_⟩
  rw [ite_eq_left htag6]
  have h32 : BitVec.ofNat 64 (8 + (3 * 8 + 0)) = 32#64 := by decide
  rw [h32] at hcell
  exact ⟨u, Ru, hcell, hQu⟩

private theorem v2_ai_early_ret_wp {Γ : Env} {Q : Post [i32]}
    {tcCtx rt pool envRaw stRaw hooks mrdP fuelP outErr : BitVec 64}
    {errP padP oe0 rc : BitVec 32} {rcArg : Arg Val i32}
    {H0 H1 : LkHeapMap} {ext0 : AllocMap}
    {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData} {R0 : Bag}
    {F : Mem 64 → Prop} {mF_actual m1 : Mem 64}
    (hRcVal : rcArg.val = rc)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hEnv1 : sfSafeEnvInv (H1, ext0) envRaw ed0)
    (hTc1 : sfSafeTcInv (H1, ext0) stRaw envRaw td0)
    (hAr1 : v2EnvRecArityOk (H1, ext0) ed0)
    (hNg0 : td0.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hInv1 : v2HeapInv H1 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hmFCall : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF_actual)
    (hSp1 : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (Eq mF_actual))
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
      td0.mem (H1, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H1, ext0) envRaw ⋆ Eq mF_actual) m1)
    (hQ : ∀ (rc' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      let F_call := fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, F_call oe0 mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
      (∃ mF', F_call rc' mF' ∧
        v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
        LkExtFramed ext' (td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆
          Eq mF') ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
      Q (rc', ()) m') :
    ∀ (e : Expr Val Cont [i32]),
      (e = .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool (by decide),
                   args := (Arg.var outErr, Arg.imm 0, ()) } (fun p =>
        .jnz (Arg.var p.1)
          (.store (t := i32) rcArg (Arg.var outErr) (.ret (rcArg, ())))
          (.ret (rcArg, ()))) ∨
       e = .group (sig := [[]])
         (fun _ => Blocks.cons (fun () => .ret (rcArg, ())) Blocks.nil)
         (fun J =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool (by decide),
                   args := (Arg.var outErr, Arg.imm 0, ()) } (fun p =>
             .jnz (Arg.var p.1)
               (.store (t := i32) rcArg (Arg.var outErr) (.jump J.1 ()))
               (.jump J.1 ())))) →
      wp Γ Q (fun _ _ _ _ => False) e m1 := by
  intro e he
  let F_call := fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
    (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
  have hPost' : ∀ mF' m', F_call rc mF' → (∀ q, q ∈ mF_actual → q ∈ mF') →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
       td0.mem (H1, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H1, ext0) envRaw ⋆ Eq mF') m' →
      Q (rc, ()) m' := fun mF' m' hmF' hDom hm' => by
    have hSp' : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (Eq mF') := by
      intro q c hq; rcases hSp1 q c hq with h | h | h | h | h | hF
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx =>
          hmx ▸ hDom q (hF mF_actual rfl)))))
    have hFr' : LkExtFramed ext0 (td0.mem (H1, ext0) stRaw rt pool envRaw ⋆
        ed0.mem (H1, ext0) envRaw ⋆ Eq mF') := v2ExtFramed_of_split hSp'
    exact hQ rc H1 ext0 ed0 td0 m' hle01 (fun _ _ _ _ h => h) hEnv1 hTc1 hAr1 hNg0 hInv1
      ⟨mF', hmF', hSp', hFr', hm'⟩
  have hStep : ∀ (k : Expr Val Cont [i32]),
      (∀ mF' m', F_call rc mF' → (∀ q, q ∈ mF_actual → q ∈ mF') →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
         td0.mem (H1, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H1, ext0) envRaw ⋆ Eq mF') m' →
        wp Γ Q (fun _ _ _ _ => False) k m') →
      wp Γ Q (fun _ _ _ _ => False)
        (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool (by decide),
                 args := (Arg.var outErr, Arg.imm 0, ()) } (fun p =>
          .jnz (Arg.var p.1)
            (.store (t := i32) rcArg (Arg.var outErr) k) k)) m1 := fun k hk => by
    by_cases ho : outErr = 0#64
    · rw [wp_let]
      refine ⟨fun h => absurd h (by simp [Arg.val, liftCmp, CmpOp.evalBits, ho]), fun _ => ?_⟩
      have hmF' : F_call rc mF_actual := by
        dsimp only [F_call] at hmFCall ⊢; rw [ite_eq_left ho] at hmFCall ⊢; exact hmFCall
      exact hk mF_actual m1 hmF' (fun _ h => h) hm1
    · have hmF_oe : (cell (t := i32) outErr oe0 ⋆
          (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ F)) mF_actual := by
        rw [ite_eq_right ho] at hmFCall; fperm hmFCall
      obtain ⟨hStOk, hmF_out⟩ := store_cell (t := i32) rc (by decide) hmF_oe
      let mF' := storeMem mF_actual i32 outErr rc
      have hDom' : ∀ q, q ∈ mF_actual → q ∈ mF' := fun q hq => by
        dsimp only [mF', storeMem]
        rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl hq
      have hM : (Eq mF_actual ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
           td0.mem (H1, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H1, ext0) envRaw)) m1 := by fperm hm1
      have hStOk1 : storeOk m1 i32 outErr := storeOk_frame hM hStOk
      have hStore1 := storeMem_frame hM hStOk rc
      rw [wp_let]
      refine ⟨fun _ => ?_, fun h => absurd h (by simp [Arg.val, liftCmp, CmpOp.evalBits, ho])⟩
      rw [wp_store]; refine ⟨hStOk1, ?_⟩
      rw [hRcVal]
      refine hk mF' (storeMem m1 i32 outErr rc) ?_ hDom' (by fperm hStore1)
      dsimp only [F_call]; rw [ite_eq_right ho]; fperm hmF_out
  rcases he with rfl | rfl
  · exact hStep (.ret (rcArg, ())) (fun mF' m' hmF' hDom hm' => by
      change Q (rcArg.val, ()) m'; rw [hRcVal]; exact hPost' mF' m' hmF' hDom hm')
  · refine wp_join_group (ts := [])
      (fun () m' => ∃ mF', F_call rc mF' ∧ (∀ q, q ∈ mF_actual → q ∈ mF') ∧
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
         td0.mem (H1, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H1, ext0) envRaw ⋆ Eq mF') m')
      (fun _J () m' ⟨mF', hmF', hDom, hm'⟩ => by
        change Q (rcArg.val, ()) m'; rw [hRcVal]; exact hPost' mF' m' hmF' hDom hm')
      (fun J hJ => hStep (.jump J ()) (fun mF' m' hmF' hDom hm' => by
        exact hJ () m' ⟨mF', hmF', hDom, hm'⟩))

/-! ## 2. Stage After `c0_mheap_malloc` (`v2_ai_init_st_wp`) -/

/-- Continuation starting immediately after `if (st_raw == 0ULL)` in `lk_sf_v2_ad_add_inductive`. -/
@[expose] def v2AiAfterMallocExpr
    (tcCtx rt pool envRaw decl outErr npBox lparams indType ctors nctors st : BitVec 64) :
    Expr Val Cont [i32] :=
  let e0 := lk_sf_v2_ad_add_inductive_body Val Cont (tcCtx, rt, pool, envRaw, decl, outErr, ())
  let e1 := v2KCall (bs := [i64]) (npBox, ()) (v2AiSkipTo "lk_decl_induct_nparams" 30 e0)
  let e1a := v2DrSkip 2 (v2KCall (bs := [i32]) (1#32, ()) (v2AiSkipTo "lk_is_scalar" 5 e1))
  let e1b := match e1a with
    | .let_ (ts := [Ty.bits 64]) _ k => k (npBox >>> 1#64, ())
    | e => e
  let e2 := v2KCall (bs := [i64]) (lparams, ()) (v2AiSkipTo "lk_decl_induct_lparams" 20 e1b)
  let e3 := v2KCall (bs := [i64]) (indType, ()) (v2AiSkipTo "lk_ctor_get" 10 e2)
  let e4 := v2KCall (bs := [i64]) (ctors, ()) (v2AiSkipTo "lk_indtype_ctors" 10 e3)
  let e5 := v2KCall (bs := [i64]) (nctors, ()) (v2AiSkipTo "lk_list_len" 10 e4)
  v2DrSkip 2 (v2KCall (bs := [i64]) (st, ()) (v2AiSkipTo "c0_mheap_malloc" 15 e5))

private theorem v2_ai_ext_insert_ne {ext0 : AllocMap} {st q : BitVec 64} {c : Nat}
    (hNone : ext0 st = none) (hq : ext0 q = some c) : q ≠ st := fun h => by
  subst h; rw [hNone] at hq; cases hq

private theorem v2_ai_ngen_oom_wp {Γ : Env} {Q : Post [i32]}
    {tcCtx rt pool envRaw outErr st stRaw hooks mrdP fuelP lparams nparams indType
      indName origTy ctors nctors : BitVec 64}
    {errP padP oe0 : BitVec 32}
    {stCap : Nat} {par0 idx0 min0 add0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 ra0 : List (BitVec 64)}
    {H0 H9 : LkHeapMap} {ext0 : AllocMap}
    {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData} {R0 : Bag}
    {F : Mem 64 → Prop} {mF_actual m9 : Mem 64}
    (hLctxDest : Γ.Has "lk_lctx_destroy" v2LctxDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap) (hstFit : st.toNat + stCap < 2 ^ 64)
    (hstNone : ext0 st = none)
    (hparL : par0.length = 16) (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (haddL : add0.length = 68) (hseenL : seen0.length = 64) (htaL : ta0.length = 32)
    (htiL : ti0.length = 16) (huiL : ui0.length = 16) (hbuL : bu0.length = 64)
    (huvL : uv0.length = 64) (hvvL : vv0.length = 64) (hxsL : xs0.length = 32)
    (hraL : ra0.length = 64)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hAr0 : v2EnvRecArityOk (H0, ext0) ed0)
    (hNg0 : td0.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hle09 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag R0)))) H0 H9)
    (hInv9 : v2HeapInv H9 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hmFCall : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF_actual)
    (hSp0 : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (Eq mF_actual))
    (hFrNg : LkExtFramed (ext0.insert st stCap)
      (region (st + 192#64) 16 ⋆
        (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
           nctors 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 ⋆
         sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
         (cell64 (st + 208#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
          cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
          cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
          cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64) ⋆
         v2IndStArrsMem st par0 idx0 min0 add0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 ra0 stRaw ⋆
         region (st + 4952#64) (stCap - 4952) ⋆
         td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual)))
    (hm9 : (LkTwoZoneExtInv rt H9 LkPersistMap.empty (ext0.insert st stCap) ⋆
      region (st + 192#64) 16 ⋆
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 ⋆
       sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
       (cell64 (st + 208#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
        cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
        cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
        cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64) ⋆
       v2IndStArrsMem st par0 idx0 min0 add0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 ra0 stRaw ⋆
       region (st + 4952#64) (stCap - 4952) ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual)) m9)
    (hQ : ∀ (rc' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      let F_call := fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, F_call oe0 mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
      (∃ mF', F_call rc' mF' ∧
        v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
        LkExtFramed ext' (td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆
          Eq mF') ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
      Q (rc', ()) m') :
    wp Γ Q (fun _ _ _ _ => False)
      (.call (as := [i64, i64]) (bs := []) "lk_lctx_destroy"
        (Arg.var rt, Arg.var (st + 168#64), ()) fun _ =>
        .call (as := [i64, i64]) (bs := []) "c0_mheap_free"
          (Arg.var rt, Arg.var st, ()) fun _ =>
          .group (sig := [[]])
            (fun _ => Blocks.cons (fun () => .ret (Arg.imm 15, ())) Blocks.nil)
            (fun J =>
              .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool (by decide),
                      args := (Arg.var outErr, Arg.imm 0, ()) } fun p =>
                .jnz (Arg.var p.1)
                  (.store (t := i32) (Arg.imm 15) (Arg.var outErr) (.jump J.1 ()))
                  (.jump J.1 ()))) m9 := by
  let ext1 : AllocMap := ext0.insert st stCap
  have hInv9_lc : v2HeapInv H9 (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd td0.bag (bagAdd ed0.bag R0))) := by
    have h1 := v2HeapInv_add_scalar hInv9 (Or.inr (by decide : isTaggedScalar 1#64 = true))
    have hEq : rcAdd1 (bagAdd td0.bag (bagAdd ed0.bag R0)) 1#64 =
        bagAdd (v2BagOfOptPtr 1#64) (bagAdd td0.bag (bagAdd ed0.bag R0)) := by
      funext q; simp [rcAdd1, bagAdd, v2BagOfOptPtr, bagSingle]; omega
    exact hEq ▸ h1
  let StHdr1 := v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName
    origTy ctors nctors 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32
  let StCnt1 := cell64 (st + 208#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
    cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
    cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
    cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64
  let StArrs1 := v2IndStArrsMem st par0 idx0 min0 add0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 ra0 stRaw
  let F_lcd := StHdr1 ⋆ region (st + 192#64) 16 ⋆ StCnt1 ⋆ StArrs1 ⋆
    region (st + 4952#64) (stCap - 4952) ⋆
    td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual
  apply wp_call_of_spec; apply hLctxDest; dsimp only [vals, Arg.val, v2LctxDestroySpec]
  refine ⟨1#64, 0#64, pool, H9, ext1, bagAdd td0.bag (bagAdd ed0.bag R0), F_lcd,
    hInv9_lc,
    (fun q c hq mx hmx => hFrNg q c hq mx (by
      dsimp only [F_lcd, StHdr1, StCnt1, StArrs1] at hmx ⊢; fperm hmx)),
    (by dsimp only [F_lcd, StHdr1, StCnt1, StArrs1] at hm9 ⊢; fperm hm9),
    fun H10 m10 hle9_10 _ hInv10 hm10 => ?_⟩
  obtain ⟨ngArr, hngL, hmNgSp⟩ := v2_region_split_arr64 (a := 16) (b := 16)
    (by decide) (by decide) ⟨2, rfl⟩
    (by dsimp only [F_lcd] at hm10; fperm hm10 : (region (st + 192#64) 16 ⋆ _) m10)
  rcases ngArr with _ | ⟨ngP0, _ | ⟨ngI0, _ | _⟩⟩ <;> simp at hngL
  have hmReg4952 : (region st 4952 ⋆
      (region (st + 4952#64) (stCap - 4952) ⋆
       LkTwoZoneExtInv rt H10 LkPersistMap.empty ext1 ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual)) m10 :=
    v2_indSt_to_region4952 hparL hidxL hminL haddL hseenL htaL htiL huiL
      hbuL huvL hvvL hxsL hraL (by
        unfold v2IndStCtxMem sfNameGenMem
        dsimp only [StHdr1, StCnt1, StArrs1] at hmNgSp
        unfold v2IndStArrsMem at hmNgSp
        simp only [array64, Nat.sub_self, region_zero, sep_emp] at hmNgSp
        rw [show (8 : BitVec 64) = 8#64 from rfl] at hmNgSp
        fperm hmNgSp)
  have hmRegCap : ((region st 4952 ⋆ region (st + 4952#64) (stCap - 4952)) ⋆
      (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext1 ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual)) m10 := by fperm hmReg4952
  rw [region_merge_eq (n := stCap) (by omega) (by omega)] at hmRegCap
  have hErEq : AllocMap.erase ext1 st = ext0 := by
    funext q; by_cases hqs : q = st
    · subst hqs; simp [AllocMap.erase, hstNone]
    · simp [ext1, AllocMap.erase, hqs]
  have hle0_10 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag R0)))) H0 H10 :=
    lkHeapLeOn_reach_trans hle09 hle9_10
  have hEnv10 : sfSafeEnvInv (H10, ext0) envRaw ed0 :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv0
      (lkDecodePreservesOn_of_heapLeOn
        (hle0_10.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h) hInv10.1.1
  have hTc10 : sfSafeTcInv (H10, ext0) stRaw envRaw td0 :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc0
      (lkDecodePreservesOn_of_heapLeOn
        (hle0_10.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h)
  have hAr10 : v2EnvRecArityOk (H10, ext0) ed0 :=
    v2_pos_envRecArityOk_mono (R := bagAdd td0.bag R0) hEnv0 hAr0 hInv10.1.1
      (hle0_10.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
  have hFrEr : LkExtFramed (AllocMap.erase ext1 st)
      (td0.mem (H10, ext0) stRaw rt pool envRaw ⋆
       ed0.mem (H10, ext0) envRaw ⋆ Eq mF_actual) := by
    rw [hErEq]; exact v2ExtFramed_of_split hSp0
  have hm10_fr : (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext1 ⋆ region st stCap ⋆
      (td0.mem (H10, ext0) stRaw rt pool envRaw ⋆
       ed0.mem (H10, ext0) envRaw ⋆ Eq mF_actual)) m10 := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H0) (HB := H10))
      (by fperm hmRegCap : (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ _) m10)
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H0) (HB := H10))
      (by fperm h1)
    fperm h2
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
  refine lkTwoZoneExt_free_buf hstNe (by omega)
    (by simp [ext1]) hFrEr hm10_fr fun m11 hm11 => ?_
  rw [hErEq] at hm11
  exact v2_ai_early_ret_wp (rc := 15#32) (rcArg := Arg.imm 15) (by decide)
    (hle0_10.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
    hEnv10 hTc10 hAr10 hNg0 hInv10 hmFCall hSp0 (by fperm hm11) hQ _ (Or.inr rfl)

private theorem v2_ai_ngen_ok_wp {Γ : Env} {Q : Post [i32]}
    {tcCtx rt pool envRaw decl outErr st stRaw hooks mrdP fuelP lparams nparams indType
      indName origTy ctors nctors ngPfx : BitVec 64}
    {errP padP oe0 : BitVec 32}
    {stCap : Nat} {par0 idx0 min0 add0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 ra0 : List (BitVec 64)}
    {H0 H9 : LkHeapMap} {ext0 : AllocMap}
    {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData} {R0 : Bag}
    {lps : List LkName} {indT : LkInductiveType} {indNm pfxNm : LkName} {origTyE : LkExpr}
    {F : Mem 64 → Prop} {mF_actual m9 : Mem 64}
    (hCheckType : Γ.Has "lk_v2_ind_check_type" (lkV2IndCheckTypeSpec rt pool))
    (hCheckFlags : Γ.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec)
    (hCheckCtors : Γ.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec rt pool))
    (hDeclInd : Γ.Has "lk_v2_ind_declare_ind_ctors" lkV2IndDeclareIndCtorsSpecSrc)
    (hDeclRec : Γ.Has "lk_v2_ind_declare_rec" (lkV2IndDeclareRecSpec rt pool))
    (hCheckRec : Γ.Has "lk_v2_ind_check_rec" (lkV2IndCheckRecSpec rt pool))
    (hClean : Γ.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hDestroy : Γ.Has "lk_v2_ind_destroy" lkV2IndDestroySpec)
    (hrtNe : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap)
    (hstFit : st.toNat + stCap < 2 ^ 64) (hstNone : ext0 st = none)
    (hnpLe : nparams.toNat ≤ 16) (hlpsNodup : lps.Nodup)
    (hncEq : nctors.toNat = indT.ctors.length) (hncLe : indT.ctors.length ≤ 64)
    (hparL : par0.length = 16) (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (haddL : add0.length = 68) (hseenL : seen0.length = 64) (htaL : ta0.length = 32)
    (htiL : ti0.length = 16) (huiL : ui0.length = 16) (hbuL : bu0.length = 64)
    (huvL : uv0.length = 64) (hvvL : vv0.length = 64) (hxsL : xs0.length = 32)
    (hraL : ra0.length = 64)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hAr0 : v2EnvRecArityOk (H0, ext0) ed0)
    (hNg0 : td0.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLps0 : LiveLpsIn H0 lparams lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lparams)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty indT indType)
    (hIndTR0 : HeapReach H0 (rcSupp R0) indType)
    (hIndNm0 : LiveNameIn H0 indName indNm) (hIndNmR0 : HeapReach H0 (rcSupp R0) indName)
    (hOrig0 : LiveExprIn H0 origTy origTyE) (hOrigR0 : HeapReach H0 (rcSupp R0) origTy)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      indT.ctors ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp R0) ctors)
    (hsub09 : LkHeapLeOn (fun _ => True) H0 H9)
    (hInv9 : v2HeapInv H9 (rcAdd1 (bagAdd td0.bag (bagAdd ed0.bag R0)) ngPfx))
    (hPfx9 : LiveNameIn H9 ngPfx pfxNm)
    (hmFCall : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF_actual)
    (hSp1 : v2ExtFramedSplit (ext0.insert st stCap) st stRaw envRaw ed0 td0 (Eq mF_actual))
    (hm9 : (LkTwoZoneExtInv rt H9 LkPersistMap.empty (ext0.insert st stCap) ⋆
      sfNameGenMem (st + 192#64) ngPfx 0#64 ⋆
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 ⋆
       sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
       (cell64 (st + 208#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
        cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
        cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
        cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64) ⋆
       v2IndStArrsMem st par0 idx0 min0 add0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 ra0 stRaw ⋆
       region (st + 4952#64) (stCap - 4952) ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual)) m9)
    (hQ : ∀ (rc' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      let F_call := fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, F_call oe0 mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
      (∃ mF', F_call rc' mF' ∧
        v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
        LkExtFramed ext' (td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆
          Eq mF') ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
      Q (rc', ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2AiPhases13Expr tcCtx rt pool envRaw decl outErr st) m9 := by
  let ext1 : AllocMap := ext0.insert st stCap
  have hKeep01 : ∀ q c, ext0 q = some c → ext1 q = some c := fun q c hq => by
    have hne := v2_ai_ext_insert_ne hstNone hq
    simp only [ext1, AllocMap.insert, hne, ↓reduceIte]; exact hq
  have hle09_all : ∀ R, LkHeapLeOn R H0 H9 := fun _ => hsub09.anti fun _ _ => trivial
  have hEnv9 : sfSafeEnvInv (H9, ext1) envRaw ed0 :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv0
      (lkDecodePreservesOn_of_heapLeOn (hle09_all _) fun _ _ _ => hKeep01 _ _) hInv9.1.1
  have hTc9 : sfSafeTcInv (H9, ext1) stRaw envRaw td0 :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc0
      (lkDecodePreservesOn_of_heapLeOn (hle09_all _) fun _ _ _ => hKeep01 _ _)
  have hAr9 : v2EnvRecArityOk (H9, ext1) ed0 :=
    v2_pos_envRecArityOk_mono (R := bagAdd td0.bag R0) hEnv0 hAr0 hInv9.1.1 (hle09_all _)
  have hPfxNe : ngPfx ≠ 0#64 := by
    cases pfxNm with
    | anonymous => rw [hPfx9]; decide
    | str _ _ => rcases hPfx9 with ⟨_, _, hc, _⟩; exact hc.1
    | num _ _ => rcases hPfx9 with ⟨_, _, hc, _⟩; exact hc.1
  have hInv9' : v2HeapInv H9 (bagAdd td0.bag (bagAdd ed0.bag (bagAdd
      (v2IndStBag min0 idx0 par0 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        1#64 ngPfx) R0))) := by
    have h1 := v2HeapInv_add_scalar hInv9 (Or.inr (by decide : isTaggedScalar 1#64 = true))
    have hEq : rcAdd1 (rcAdd1 (bagAdd td0.bag (bagAdd ed0.bag R0)) ngPfx) 1#64 =
        bagAdd td0.bag (bagAdd ed0.bag (bagAdd
          (v2IndStBag min0 idx0 par0 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 1#64 ngPfx) R0)) := by
      funext q
      have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
      have h1ne : (1#64 : BitVec 64) ≠ 0#64 := by decide
      simp only [rcAdd1, v2IndStBag, h0n, v2BagOfArrPrefix, v2BagOfOptPtr, hPfxNe,
        h1ne, ↓reduceIte, bagAdd, bagEmpty, bagSingle]
      split <;> split <;> omega
    exact hEq ▸ h1
  have hm9' : (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext1 ⋆
      td0.mem (H9, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H9, ext1) envRaw ⋆
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName
         origTy ctors nctors 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32
         0#32 0#32 ⋆
       v2IndStCtxMem st 1#64 0#64 pool ngPfx 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         0#64 0#64 ⋆
       v2IndStArrsMem st par0 idx0 min0 add0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 ra0 stRaw ⋆
       region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) m9 := by
    have h1 := sep_mono (fun _ => v2_tc_mem_mono_ext (HA := H0) (HB := H9)
        (extA := ext0) (extB := ext1) (fun _ _ _ => hKeep01 _ _))
      (by fperm hm9 : (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ _) m9)
    have h2 := sep_mono (fun _ => v2_ai_env_mem_mono_ext (HA := H0) (HB := H9)
        (extA := ext0) (extB := ext1) (fun _ _ => hKeep01 _ _))
      (by fperm h1 : (ed0.mem (H0, ext0) envRaw ⋆ _) m9)
    unfold v2IndStCtxMem; fperm h2
  have hSp1_st : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed0 td0
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName
         origTy ctors nctors 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32
         0#32 0#32 ⋆
       v2IndStCtxMem st 1#64 0#64 pool ngPfx 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         0#64 0#64 ⋆
       v2IndStArrsMem st par0 idx0 min0 add0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 ra0 stRaw ⋆
       region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) := by
    intro q c hq
    rcases hSp1 q c hq with ⟨_, rfl⟩ | h | h | h | h | hF
    · right; right; right; right; right
      intro mx hmx
      exact sep_mem_of_left
        (by unfold v2IndStHdrMem at hmx; fperm hmx : (cell64 q rt ⋆ _) mx)
        (fun _ => v2_ai_cell64_mem_base)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · right; right; right; right; right
      intro mx hmx
      exact sep_mem_of_left (by fperm hmx : (Eq mF_actual ⋆ _) mx) hF
  have hSt9 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32
      1#64 0#64 ngPfx 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      par0 idx0 min0 add0 seen0 ta0 ti0 ui0 bu0 uv0 vv0 xs0 ra0 []
      H9 ext1 ed0 td0 m9 :=
    ⟨by simp [ext1], hparL, hidxL, hminL, haddL, hseenL,
     htaL, htiL, huiL, hbuL, huvL, hvvL, hxsL, hraL,
     by simp, by simp, by simp, by simp, fun k hk _ => by simp at hk,
     hle09_all _, fun q c _ _ => hKeep01 q c, hEnv9, hTc9, hAr9, hNg0,
     LiveLctxChainMemSafe.nil, hInv9', hSp1_st, hm9'⟩
  exact v2_ai_phases13_wp (decl := decl)
    hCheckType hCheckFlags hCheckCtors hDeclInd hDeclRec hCheckRec hClean hDestroy
    hrtNe hstNe hcap4952 hstFit hnpLe hlpsNodup hncEq hncLe
    hLps0 hLpsR0 hIndT0 hIndTR0 hIndNm0 hIndNmR0 hOrig0 hOrigR0 hCtors0 hCtorsR0
    hPfx9 hmFCall hSt9 hQ

/-- Struct initialization (`v2_region4952_to_indSt` + header/counter/`tc_ctx` stores +
`lk_lctx_init`
+ `lk_ngen_init_kernel_fresh` + OOM cleanup) handing off to `v2_ai_phases13_wp`. -/
theorem v2_ai_init_st_wp {Γ : Env} {Q : Post [i32]}
    {tcCtx rt pool envRaw decl outErr st stRaw hooks mrdP fuelP npBox lparams indType
      indName origTy ctors nctors : BitVec 64}
    {errP padP oe0 : BitVec 32}
    {stCap : Nat} {H0 : LkHeapMap} {ext0 : AllocMap}
    {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData} {R0 : Bag}
    {lps : List LkName} {indT : LkInductiveType} {indNm : LkName} {origTyE : LkExpr}
    {F : Mem 64 → Prop} {mF_actual m1 : Mem 64}
    (hIndNmGet : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hIndTyGet : Γ.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hLctxInit : Γ.Has "lk_lctx_init" sfLctxInitSpec)
    (hLctxDest : Γ.Has "lk_lctx_destroy" v2LctxDestroySpec)
    (hNgenInit : Γ.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hCheckType : Γ.Has "lk_v2_ind_check_type" (lkV2IndCheckTypeSpec rt pool))
    (hCheckFlags : Γ.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec)
    (hCheckCtors : Γ.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec rt pool))
    (hDeclInd : Γ.Has "lk_v2_ind_declare_ind_ctors" lkV2IndDeclareIndCtorsSpecSrc)
    (hDeclRec : Γ.Has "lk_v2_ind_declare_rec" (lkV2IndDeclareRecSpec rt pool))
    (hCheckRec : Γ.Has "lk_v2_ind_check_rec" (lkV2IndCheckRecSpec rt pool))
    (hClean : Γ.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hDestroy : Γ.Has "lk_v2_ind_destroy" lkV2IndDestroySpec)
    (hrtNe : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap)
    (hstFit : st.toNat + stCap < 2 ^ 64) (hstNone : ext0 st = none)
    (hnpLe : (npBox >>> 1#64).toNat ≤ 16) (hlpsNodup : lps.Nodup)
    (hncEq : nctors.toNat = indT.ctors.length) (hncLe : indT.ctors.length ≤ 64)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hAr0 : v2EnvRecArityOk (H0, ext0) ed0)
    (hNg0 : td0.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hLps0 : LiveLpsIn H0 lparams lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lparams)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty indT indType)
    (hIndTR0 : HeapReach H0 (rcSupp R0) indType)
    (hIndCtor : ∃ cp, LkTwoZoneCtor H0 LkPersistMap.empty indType 0 [indName, origTy, cp]
      [if indT.isImpredicative then 1 else 0, if indT.isK then 1 else 0,
       if indT.hasProjections then 1 else 0, if indT.hasEta then 1 else 0,
       if indT.hasLargeElim then 1 else 0] ∧
      LiveNameIn H0 indName indNm ∧ LiveExprIn H0 origTy origTyE ∧
      LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
        indT.ctors ctors ∧ cp = ctors)
    (hmFCall : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF_actual)
    (hSp0 : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (Eq mF_actual))
    (hm1 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆ region st stCap ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual) m1)
    (hQ : ∀ (rc' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      let F_call := fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, F_call oe0 mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
      (∃ mF', F_call rc' mF' ∧
        v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
        LkExtFramed ext' (td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆
          Eq mF') ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
      Q (rc', ()) m') :
    wp Γ Q (fun _ _ _ _ => False)
      (v2AiAfterMallocExpr tcCtx rt pool envRaw decl outErr npBox lparams indType ctors nctors st)
        m1 := by
  let ext1 := ext0.insert st stCap
  let nparams := npBox >>> 1#64
  rcases hIndCtor with ⟨cp, hcInd, hIndNm0, hOrig0, hCtors0, hCpEq⟩
  rw [hCpEq] at hcInd
  have ⟨eNm, _, hIndNmGetSpec, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 0) (by simp) (by
    simp)
  have ⟨eTy, _, hIndTyGetSpec, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 1) (by simp) (by
    simp)
  have ⟨eCt, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 2) (by simp) (by simp)
  have hIndNmR0 : HeapReach H0 (rcSupp R0) indName := TwoZoneReach.step hIndTR0 eNm
  have hOrigR0 : HeapReach H0 (rcSupp R0) origTy := TwoZoneReach.step hIndTR0 eTy
  have hCtorsR0 : HeapReach H0 (rcSupp R0) ctors := TwoZoneReach.step hIndTR0 eCt
  have hKeep01 : ∀ q c, ext0 q = some c → ext1 q = some c := fun q c hq => by
    have hne := v2_ai_ext_insert_ne hstNone hq
    simp only [ext1, AllocMap.insert, hne, ↓reduceIte]; exact hq
  -- Split `region st stCap` into `4952` + slack and unpack struct cells
  have hmRegSp : ((region st 4952 ⋆ region (st + 4952#64) (stCap - 4952)) ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual)) m1 := by
    have h0 : (region st stCap ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
        td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
          Eq mF_actual)) m1 := by
      fperm hm1
    rw [region_split_at (a := 4952) (b := stCap) hcap4952 (by omega)] at h0
    exact h0
  obtain ⟨rt0, pl0, ev0, ts0, hk0, lp0, np0, it0, in0, ot0, ct0, nc0, lv0, ic0, rl0, el0, rn0,
    nz0, im0, ik0, hp0, he0, hl0, ir0, te0, npi0, ni0, nii0, mm0, mc0, nm0, na0, tf0,
    par0, idx0, min0, add0, seen0, ta0, ti0, ui0, bu0, uv0, vv0, xs0, ra0,
    cs0, ch0, cm0, cf0, ce0, cp0,
    hparL, hidxL, hminL, haddL, hseenL, htaL, htiL, huiL, hbuL, huvL, hvvL, hxsL, hraL, hmUnp⟩ :=
    v2_region4952_to_indSt (by fperm hmRegSp)
  -- Split `region (st + 168#64) 24` into `sfLocalCtxMem` cells
  obtain ⟨lcArr, hlcL, hmLcSp⟩ := v2_region_split_arr64 (a := 24) (b := 24) (by decide) (by decide)
    ⟨3, rfl⟩ (by fperm hmUnp : (region (st + 168#64) 24 ⋆ _) m1)
  rcases lcArr with _ | ⟨lh0, _ | ⟨ln0, _ | ⟨lpL0, _ | _⟩⟩⟩ <;> simp at hlcL
  have hmLc0 : (sfLocalCtxMem (st + 168#64) lh0 ln0 lpL0 ⋆
      v2IndStHdrMem st rt0 pl0 ev0 ts0 hk0 lp0 np0 it0 in0 ot0 ct0 nc0 lv0 ic0 rl0 el0 rn0
        nz0 im0 ik0 hp0 he0 hl0 ir0 te0 ⋆
      region (st + 192#64) 16 ⋆
      cell64 (st + 208#64) npi0 ⋆ cell64 (st + 216#64) ni0 ⋆ cell64 (st + 224#64) nii0 ⋆
      cell64 (st + 232#64) mm0 ⋆ cell64 (st + 240#64) mc0 ⋆ cell64 (st + 248#64) nm0 ⋆
      cell64 (st + 256#64) na0 ⋆ cell64 (st + 264#64) tf0 ⋆
      array64 (st + 272#64) par0 ⋆ array64 (st + 400#64) idx0 ⋆
      array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) add0 ⋆
      array64 (st + 1584#64) seen0 ⋆ array64 (st + 2096#64) ta0 ⋆
      array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
      array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
      array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
      array64 (st + 4400#64) ra0 ⋆
      sfCtxMem (st + 4912#64) cs0 ch0 cm0 cf0 ce0 cp0 ⋆
      region (st + 4952#64) (stCap - 4952) ⋆
      LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual) m1 := by
    unfold sfLocalCtxMem
    simp only [array64, Nat.sub_self, region_zero, sep_emp] at hmLcSp
    rw [show (8 : BitVec 64) = 8#64 from rfl, BitVec.add_assoc (st + 168#64) 8#64 8#64,
        show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hmLcSp
    fperm hmLcSp
  -- Expose `parent->st` and `parent->hooks` inside `Eq mF_actual` for reads
  have hParCells : ∀ (R : Mem 64 → Prop) (mx : Mem 64), (Eq mF_actual ⋆ R) mx →
      ∃ R', (cell64 tcCtx stRaw ⋆ cell64 (tcCtx + 8#64) hooks ⋆ R') mx := fun R mx hmx => by
    obtain ⟨mA, mB, hu, hd, hmA, hmB⟩ := sep_iff.mp hmx
    subst hmA
    have h1 : (cell64 tcCtx stRaw ⋆ cell64 (tcCtx + 8#64) hooks ⋆
        (cell64 (tcCtx + 16#64) mrdP ⋆ cell64 (tcCtx + 24#64) fuelP ⋆
         cell (t := i32) (tcCtx + 32#64) errP ⋆ cell (t := i32) (tcCtx + 36#64) padP ⋆
         (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F)) mF_actual := by
      unfold sfCtxMem at hmFCall; fperm hmFCall
    have h2 := sep_iff.mpr ⟨mF_actual, mB, hu, hd, h1, hmB⟩
    exact ⟨_, by fperm h2⟩
  -- Unfold `v2IndStHdrMem` and `sfCtxMem` on `st` so `sym => fsteps` executes all 37 stores cleanly
  let StArrsRest := array64 (st + 272#64) par0 ⋆ array64 (st + 400#64) idx0 ⋆
    array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) add0 ⋆
    array64 (st + 1584#64) seen0 ⋆ array64 (st + 2096#64) ta0 ⋆
    array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
    array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
    array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
    array64 (st + 4400#64) ra0 ⋆ region (st + 4952#64) (stCap - 4952)
  have hmFlat : (cell64 st rt0 ⋆ cell64 (st + 8#64) pl0 ⋆ cell64 (st + 16#64) ev0 ⋆
      cell64 (st + 24#64) ts0 ⋆ cell64 (st + 32#64) hk0 ⋆ cell64 (st + 40#64) lp0 ⋆
      cell64 (st + 48#64) np0 ⋆ cell64 (st + 56#64) it0 ⋆ cell64 (st + 64#64) in0 ⋆
      cell64 (st + 72#64) ot0 ⋆ cell64 (st + 80#64) ct0 ⋆ cell64 (st + 88#64) nc0 ⋆
      cell64 (st + 96#64) lv0 ⋆ cell64 (st + 104#64) ic0 ⋆ cell64 (st + 112#64) rl0 ⋆
      cell64 (st + 120#64) el0 ⋆ cell64 (st + 128#64) rn0 ⋆
      cell (t := i32) (st + 136#64) nz0 ⋆ cell (t := i32) (st + 140#64) im0 ⋆
      cell (t := i32) (st + 144#64) ik0 ⋆ cell (t := i32) (st + 148#64) hp0 ⋆
      cell (t := i32) (st + 152#64) he0 ⋆ cell (t := i32) (st + 156#64) hl0 ⋆
      cell (t := i32) (st + 160#64) ir0 ⋆ cell (t := i32) (st + 164#64) te0 ⋆
      sfLocalCtxMem (st + 168#64) lh0 ln0 lpL0 ⋆ region (st + 192#64) 16 ⋆
      cell64 (st + 208#64) npi0 ⋆ cell64 (st + 216#64) ni0 ⋆ cell64 (st + 224#64) nii0 ⋆
      cell64 (st + 232#64) mm0 ⋆ cell64 (st + 240#64) mc0 ⋆ cell64 (st + 248#64) nm0 ⋆
      cell64 (st + 256#64) na0 ⋆ cell64 (st + 264#64) tf0 ⋆
      cell64 (st + 4912#64) cs0 ⋆ cell64 (st + 4920#64) ch0 ⋆
      cell64 (st + 4928#64) cm0 ⋆ cell64 (st + 4936#64) cf0 ⋆
      cell (t := i32) (st + 4944#64) ce0 ⋆ cell (t := i32) (st + 4948#64) cp0 ⋆
      StArrsRest ⋆ LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual) m1 := by
    unfold v2IndStHdrMem sfCtxMem at hmLc0; dsimp only [StArrsRest]
    rw [BitVec.add_assoc st 4912#64 8#64, show (4912#64 : BitVec 64) + 8#64 = 4920#64 by decide,
        BitVec.add_assoc st 4912#64 16#64, show (4912#64 : BitVec 64) + 16#64 = 4928#64 by decide,
        BitVec.add_assoc st 4912#64 24#64, show (4912#64 : BitVec 64) + 24#64 = 4936#64 by decide,
        BitVec.add_assoc st 4912#64 32#64, show (4912#64 : BitVec 64) + 32#64 = 4944#64 by decide,
        BitVec.add_assoc st 4912#64 36#64, show (4912#64 : BitVec 64) + 36#64 = 4948#64 by
          decide] at hmLc0
    fperm hmLc0
  clear hm1 hmRegSp hmUnp hmLcSp hmLc0
  conv => arg 4; whnf
  -- First 3 stores (`st->rt`, `st->pool`, `st->env`) + `parent->st` & `parent->hooks` loads
  sym => fsteps_nogrp; ftactic =>
    rename_i m2 hm2
    obtain ⟨Rp2, hmP2⟩ := hParCells _ m2 (by fperm hm2)
    have hmP2_ld : (cell64 tcCtx stRaw ⋆ (cell64 (tcCtx + 8#64) hooks ⋆ Rp2)) m2 := by fperm hmP2
    rw [wp_load]; refine load_cell64_step _ hmP2_ld rfl ?_
    sym => fsteps_nogrp; ftactic =>
      rename_i m3 hm3
      obtain ⟨Rp3, hmP3⟩ := hParCells _ m3 (by fperm hm3)
      have hmP3_ld : (cell64 (tcCtx + 8#64) hooks ⋆ (cell64 tcCtx stRaw ⋆ Rp3)) m3 := by fperm hmP3
      rw [wp_load]; refine load_cell64_step _ hmP3_ld rfl ?_
      sym => fsteps_nogrp; ftactic =>
        rename_i m4 hm4
        have hLh4 : LkLiveHeapInv rt H0 m4 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hm4 :
            (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆ _) m4) hInv0.1.2.2.2.2.2.1
        apply wp_call_of_spec; apply hIndNmGet; dsimp only [vals, Arg.val]
        refine hIndNmGetSpec m4 hLh4 _ _ ?_
        clear hLh4
        sym => fsteps_nogrp; ftactic =>
          rename_i m5 hm5
          have hLh5 : LkLiveHeapInv rt H0 m5 :=
            lkTwoZoneExt_to_liveHeapInv (by fperm hm5 :
              (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆ _) m5) hInv0.1.2.2.2.2.2.1
          apply wp_call_of_spec; apply hIndTyGet; dsimp only [vals, Arg.val]
          refine hIndTyGetSpec m5 hLh5 _ _ ?_
          clear hLh5
          sym => fsteps_nogrp; ftactic =>
            rename_i m6 hm6
            obtain ⟨Rp6, hmP6⟩ := hParCells _ m6 (by fperm hm6)
            have hmP6_ld : (cell64 tcCtx stRaw ⋆ (cell64 (tcCtx + 8#64) hooks ⋆ Rp6)) m6 := by
              fperm hmP6
            rw [wp_load]; refine load_cell64_step _ hmP6_ld rfl ?_
            sym => fsteps_nogrp; ftactic =>
              rename_i m7 hm7
              apply wp_call_of_spec; apply hLctxInit; dsimp only [vals, Arg.val, sfLctxInitSpec]
              refine ⟨lh0, ln0, lpL0, _, by fperm hm7, fun m8 hm8 => ?_⟩
              -- Now call `lk_ngen_init_kernel_fresh(rt, &st->ngen)`!
              have hSp1 : v2ExtFramedSplit ext1 st stRaw envRaw ed0 td0 (Eq mF_actual) := by
                intro q c hq; by_cases hqs : q = st
                · exact Or.inl ⟨hstNe, hqs⟩
                · have hq0 : ext0 q = some c := by
                    simp only [ext1, AllocMap.insert, hqs, ↓reduceIte] at hq; exact hq
                  rcases hSp0 q c hq0 with ⟨h0, _⟩ | h | h | h | h | hF
                  · exact absurd rfl h0
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hF))))
              let StHdr1 := v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType
                indName origTy ctors nctors 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#32
                0#32 0#32 0#32
              let StCnt1 := cell64 (st + 208#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
                cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
                cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
                cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64
              let StArrs1 := v2IndStArrsMem st par0 idx0 min0 add0 seen0 ta0 ti0 ui0 bu0 uv0 vv0
                xs0 ra0 stRaw
              let F_ng := StHdr1 ⋆ sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ StCnt1 ⋆ StArrs1 ⋆
                region (st + 4952#64) (stCap - 4952) ⋆
                td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual
              have hFrNg : LkExtFramed ext1 (region (st + 192#64) 16 ⋆ F_ng) :=
                fun q c hq mx hmx => by
                  by_cases hqs : q = st
                  · subst hqs
                    exact sep_mem_of_left
                      (by
                        dsimp only [F_ng, StHdr1] at hmx; unfold v2IndStHdrMem at hmx; fperm hmx :
                          (cell64 q rt ⋆ _) mx)
                      (fun _ => v2_ai_cell64_mem_base)
                  · have hq0 : ext0 q = some c := by
                      simp only [ext1, AllocMap.insert, hqs, ↓reduceIte] at hq; exact hq
                    exact sep_mem_of_left
                      (by
                        dsimp only [F_ng] at hmx; fperm hmx :
                          ((td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
                          ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual) ⋆ _) mx)
                      (fun _ => v2ExtFramed_of_split hSp0 q c hq0 _)
              have hm8_ng : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
                  region (st + 192#64) 16 ⋆ F_ng) m8 := by
                dsimp only [F_ng, StHdr1, StCnt1, StArrs1]
                unfold v2IndStHdrMem v2IndStArrsMem sfCtxMem
                dsimp only [StArrsRest] at hm8
                rw [BitVec.add_assoc st 4912#64 8#64,
                    show (4912#64 : BitVec 64) + 8#64 = 4920#64 by decide,
                    BitVec.add_assoc st 4912#64 16#64,
                    show (4912#64 : BitVec 64) + 16#64 = 4928#64 by decide,
                    BitVec.add_assoc st 4912#64 24#64,
                    show (4912#64 : BitVec 64) + 24#64 = 4936#64 by decide,
                    BitVec.add_assoc st 4912#64 32#64,
                    show (4912#64 : BitVec 64) + 32#64 = 4944#64 by decide,
                    BitVec.add_assoc st 4912#64 36#64,
                    show (4912#64 : BitVec 64) + 36#64 = 4948#64 by decide]
                fperm hm8
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hNgenInit; dsimp only [vals, Arg.val, v2NgenInitSpec]
                refine ⟨H0, ext1, bagAdd td0.bag (bagAdd ed0.bag R0), F_ng,
                  hInv0, hFrNg, hm8_ng, fun H9 m9 hle09 hInv9 hm9 => ?_,
                  fun ngPfx pfxNm H9 m9 hsub09 hInv9 hPfx9 hm9 => ?_⟩
                · -- OOM (`lk_ngen_init_kernel_fresh == 0`): hand off to `v2_ai_ngen_oom_wp`!
                  rw [wp_let]
                  refine ⟨fun _ => ?_, fun h => by simp [Arg.val, liftCmp, CmpOp.evalBits] at h⟩
                  rw [wp_let]
                  exact v2_ai_ngen_oom_wp hLctxDest hFree hstNe hcap4952 hstFit hstNone
                    hparL hidxL hminL haddL hseenL htaL htiL huiL hbuL huvL hvvL hxsL hraL
                    hEnv0 hTc0 hAr0 hNg0 hle09 hInv9 hmFCall hSp0
                    (by dsimp only [F_ng, StHdr1, StCnt1, StArrs1] at hFrNg; exact hFrNg)
                    (by dsimp only [F_ng, StHdr1, StCnt1, StArrs1] at hm9; exact hm9) hQ
                · -- Success (`lk_ngen_init_kernel_fresh == 1`): hand off to `v2_ai_ngen_ok_wp`!
                  rw [wp_let]
                  refine ⟨fun h => by simp [Arg.val, liftCmp, CmpOp.evalBits] at h, fun _ => ?_⟩
                  have hOk := v2_ai_ngen_ok_wp (decl := decl)
                    hCheckType hCheckFlags hCheckCtors hDeclInd hDeclRec hCheckRec hClean hDestroy
                    hrtNe hstNe hcap4952 hstFit hstNone hnpLe hlpsNodup hncEq hncLe
                    hparL hidxL hminL haddL hseenL htaL htiL huiL hbuL huvL hvvL hxsL hraL
                    hEnv0 hTc0 hAr0 hNg0 hLps0 hLpsR0 hIndT0 hIndTR0 hIndNm0 hIndNmR0
                    hOrig0 hOrigR0 hCtors0 hCtorsR0 hsub09 hInv9 hPfx9 hmFCall hSp1
                    (by dsimp only [F_ng, StHdr1, StCnt1, StArrs1] at hm9; exact hm9) hQ
                  conv at hOk => arg 4; whnf
                  exact hOk

/-! ## 3. Full Entrypoint `lk_sf_v2_ad_add_inductive_wp` (`32/32`) -/

/-- Complete total memory safety (`XPost := False`, `M = 0`, `fuel = 128`, `0` leaks) of
`lk_sf_v2_ad_add_inductive` (`32/32`). -/
theorem lk_sf_v2_ad_add_inductive_wp (Γ : Env) (rt pool : BitVec 64)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hDeclKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hDeclUnsafe : Γ.Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec)
    (hDeclNparams : Γ.Has "lk_decl_induct_nparams" (lkFieldGetSpec 1))
    (hDeclTypes : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hDeclLparams : Γ.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0))
    (hCtorGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDupLps : Γ.Has "lk_v2_ind_check_dup_lparams" lkV2IndCheckDupLparamsSpec)
    (hIndCtors : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hListLen : Γ.Has "lk_list_len" lkListLenSpec)
    (hIndNmGet : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hIndTyGet : Γ.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hLctxInit : Γ.Has "lk_lctx_init" sfLctxInitSpec)
    (hLctxDest : Γ.Has "lk_lctx_destroy" v2LctxDestroySpec)
    (hNgenInit : Γ.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hCheckType : Γ.Has "lk_v2_ind_check_type" (lkV2IndCheckTypeSpec rt pool))
    (hCheckFlags : Γ.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec)
    (hCheckCtors : Γ.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec rt pool))
    (hDeclInd : Γ.Has "lk_v2_ind_declare_ind_ctors" lkV2IndDeclareIndCtorsSpecSrc)
    (hDeclRec : Γ.Has "lk_v2_ind_declare_rec" (lkV2IndDeclareRecSpec rt pool))
    (hCheckRec : Γ.Has "lk_v2_ind_check_rec" (lkV2IndCheckRecSpec rt pool))
    (hClean : Γ.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hDestroy : Γ.Has "lk_v2_ind_destroy" lkV2IndDestroySpec) :
    ∀ xs m Q, lkSfV2AdAddInductiveSpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_sf_v2_ad_add_inductive.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_sf_v2_ad_add_inductive]
  rintro ⟨tcCtx, rtArg, poolArg, envRaw, decl, outErr, ⟨⟩⟩ m0 Q
    ⟨hRtEq, hPoolEq, stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, declV, R0, F,
     hrtNe, htcNe, henvNe, hstRawNe, hdeclNe, hEnv0, hTc0, hAr0, hNg0, hDecl0, hDeclR0,
     hInv0, hSp0_orig, _hFr0, hm0, hQ⟩
  subst rtArg; subst poolArg
  -- Pin concrete caller frame `mF_actual` so all 6 phases preserve `v2ExtFramedSplit` directly!
  obtain ⟨mZ0, mF_actual, hu0, hd0, hmZ0, hmFCall⟩ := sep_iff.mp (by fperm hm0 :
    ((LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw) ⋆
     (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F)) m0)
  have hm0' : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual) m0 := by
    have h1 := sep_iff.mpr ⟨mZ0, mF_actual, hu0, hd0, hmZ0, rfl⟩
    fperm h1
  have hSp0 : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (Eq mF_actual) := by
    intro q c hq; rcases hSp0_orig q c hq with h | h | h | h | h | hF
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => hmx ▸ hF mF_actual hmFCall))))
  have hLh0 : LkLiveHeapInv rt H0 m0 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm0' :
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ _) m0) hInv0.1.2.2.2.2.2.1
  have hEarly13 : ∀ (e : Expr Val Cont [i32]),
      (e = .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool (by decide),
                   args := (Arg.var outErr, Arg.imm 0, ()) } (fun p =>
        .jnz (Arg.var p.1)
          (.store (t := i32) (Arg.imm 13) (Arg.var outErr) (.ret (Arg.imm 13, ())))
          (.ret (Arg.imm 13, ()))) ∨
       e = .group (sig := [[]])
         (fun _ => Blocks.cons (fun () => .ret (Arg.imm 13, ())) Blocks.nil)
         (fun J =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool (by decide),
                   args := (Arg.var outErr, Arg.imm 0, ()) } (fun p =>
             .jnz (Arg.var p.1)
               (.store (t := i32) (Arg.imm 13) (Arg.var outErr) (.jump J.1 ()))
               (.jump J.1 ())))) →
      wp Γ Q (fun _ _ _ _ => False) e m0 :=
    v2_ai_early_ret_wp (rc := 13#32) (rcArg := Arg.imm 13) (by decide)
      (LkHeapLeOn.refl _ H0) hEnv0 hTc0 hAr0 hNg0 hInv0
      hmFCall hSp0 hm0' hQ
  unfold Func.wp lk_sf_v2_ad_add_inductive_body
  -- Guard 1: null / scalar check (`||` short-circuit join `J1`)
  refine wp_join_group (ts := []) (fun () mx => mx = m0)
    (fun _J1 () mx hmx => by
      subst hmx; exact hEarly13 _ (Or.inr rfl))
    (fun J1 hJ1 => by
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
        cases declV with
        | quotDecl =>
          have h9 : decl = 9#64 := hDecl0; subst h9
          have hsc : isTaggedScalar 9#64 = true := by decide
          rw [ite_eq_left hsc]
          sym => fsteps_nogrp; ftactic => rfl
        | axDecl v =>
          rcases hDecl0 with ⟨_, hcDecl, _⟩
          rw [hcDecl.2.1, ite_eq_right Bool.false_ne_true]
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (ts := []) (fun () mx => mx = m0)
              (fun _J2 () mx hmx => by subst hmx; exact hEarly13 _ (Or.inr rfl))
              (fun J2 hJ2 => by
                apply wp_call_of_spec; apply hDeclKind; dsimp only [vals, Arg.val]
                refine v2_ctor_objTag_spec hLh0 hcDecl (by decide) _ _ ?_
                sym => fsteps_nogrp; ftactic => rfl)
        | defnDecl v =>
          rcases hDecl0 with ⟨_, hcDecl, _⟩
          rw [hcDecl.2.1, ite_eq_right Bool.false_ne_true]
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (ts := []) (fun () mx => mx = m0)
              (fun _J2 () mx hmx => by subst hmx; exact hEarly13 _ (Or.inr rfl))
              (fun J2 hJ2 => by
                apply wp_call_of_spec; apply hDeclKind; dsimp only [vals, Arg.val]
                refine v2_ctor_objTag_spec hLh0 hcDecl (by decide) _ _ ?_
                sym => fsteps_nogrp; ftactic => rfl)
        | thmDecl v =>
          rcases hDecl0 with ⟨_, hcDecl, _⟩
          rw [hcDecl.2.1, ite_eq_right Bool.false_ne_true]
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (ts := []) (fun () mx => mx = m0)
              (fun _J2 () mx hmx => by subst hmx; exact hEarly13 _ (Or.inr rfl))
              (fun J2 hJ2 => by
                apply wp_call_of_spec; apply hDeclKind; dsimp only [vals, Arg.val]
                refine v2_ctor_objTag_spec hLh0 hcDecl (by decide) _ _ ?_
                sym => fsteps_nogrp; ftactic => rfl)
        | opaqueDecl v =>
          rcases hDecl0 with ⟨_, hcDecl, _⟩
          rw [hcDecl.2.1, ite_eq_right Bool.false_ne_true]
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (ts := []) (fun () mx => mx = m0)
              (fun _J2 () mx hmx => by subst hmx; exact hEarly13 _ (Or.inr rfl))
              (fun J2 hJ2 => by
                apply wp_call_of_spec; apply hDeclKind; dsimp only [vals, Arg.val]
                refine v2_ctor_objTag_spec hLh0 hcDecl (by decide) _ _ ?_
                sym => fsteps_nogrp; ftactic => rfl)
        | mutualDefnDecl vs =>
          rcases hDecl0 with ⟨_, hcDecl, _⟩
          rw [hcDecl.2.1, ite_eq_right Bool.false_ne_true]
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (ts := []) (fun () mx => mx = m0)
              (fun _J2 () mx hmx => by subst hmx; exact hEarly13 _ (Or.inr rfl))
              (fun J2 hJ2 => by
                apply wp_call_of_spec; apply hDeclKind; dsimp only [vals, Arg.val]
                refine v2_ctor_objTag_spec hLh0 hcDecl (by decide) _ _ ?_
                sym => fsteps_nogrp; ftactic => rfl)
        | inductDecl lps np tys iu =>
          rcases hDecl0 with ⟨lp, npp, tp, hcD, hLps0, _hNp0, hTys0⟩
          have ⟨eLp, _, hLpGetSpec, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 0) (by simp) (by
            simp)
          have ⟨_, _, hNpGetSpec, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 1) (by simp) (by
            simp)
          have ⟨eTp, _, hTpGetSpec, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 2) (by simp) (by
            simp)
          have hLpsR0 : HeapReach H0 (rcSupp R0) lp := TwoZoneReach.step hDeclR0 eLp
          have hTpR0 : HeapReach H0 (rcSupp R0) tp := TwoZoneReach.step hDeclR0 eTp
          rw [hcD.2.1, ite_eq_right Bool.false_ne_true]
          sym => fsteps_nogrp; ftactic =>
            -- Guard 2: `lk_decl_kind(decl) != 6 || lk_decl_is_unsafe_induct(decl) != 0`
            refine wp_join_group (ts := []) (fun () mx => mx = m0)
              (fun _J2 () mx hmx => by subst hmx; exact hEarly13 _ (Or.inr rfl))
              (fun J2 hJ2 => by
                apply wp_call_of_spec; apply hDeclKind; dsimp only [vals, Arg.val]
                refine v2_ctor_objTag_spec hLh0 hcD (by decide) _ _ ?_
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hDeclUnsafe; dsimp only [vals, Arg.val]
                  refine v2_decl_unsafe_spec hLh0 hcD _ _ ?_
                  cases iu with
                  | true => sym => fsteps_nogrp; ftactic => rfl
                  | false =>
                    sym => fsteps_nogrp; ftactic =>
                      -- Guard 3: `np_box = lk_decl_induct_nparams(decl); if (lk_is_scalar(np_box)
                      -- == 0)`
                      apply wp_call_of_spec; apply hDeclNparams; dsimp only [vals, Arg.val]
                      refine hNpGetSpec m0 hLh0 _ _ ?_
                      rw [show ([lp, npp, tp] : List (BitVec 64))[1] = npp from rfl]
                      apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
                      by_cases hNpSc : isTaggedScalar npp = true
                      · rw [ite_eq_left hNpSc]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hDeclTypes; dsimp only [vals, Arg.val]
                          refine hTpGetSpec m0 hLh0 _ _ ?_
                          rw [show ([lp, npp, tp] : List (BitVec 64))[2] = tp from rfl]
                          -- Guard 4: `nparams > 16 || lk_is_scalar(types) != 0 ||
                          -- lk_is_scalar(types.tail) == 0`
                          refine wp_join_group (ts := []) (fun () mx => mx = m0)
                            (fun _J4 () mx hmx => by subst hmx; exact hEarly13 _ (Or.inr rfl))
                            (fun J4 hJ4 => by
                              by_cases hNpGt : (16#64 : BitVec 64) < (npp >>> 1#64)
                              · sym => fsteps_nogrp; ftactic => rfl
                              · have hnpLe : (npp >>> 1#64).toNat ≤ 16 :=
                                  Nat.le_of_not_lt (by simpa [BitVec.lt_def] using hNpGt)
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val,
                                    lkIsScalarSpec]
                                  cases tys with
                                  | nil =>
                                    subst hTys0
                                    have h1sc : isTaggedScalar 1#64 = true := by decide
                                    rw [ite_eq_left h1sc]
                                    sym => fsteps_nogrp; ftactic => rfl
                                  | cons indT restTys =>
                                    rcases hTys0 with ⟨indType, tpTail, hcTp, hIndT0, hRestTys⟩
                                    have ⟨eIt, _, _, hTpGet0⟩ := v2_ctor_obj_cell64 (rt :=
                                      rt) hcTp (k := 0) (by simp) (by simp)
                                    have ⟨_, _, _, hTpGet1⟩ := v2_ctor_obj_cell64 (rt :=
                                      rt) hcTp (k := 1) (by simp) (by simp)
                                    have hIndTR0 : HeapReach H0 (rcSupp R0) indType :=
                                      TwoZoneReach.step hTpR0 eIt
                                    rw [hcTp.2.1, ite_eq_right Bool.false_ne_true]
                                    sym => fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hCtorGet; dsimp only [vals,
                                        Arg.val]
                                      refine hTpGet1 (by decide) m0 hLh0 _ _ ?_
                                      rw [show ([indType, tpTail] : List (BitVec 64))[1] =
                                        tpTail from rfl]
                                      apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val,
                                        lkIsScalarSpec]
                                      cases restTys with
                                      | cons _ _ =>
                                        rcases hRestTys with ⟨_, _, hcT2, _, _⟩
                                        rw [hcT2.2.1, ite_eq_right Bool.false_ne_true]
                                        sym => fsteps_nogrp; ftactic => rfl
                                      | nil =>
                                        subst hRestTys
                                        have h1sc : isTaggedScalar 1#64 = true := by decide
                                        rw [ite_eq_left h1sc]
                                        sym => fsteps_nogrp; ftactic =>
                                          -- Guard 5: `lparams = lk_decl_induct_lparams(decl); drc =
                                          -- check_dup_lparams`
                                          apply wp_call_of_spec; apply hDeclLparams;
                                            dsimp only [vals, Arg.val]
                                          refine hLpGetSpec m0 hLh0 _ _ ?_
                                          rw [show ([lp, npp, tp] : List (BitVec 64))[0] =
                                            lp from rfl]
                                          apply wp_call_of_spec; apply hDupLps; dsimp only [vals,
                                            Arg.val]
                                          let Rtot := bagAdd td0.bag (bagAdd ed0.bag R0)
                                          let H0_sub := UnivMpzBoundLeBase.lkHeapReachPart H0
                                            (rcSupp Rtot)
                                          have hSub := v2HeapInv_strictSub hInv0
                                          have hLePart : LkHeapLeOn (HeapReach H0 (rcSupp Rtot)) H0
                                            H0_sub := fun p o hp hH =>
                                            ⟨o, (by
                                              unfold H0_sub UnivMpzBoundLeBase.lkHeapReachPart
                                              rw [ite_eq_left hp]; exact hH),
                                             rfl, rfl, rfl, rfl⟩
                                          have hLpRtot : HeapReach H0 (rcSupp Rtot) lp :=
                                            heapReach_mono_roots
                                              (fun q hq => by
                                                simp only [rcSupp, Rtot,
                                                  bagAdd] at hq ⊢; omega) hLpsR0
                                          refine ⟨H0_sub, rt, lps,
                                            UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hLh0 hSub.1,
                                            UnivMpzBoundLeBase.lkNatPairCompat_of_liveHeapInv_sub
                                              hLh0 hSub.1 hSub.2.1,
                                            liveLpsIn_mono_on hLePart v2Step hLpRtot hLps0, ?_⟩
                                          by_cases hNodup : lps.Nodup
                                          · rw [ite_eq_left hNodup]
                                            sym => fsteps_nogrp; ftactic =>
                                              -- Guard 6: `ind_type`, `ctors`, `nctors =
                                              -- lk_list_len(ctors)`
                                              apply wp_call_of_spec; apply hCtorGet;
                                                dsimp only [vals, Arg.val]
                                              refine hTpGet0 (by decide) m0 hLh0 _ _ ?_
                                              rw [show ([indType,
                                                1#64] : List (BitVec 64))[0] = indType from rfl]
                                              rcases indT with ⟨indNm, origTyE, ctorList, impB, ikB,
                                                hpB, heB, hleB⟩
                                              rcases hIndT0 with ⟨indName, origTy, ctors, hcInd,
                                                hIndNm0, hOrig0, hCtors0⟩
                                              have ⟨_, _, hCtGetSpec, _⟩ :=
                                                v2_ctor_obj_cell64 (rt := rt) hcInd (k := 2) (by
                                                  simp) (by simp)
                                              apply wp_call_of_spec; apply hIndCtors;
                                                dsimp only [vals, Arg.val]
                                              refine hCtGetSpec m0 hLh0 _ _ ?_
                                              rw [show ([indName, origTy,
                                                ctors] : List (BitVec 64))[2] = ctors from rfl]
                                              apply wp_call_of_spec; apply hListLen;
                                                dsimp only [vals, Arg.val, lkListLenSpec]
                                              have hCtLt : ctorList.length < 2 ^ 64 :=
                                                v2_listRealizes_len_lt hCtors0
                                              refine ⟨LkConstructor, fun _ _ => True, ctorList,
                                                hCtLt,
                                                v2_listRealizes_to_memAt hLh0 hCtors0, ?_⟩
                                              by_cases hNcGt : (64#64 : BitVec 64) <
                                                BitVec.ofNat 64 ctorList.length
                                              · sym => fsteps_nogrp; ftactic =>
                                                  exact hEarly13 _ (Or.inr rfl)
                                              · have hncLe : ctorList.length ≤ 64 := by
                                                  simp [BitVec.lt_def,
                                                    Nat.mod_eq_of_lt hCtLt] at hNcGt; omega
                                                have hncEq : (BitVec.ofNat 64 ctorList.length).toNat
                                                  = ctorList.length := by
                                                  simp [Nat.mod_eq_of_lt hCtLt]
                                                sym => fsteps_nogrp; ftactic =>
                                                  -- Guard 7: `parent->st == 0` (statically false)
                                                  have hmParLd : (cell64 tcCtx stRaw ⋆
                                                      (cell64 (tcCtx + 8#64) hooks ⋆
                                                        cell64 (tcCtx + 16#64) mrdP ⋆
                                                       cell64 (tcCtx + 24#64) fuelP ⋆
                                                       cell (t := i32) (tcCtx + 32#64) errP ⋆
                                                       cell (t := i32) (tcCtx + 36#64) padP ⋆
                                                       (if outErr = 0#64 then emp else cell (t :=
                                                         i32) outErr oe0) ⋆ F ⋆
                                                       LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0
                                                         ⋆
                                                       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
                                                       ed0.mem (H0, ext0) envRaw)) m0 := by
                                                    unfold sfCtxMem at hm0; fperm hm0
                                                  rw [wp_load];
                                                    refine load_cell64_step _ hmParLd rfl ?_
                                                  sym => fsteps_nogrp; ftactic =>
                                                    -- `st_raw = c0_mheap_malloc(&rt->mh, 4952)`
                                                    apply wp_call_of_spec; apply hMalloc;
                                                      dsimp only [vals, Arg.val]
                                                    refine lkTwoZoneExt_malloc_buf (by
                                                      fperm hm0') fun st m1 hres => ?_
                                                    rcases hres with ⟨rfl, hm1⟩ |
                                                      ⟨stCap, hstNe, _, hcap4952, _, _, _, hstFit,
                                                        hstNone, _, hm1⟩
                                                    · sym => fsteps_nogrp; ftactic =>
                                                        exact v2_ai_early_ret_wp (rc := 15#32)
                                                          (rcArg := Arg.imm 15) (by decide)
                                                          (LkHeapLeOn.refl _ H0) hEnv0 hTc0 hAr0
                                                            hNg0 hInv0
                                                          hmFCall hSp0 (by
                                                            fperm hm1) hQ _ (Or.inr rfl)
                                                    · rw [wp_let]
                                                      refine ⟨fun h => by
                                                        simp [Arg.val, liftCmp, CmpOp.evalBits,
                                                        hstNe] at h,
                                                        fun _ => ?_⟩
                                                      have hInit := v2_ai_init_st_wp
                                                        (decl := decl)
                                                        (indT := ⟨indNm, origTyE, ctorList, impB,
                                                          ikB, hpB, heB, hleB⟩)
                                                        hIndNmGet hIndTyGet hLctxInit hLctxDest
                                                          hNgenInit hFree
                                                        hCheckType hCheckFlags hCheckCtors hDeclInd
                                                          hDeclRec hCheckRec
                                                        hClean hDestroy hrtNe hstNe (by
                                                          simpa using hcap4952) hstFit
                                                        hstNone hnpLe hNodup hncEq hncLe hEnv0 hTc0
                                                          hAr0 hNg0 hInv0
                                                        hLps0 hLpsR0 ⟨indName, origTy, ctors, hcInd,
                                                          hIndNm0, hOrig0, hCtors0⟩
                                                        hIndTR0 ⟨ctors, hcInd, hIndNm0, hOrig0,
                                                          hCtors0, rfl⟩
                                                        hmFCall hSp0 (by fperm hm1) hQ
                                                      dsimp only [v2AiAfterMallocExpr] at hInit
                                                      exact hInit
                                          · rw [ite_eq_right hNodup]
                                            sym => fsteps_nogrp; ftactic =>
                                              exact v2_ai_early_ret_wp (rc := 4#32)
                                                (rcArg := Arg.var 4#32) rfl
                                                (LkHeapLeOn.refl _ H0) hEnv0 hTc0 hAr0 hNg0 hInv0
                                                hmFCall hSp0 hm0' hQ _ (Or.inr rfl))
                      · rw [ite_eq_right hNpSc]
                        sym => fsteps_nogrp; ftactic => exact hEarly13 _ (Or.inr rfl)))

#assert_std3 v2AiAfterMallocExpr
#assert_std3 v2_ai_init_st_wp
#assert_std3 lk_sf_v2_ad_add_inductive_wp

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddInd
