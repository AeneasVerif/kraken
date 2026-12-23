/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — Inductive-Block Clean-Cache Helpers
(`SingleFile/UnivV2CapstoneWireInd2EnvCleanBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Generalizes `UnivArenaSnapWpCleanAx`/`UnivArenaSnapWpClean` from single non-inductive declarations
(`blk = 0`) to arbitrary mutual/nested inductive blocks (`blk ≠ 0`, `inductInfo | ctorInfo |
recInfo`) directly in `sfCanonΓL1 lkSfRtLiveMod ro`:
1. `SfCleanBlkInFrame` / `SfCleanBlkAt`: read-only `LkCleanBlock` frame predicate.
2. `sfCanonΓL1_has_sc_cinfo_is_safe_decl_ind`: `lk_sc_cinfo_is_safe_decl` for
   `inductInfo | ctorInfo | recInfo`.
3. `sfCanonΓL1_has_sc_name_ok_blk`: `lk_sc_name_ok` for `blk ≠ 0`.
4. `sfCanonΓL1_has_sc_name_list_ok_blk`: `lk_sc_name_list_ok` for `blk ≠ 0`.
5. `sfCanonΓL1_has_sc_cinfo_names_ok_blk`: `lk_sc_cinfo_names_ok` for `blk ≠ 0` and
   `inductInfo | ctorInfo | recInfo`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvCleanBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Name Core.Abstract Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.Std3CleanCacheC0
open Kernel FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Clean
open UnivHeapDen hiding LkHeapDen
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivArenaDriverWpBase
open UnivArenaSnapWpStruct
open UnivArenaSnapWpExprBase
open UnivArenaSnapWpCleanAx
open UnivArenaSnapWpClean
open UnivV2SimpleIndSafeSpecs
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireInd2EnvCleanBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Sublist & Layout Helpers -/

private theorem ec_sub_filt {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs = ys.filter p) : List.Sublist xs ys := by
  rw [h]; exact List.filter_sublist

private theorem ec_scCache_sub_rtCoreEnv {core fl ax ck : List Fn}
    (hCore : List.Sublist core lkCoreFullMod.fns)
    (hFl : List.Sublist fl lkStd3CleanFlags_fns)
    (hAx : List.Sublist ax lkStd3CleanAxiom_fns)
    (hCk : List.Sublist ck lkStd3CleanCheck_fns) :
    List.Sublist (core ++ ((fl ++ ax) ++ ck)) lkSfRtCoreEnv_fns := by
  have hSc : List.Sublist ((fl ++ ax) ++ ck) lkStd3CleanCache_fns := by
    dsimp only [lkStd3CleanCache_fns]; exact (hFl.append hAx).append hCk
  have hPre : List.Sublist core
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns) :=
    ((hCore.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_left _ _)
  dsimp only [lkSfRtCoreEnv_fns]
  exact (hPre.append hSc).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))))

private theorem ec_liveName_ne0 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem ec_array64_cell_at {base : BitVec 64} :
    ∀ {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) {F : Mem 64 → Prop} {m : Mem 64},
      (array64 base xs ⋆ F) m →
      ∃ Rf : Mem 64 → Prop, (cell64 (base + BitVec.ofNat 64 i * 8#64) (xs[i]'hi) ⋆ Rf) m
  | [], _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _, F, m, hm => by
    rw [array64_cons] at hm
    exact ⟨array64 (base + 8#64) xs ⋆ F, by
      simp only [show (BitVec.ofNat 64 0) * 8#64 = 0#64 by decide, BitVec.add_zero]; fperm hm⟩
  | x :: xs, k + 1, hi, F, m, hm => by
    rw [array64_cons] at hm
    obtain ⟨Rf, hRf⟩ := ec_array64_cell_at (Nat.lt_of_succ_lt_succ hi)
      (by fperm hm : (array64 (base + 8#64) xs ⋆ (cell64 base x ⋆ F)) m)
    have hadd : base + 8#64 + BitVec.ofNat 64 k * 8#64 = base + BitVec.ofNat 64 (k + 1) * 8#64 := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, show (8 % 2 ^ 64) = 8 from rfl, Nat.add_mod_mod,
        show 8 + k * 8 = (k + 1) * 8 by omega, Nat.mod_mul_mod]
    rw [hadd] at hRf; exact ⟨Rf, hRf⟩

private theorem ec_liveCtor_field64 {rt p : BitVec 64} {H : LkHeapMap} {t : Nat}
    {os : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p t os sc)
    (i : Nat) (hi : i < os.length) :
    ∃ R : Mem 64 → Prop,
      (cell64 (p + 8#64 + BitVec.ofNat 64 i * 8#64) (os[i]'hi) ⋆ R) m := by
  obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
  exact ec_array64_cell_at hi (by fperm hmC)

private theorem ec_liveCtor_tag {rt p : BitVec 64} {H : LkHeapMap} {t : Nat}
    {os : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p t os sc)
    (htLt : t < 256) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag = BitVec.ofNat 8 t ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m := by
  obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinv hc
  exact ⟨hc.1, hc.2.1, (isTaggedScalar_false_iff_and1_eq p).mp hc.2.1, hdr, _,
    BitVec.eq_of_toNat_eq (by rw [ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htLt]), by fperm hmC⟩

private theorem ec_bytes_append (a : BitVec 64) (xs ys : List UInt8)
    (h : xs.length + ys.length ≤ 2 ^ 64) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) := by
  unfold bytes; exact Mem.At_append_sep xs ys a h

private theorem ec_liveCtor_u8_at {rt p : BitVec 64} {H : LkHeapMap} {t : Nat}
    {os : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p t os sc)
    (i : Nat) (hi : i < sc.length) :
    ∃ R : Mem 64 → Prop,
      (cell (t := i8) (p + 8#64 + BitVec.ofNat 64 (os.length * 8 + i))
        (sc[i]'hi).toBitVec ⋆ R) m := by
  obtain ⟨_, _, _, _, hlen, hmC⟩ := liveCtor_sep hinv hc
  have hsplit : sc = sc.take i ++ [sc[i]'hi] ++ sc.drop (i + 1) := by
    have h1 := (List.take_append_drop i sc).symm
    have h2 : sc.drop i = (sc[i]'hi) :: sc.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1; simp only [List.append_assoc, List.singleton_append]; exact h1
  have htkLen : (sc.take i).length = i := by rw [List.length_take]; omega
  rw [hsplit, ec_bytes_append _ _ _ (by simp [List.length_drop]; omega),
    ec_bytes_append _ _ _ (by simp [htkLen]; omega), htkLen] at hmC
  have hcell : bytes (p + BitVec.ofNat 64 (8 + os.length * 8) + BitVec.ofNat 64 i) [sc[i]'hi] =
      cell (t := i8) (p + 8#64 + BitVec.ofNat 64 (os.length * 8 + i)) (sc[i]'hi).toBitVec := by
    have haddr : p + BitVec.ofNat 64 (8 + os.length * 8) + BitVec.ofNat 64 i =
        p + 8#64 + BitVec.ofNat 64 (os.length * 8 + i) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show (8 : Nat) % 2 ^ 64 = 8 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [haddr]; unfold bytes cell; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
    congr 1; congr 1; cases sc[i]'hi with | ofBitVec bv => revert bv; decide
  rw [hcell] at hmC; exact ⟨_, by fperm hmC⟩

private theorem ec_liveList_step {rt p : BitVec 64} {H : LkHeapMap} {α : Type}
    {Elem : α → BitVec 64 → Prop} {xs : List α} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hl : LkListRealizes H LkPersistMap.empty Elem xs p) :
    (p = 1#64 ∧ xs = []) ∨
    ∃ (a : α) (tl : List α) (hp tp : BitVec 64) (hdr : LeanObjHdr) (Rh R0 R1 : Mem 64 → Prop),
      xs = a :: tl ∧ p ≠ 0#64 ∧ isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
      hdr.tag = 1#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
      (cell64 (p + 8#64) hp ⋆ R0) m ∧ (cell64 (p + 16#64) tp ⋆ R1) m ∧
      Elem a hp ∧ LkListRealizes H LkPersistMap.empty Elem tl tp := by
  cases xs with
  | nil => rw [LkListRealizes] at hl; exact Or.inl ⟨hl, rfl⟩
  | cons a tl =>
    rcases hl with ⟨hp, tp, hc, ha, htl⟩
    obtain ⟨hp0, hns, hand, hdr, Rh, ht, hmH⟩ := ec_liveCtor_tag hinv hc (by decide)
    obtain ⟨R0, hR0⟩ := ec_liveCtor_field64 hinv hc 0 (by simp)
    obtain ⟨R1, hR1⟩ := ec_liveCtor_field64 hinv hc 1 (by simp)
    rw [show p + 8#64 + BitVec.ofNat 64 1 * 8#64 = p + 16#64 by bv_omega] at hR1
    exact Or.inr ⟨a, tl, hp, tp, hdr, Rh, R0, R1, rfl, hp0, hns, hand, ht, hmH,
      by simpa using hR0, hR1, ha, htl⟩

private theorem ec_wp_get {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p v : BitVec 64} {i : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hm : (cell64 (p + 8#64 + (i.setWidth 64 <<< 3)) v ⋆ R) m)
    (hk : wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
      (.var p, .imm i.toInt, ()) k) m := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  have hi : (Int.cast i.toInt : BitVec 32) = i := BitVec.ofInt_toInt
  exact ⟨v, R, by rwa [hi], hk⟩

public section

/-! ## 1. Read-Only `LkCleanBlock` Frame Predicate -/

/-- Read-only `LkCleanBlock` (`{ names : u64*, len : u64 }`) living in a frame `mR` alongside
`array64 namesPtr nms` whose first `numNames` entries are `LiveNameIn H`. -/
@[expose] def SfCleanBlkAt (H : LkHeapMap) (blk namesPtr numNames : BitVec 64)
    (nms : List (BitVec 64)) (m : Mem 64) : Prop :=
  blk ≠ 0#64 ∧ numNames.toNat ≤ nms.length ∧ nms.length * 8 < 2 ^ 64 ∧
  (∀ k (_hk : k < numNames.toNat) (hkl : k < nms.length), ∃ nmV, LiveNameIn H (nms[k]'hkl) nmV) ∧
  ∃ Rb : Mem 64 → Prop,
    (cell64 blk namesPtr ⋆ cell64 (blk + 8#64) numNames ⋆ array64 namesPtr nms ⋆ Rb) m

/-- Lift `SfCleanBlkAt` from a sub-frame `mR` to any larger memory `(G ⋆ Eq mR) m`. -/
theorem sfCleanBlkAt_of_frame {H : LkHeapMap} {blk namesPtr numNames : BitVec 64}
    {nms : List (BitVec 64)} {G : Mem 64 → Prop} {mR m : Mem 64}
    (hBlk : SfCleanBlkAt H blk namesPtr numNames nms mR) (hm : (G ⋆ Eq mR) m) :
    SfCleanBlkAt H blk namesPtr numNames nms m := by
  rcases hBlk with ⟨h1, h2, h3, h4, Rb, hRb⟩
  refine ⟨h1, h2, h3, h4, Rb ⋆ G, ?_⟩
  have h0 := sep_mono_r (Q' := cell64 blk namesPtr ⋆ cell64 (blk + 8#64) numNames ⋆
    array64 namesPtr nms ⋆ Rb) (fun _ hx => by rw [← hx]; exact hRb) hm
  fperm h0

/-! ## 2. `lk_sc_cinfo_is_safe_decl` for `inductInfo | ctorInfo | recInfo` -/

/-- Read-only `lk_sc_cinfo_is_safe_decl` spec covering `inductInfo | ctorInfo | recInfo`. -/
@[expose] def sfScCinfoIsSafeDeclIndRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, nm, ci, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (n : LkName) (ciVal : LkConstInfo),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm n ∧ LiveCInfoIn H ci ciVal ∧
      ((∃ iv, ciVal = .inductInfo iv) ∨ (∃ cv, ciVal = .ctorInfo cv) ∨
        (∃ rv, ciVal = .recInfo rv)) ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

private theorem ec_is_safe_decl_case5 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {pool nm ci rt vp cvp cnm : BitVec 64} {H : LkHeapMap} {n cnmV : LkName}
    {u8Val : BitVec 8} {hdrCi : LeanObjHdr}
    {RhCi R0Ci R0V R0Cv Ru8 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H nm n)
    (hci0 : ci ≠ 0#64) (hcins : isTaggedScalar ci = false) (hciand : (ci &&& 1#64) = 0#64)
    (hv0 : vp ≠ 0#64) (hvand : (vp &&& 1#64) = 0#64)
    (hcv0 : cvp ≠ 0#64) (hcvand : (cvp &&& 1#64) = 0#64)
    (htCi : hdrCi.tag = BitVec.ofNat 8 5)
    (hmHCi : (LeanObjHdr.bytesRep.atPtr ci hdrCi ⋆ RhCi) m)
    (hR0Ci : (cell64 (ci + 8#64) vp ⋆ R0Ci) m) (hR0V : (cell64 (vp + 8#64) cvp ⋆ R0V) m)
    (hR0Cv : (cell64 (cvp + 8#64) cnm ⋆ R0Cv) m) (hcnm : LiveNameIn H cnm cnmV)
    (hRu8 : (cell (t := i8) (vp + 8#64 + (49#32 : BitVec 32).setWidth 64) u8Val ⋆ Ru8) m)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
      (lk_sc_cinfo_is_safe_decl_body Val Cont (pool, nm, ci, ())) m := by
  have hnm0 := ec_liveName_ne0 hnm
  unfold lk_sc_cinfo_is_safe_decl_body; c0_hsteps
  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hcins])]; refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htCi]; c0_hsteps
  refine ec_wp_get (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (i := 0#32)
    (by simpa using hR0Ci) ?_; c0_hsteps
  refine ec_wp_get (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (i := 0#32)
    (by simpa using hR0V) ?_; c0_hsteps
  refine ec_wp_get (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (i := 0#32)
    (by simpa using hR0Cv) ?_
  by_cases heq : cnm = nm
  · subst heq; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_std_quot_tag_ro ro hnd
    dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
    refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
    by_cases hqt : qt ≠ 0#32; · c0_hsteps; exact hQ 0#32
    have hqt0 : qt = 0#32 := Decidable.of_not_not hqt; subst hqt0; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd
    dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    refine ⟨u8Val, Ru8, hRu8, ?_⟩
    by_cases hu : u8Val.setWidth 32 = 0#32 <;> (try rw [hu]) <;> c0_hsteps <;> exact hQ _
  · c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
    dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
    refine ⟨rt, H, cnmV, n, hinv, hcnm, hnm, fun rc => ?_⟩
    by_cases hrc : rc = 0#32; · subst hrc; c0_hsteps; exact hQ 0#32
    c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_std_quot_tag_ro ro hnd
    dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
    refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
    by_cases hqt : qt ≠ 0#32; · c0_hsteps; exact hQ 0#32
    have hqt0 : qt = 0#32 := Decidable.of_not_not hqt; subst hqt0; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd
    dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    refine ⟨u8Val, Ru8, hRu8, ?_⟩
    by_cases hu : u8Val.setWidth 32 = 0#32 <;> (try rw [hu]) <;> c0_hsteps <;> exact hQ _

private theorem ec_is_safe_decl_case6 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {pool nm ci rt vp cvp cnm : BitVec 64} {H : LkHeapMap} {n cnmV : LkName}
    {u8Val : BitVec 8} {hdrCi : LeanObjHdr}
    {RhCi R0Ci R0V R0Cv Ru8 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H nm n)
    (hci0 : ci ≠ 0#64) (hcins : isTaggedScalar ci = false) (hciand : (ci &&& 1#64) = 0#64)
    (hv0 : vp ≠ 0#64) (hvand : (vp &&& 1#64) = 0#64)
    (hcv0 : cvp ≠ 0#64) (hcvand : (cvp &&& 1#64) = 0#64)
    (htCi : hdrCi.tag = BitVec.ofNat 8 6)
    (hmHCi : (LeanObjHdr.bytesRep.atPtr ci hdrCi ⋆ RhCi) m)
    (hR0Ci : (cell64 (ci + 8#64) vp ⋆ R0Ci) m) (hR0V : (cell64 (vp + 8#64) cvp ⋆ R0V) m)
    (hR0Cv : (cell64 (cvp + 8#64) cnm ⋆ R0Cv) m) (hcnm : LiveNameIn H cnm cnmV)
    (hRu8 : (cell (t := i8) (vp + 8#64 + (40#32 : BitVec 32).setWidth 64) u8Val ⋆ Ru8) m)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
      (lk_sc_cinfo_is_safe_decl_body Val Cont (pool, nm, ci, ())) m := by
  have hnm0 := ec_liveName_ne0 hnm
  unfold lk_sc_cinfo_is_safe_decl_body; c0_hsteps
  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hcins])]; refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htCi]; c0_hsteps
  refine ec_wp_get (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (i := 0#32)
    (by simpa using hR0Ci) ?_; c0_hsteps
  refine ec_wp_get (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (i := 0#32)
    (by simpa using hR0V) ?_; c0_hsteps
  refine ec_wp_get (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (i := 0#32)
    (by simpa using hR0Cv) ?_
  by_cases heq : cnm = nm
  · subst heq; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_std_quot_tag_ro ro hnd
    dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
    refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
    by_cases hqt : qt ≠ 0#32; · c0_hsteps; exact hQ 0#32
    have hqt0 : qt = 0#32 := Decidable.of_not_not hqt; subst hqt0; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd
    dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    refine ⟨u8Val, Ru8, hRu8, ?_⟩
    by_cases hu : u8Val.setWidth 32 = 0#32 <;> (try rw [hu]) <;> c0_hsteps <;> exact hQ _
  · c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
    dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
    refine ⟨rt, H, cnmV, n, hinv, hcnm, hnm, fun rc => ?_⟩
    by_cases hrc : rc = 0#32; · subst hrc; c0_hsteps; exact hQ 0#32
    c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_std_quot_tag_ro ro hnd
    dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
    refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
    by_cases hqt : qt ≠ 0#32; · c0_hsteps; exact hQ 0#32
    have hqt0 : qt = 0#32 := Decidable.of_not_not hqt; subst hqt0; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd
    dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    refine ⟨u8Val, Ru8, hRu8, ?_⟩
    by_cases hu : u8Val.setWidth 32 = 0#32 <;> (try rw [hu]) <;> c0_hsteps <;> exact hQ _

private theorem ec_is_safe_decl_case7 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {pool nm ci rt vp cvp cnm : BitVec 64} {H : LkHeapMap} {n cnmV : LkName}
    {u8Val : BitVec 8} {hdrCi : LeanObjHdr}
    {RhCi R0Ci R0V R0Cv Ru8 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H nm n)
    (hci0 : ci ≠ 0#64) (hcins : isTaggedScalar ci = false) (hciand : (ci &&& 1#64) = 0#64)
    (hv0 : vp ≠ 0#64) (hvand : (vp &&& 1#64) = 0#64)
    (hcv0 : cvp ≠ 0#64) (hcvand : (cvp &&& 1#64) = 0#64)
    (htCi : hdrCi.tag = BitVec.ofNat 8 7)
    (hmHCi : (LeanObjHdr.bytesRep.atPtr ci hdrCi ⋆ RhCi) m)
    (hR0Ci : (cell64 (ci + 8#64) vp ⋆ R0Ci) m) (hR0V : (cell64 (vp + 8#64) cvp ⋆ R0V) m)
    (hR0Cv : (cell64 (cvp + 8#64) cnm ⋆ R0Cv) m) (hcnm : LiveNameIn H cnm cnmV)
    (hRu8 : (cell (t := i8) (vp + 8#64 + (57#32 : BitVec 32).setWidth 64) u8Val ⋆ Ru8) m)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
      (lk_sc_cinfo_is_safe_decl_body Val Cont (pool, nm, ci, ())) m := by
  have hnm0 := ec_liveName_ne0 hnm
  unfold lk_sc_cinfo_is_safe_decl_body; c0_hsteps
  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hcins])]; refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htCi]; c0_hsteps
  refine ec_wp_get (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (i := 0#32)
    (by simpa using hR0Ci) ?_; c0_hsteps
  refine ec_wp_get (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (i := 0#32)
    (by simpa using hR0V) ?_; c0_hsteps
  refine ec_wp_get (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (i := 0#32)
    (by simpa using hR0Cv) ?_
  by_cases heq : cnm = nm
  · subst heq; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_std_quot_tag_ro ro hnd
    dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
    refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
    by_cases hqt : qt ≠ 0#32; · c0_hsteps; exact hQ 0#32
    have hqt0 : qt = 0#32 := Decidable.of_not_not hqt; subst hqt0; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd
    dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    refine ⟨u8Val, Ru8, hRu8, ?_⟩
    by_cases hu : u8Val.setWidth 32 = 0#32 <;> (try rw [hu]) <;> c0_hsteps <;> exact hQ _
  · c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
    dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
    refine ⟨rt, H, cnmV, n, hinv, hcnm, hnm, fun rc => ?_⟩
    by_cases hrc : rc = 0#32; · subst hrc; c0_hsteps; exact hQ 0#32
    c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_std_quot_tag_ro ro hnd
    dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
    refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
    by_cases hqt : qt ≠ 0#32; · c0_hsteps; exact hQ 0#32
    have hqt0 : qt = 0#32 := Decidable.of_not_not hqt; subst hqt0; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd
    dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    refine ⟨u8Val, Ru8, hRu8, ?_⟩
    by_cases hu : u8Val.setWidth 32 = 0#32 <;> (try rw [hu]) <;> c0_hsteps <;> exact hQ _

/-- Direct `sfCanonΓL1` lift of `lk_sc_cinfo_is_safe_decl` for `inductInfo | ctorInfo | recInfo`.
-/
theorem sfCanonΓL1_has_sc_cinfo_is_safe_decl_ind (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_cinfo_is_safe_decl"
      sfScCinfoIsSafeDeclIndRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8] lkObj_fns :=
    ec_sub_filt (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get" ||
      f.name == "lk_ctor_get_uint8") (by t_kernel_rfl)
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    ec_sub_filt (fun (f : Fn) => f.name == "lk_name_eq") (by t_kernel_rfl)
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_name_eq]
      lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hObj hNm
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hAx : List.Sublist [lk_sc_std_quot_tag, lk_sc_check_canon_std3_axiom,
      lk_sc_cinfo_is_safe_decl] lkStd3CleanAxiom_fns :=
    ec_sub_filt (fun (f : Fn) => f.name == "lk_sc_std_quot_tag" ||
      f.name == "lk_sc_check_canon_std3_axiom" || f.name == "lk_sc_cinfo_is_safe_decl")
      (by t_kernel_rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_name_eq, lk_sc_std_quot_tag,
      lk_sc_check_canon_std3_axiom]) (f := lk_sc_cinfo_is_safe_decl)
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using
      ec_scCache_sub_rtCoreEnv hCore (List.nil_sublist _) hAx (List.nil_sublist _))
    (by t_kernel_rfl) lk_sc_cinfo_is_safe_decl_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, nm, ci, ⟨⟩⟩ m Q ⟨rt, H, n, ciVal, hinv, hnm, hci, hKind, hQ⟩
  dsimp [lk_sc_cinfo_is_safe_decl]; unfold Func.wp
  rcases hKind with ⟨iv, rfl⟩ | ⟨cv, rfl⟩ | ⟨rv, rfl⟩
  · rcases hci with ⟨vp, hcCi, _, cvp, a1, a2, a3, a4, a5, hcV, ⟨cnm, _, _, hcCv, hcnm, _, _⟩,
      _, _, _, _, _⟩
    obtain ⟨hci0, hcins, hciand, hdrCi, RhCi, htCi, hmHCi⟩ := ec_liveCtor_tag hinv hcCi (by decide)
    obtain ⟨R0Ci, hR0Ci⟩ := ec_liveCtor_field64 hinv hcCi 0 (by simp)
    obtain ⟨hv0, _, hvand, _, _, _, _⟩ := ec_liveCtor_tag hinv hcV (by decide)
    obtain ⟨R0V, hR0V⟩ := ec_liveCtor_field64 hinv hcV 0 (by simp)
    obtain ⟨Ru8, hRu8⟩ := ec_liveCtor_u8_at hinv hcV 1 (by simp)
    obtain ⟨hcv0, _, hcvand, _, _, _, _⟩ := ec_liveCtor_tag hinv hcCv (by decide)
    obtain ⟨R0Cv, hR0Cv⟩ := ec_liveCtor_field64 hinv hcCv 0 (by simp)
    rw [show [cvp, a1, a2, a3, a4, a5].length = 6 from rfl,
      show BitVec.ofNat 64 (6 * 8 + 1) = (49#32 : BitVec 32).setWidth 64 by decide] at hRu8
    exact ec_is_safe_decl_case5 ro hnd hinv hnm hci0 hcins hciand hv0 hvand hcv0 hcvand htCi hmHCi
      (by simpa using hR0Ci) (by simpa using hR0V) (by simpa using hR0Cv) hcnm hRu8 hQ
  · rcases hci with ⟨vp, hcCi, cvp, a1, a2, a3, a4, hcV, ⟨cnm, _, _, hcCv, hcnm, _, _⟩, _, _, _, _⟩
    obtain ⟨hci0, hcins, hciand, hdrCi, RhCi, htCi, hmHCi⟩ := ec_liveCtor_tag hinv hcCi (by decide)
    obtain ⟨R0Ci, hR0Ci⟩ := ec_liveCtor_field64 hinv hcCi 0 (by simp)
    obtain ⟨hv0, _, hvand, _, _, _, _⟩ := ec_liveCtor_tag hinv hcV (by decide)
    obtain ⟨R0V, hR0V⟩ := ec_liveCtor_field64 hinv hcV 0 (by simp)
    obtain ⟨Ru8, hRu8⟩ := ec_liveCtor_u8_at hinv hcV 0 (by simp)
    obtain ⟨hcv0, _, hcvand, _, _, _, _⟩ := ec_liveCtor_tag hinv hcCv (by decide)
    obtain ⟨R0Cv, hR0Cv⟩ := ec_liveCtor_field64 hinv hcCv 0 (by simp)
    rw [show [cvp, a1, a2, a3, a4].length = 5 from rfl,
      show BitVec.ofNat 64 (5 * 8 + 0) = (40#32 : BitVec 32).setWidth 64 by decide] at hRu8
    exact ec_is_safe_decl_case6 ro hnd hinv hnm hci0 hcins hciand hv0 hvand hcv0 hcvand htCi hmHCi
      (by simpa using hR0Ci) (by simpa using hR0V) (by simpa using hR0Cv) hcnm hRu8 hQ
  · rcases hci with ⟨vp, hcCi, cvp, a1, a2, a3, a4, a5, a6, hcV, ⟨cnm, _, _, hcCv, hcnm, _, _⟩,
      _, _, _, _, _, _⟩
    obtain ⟨hci0, hcins, hciand, hdrCi, RhCi, htCi, hmHCi⟩ := ec_liveCtor_tag hinv hcCi (by decide)
    obtain ⟨R0Ci, hR0Ci⟩ := ec_liveCtor_field64 hinv hcCi 0 (by simp)
    obtain ⟨hv0, _, hvand, _, _, _, _⟩ := ec_liveCtor_tag hinv hcV (by decide)
    obtain ⟨R0V, hR0V⟩ := ec_liveCtor_field64 hinv hcV 0 (by simp)
    obtain ⟨Ru8, hRu8⟩ := ec_liveCtor_u8_at hinv hcV 1 (by simp)
    obtain ⟨hcv0, _, hcvand, _, _, _, _⟩ := ec_liveCtor_tag hinv hcCv (by decide)
    obtain ⟨R0Cv, hR0Cv⟩ := ec_liveCtor_field64 hinv hcCv 0 (by simp)
    rw [show [cvp, a1, a2, a3, a4, a5, a6].length = 7 from rfl,
      show BitVec.ofNat 64 (7 * 8 + 1) = (57#32 : BitVec 32).setWidth 64 by decide] at hRu8
    exact ec_is_safe_decl_case7 ro hnd hinv hnm hci0 hcins hciand hv0 hvand hcv0 hcvand htCi hmHCi
      (by simpa using hR0Ci) (by simpa using hR0V) (by simpa using hR0Cv) hcnm hRu8 hQ

/-! ## 3. `lk_sc_name_ok`, `lk_sc_name_list_ok`, & `lk_sc_cinfo_names_ok` for `blk ≠ 0` -/

/-- Read-only `lk_sc_name_ok` spec for non-null `LkCleanBlock *blk` (`SfCleanBlkAt`). -/
@[expose] def sfScNameOkBlkRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, env, blk, nm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (qnm : LkName)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot)
      (namesPtr numNames : BitVec 64) (nms : List (BitVec 64)),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm qnm ∧
      SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m ∧
      SfCleanBlkAt H blk namesPtr numNames nms m ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

/-- Direct `sfCanonΓL1` lift of `lk_sc_name_ok` for `blk ≠ 0`. -/
theorem sfCanonΓL1_has_sc_name_ok_blk (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_ok" sfScNameOkBlkRoSpec := by
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    ec_sub_filt (fun (f : Fn) => f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_eq] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil] using
      FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hNm
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hFl : List.Sublist [lk_env_is_entry_clean] lkStd3CleanFlags_fns :=
    ec_sub_filt (fun (f : Fn) => f.name == "lk_env_is_entry_clean") rfl
  have hCk : List.Sublist [lk_sc_name_ok] lkStd3CleanCheck_fns :=
    ec_sub_filt (fun (f : Fn) => f.name == "lk_sc_name_ok") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_eq, lk_env_is_entry_clean])
    (f := lk_sc_name_ok)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      ec_scCache_sub_rtCoreEnv hCore hFl (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_name_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, blk, nm, ⟨⟩⟩ m Q ⟨rt, H, qnm, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, namesPtr, numNames, nms, hinv, hqnm, hTab, ⟨hblk0, hnumLe, hfit, hNmsOk, Rb, hmBlk⟩, hQ⟩
  dsimp [lk_sc_name_ok]; unfold Func.wp lk_sc_name_ok_body
  have hnm0 := ec_liveName_ne0 hqnm
  c0_hsteps_nogrp
  rintro ⟨_Jaft, ⟨⟩⟩ ⟨hJaft, _⟩; dsimp only [Blocks.get] at hJaft
  have hAfter : _Jaft () m := hJaft () m (by
    apply wp_call_of_spec; apply sfCanonΓL1_has_env_is_entry_clean_liveRo ro hnd
    dsimp only [vals, Arg.val, sfEnvIsEntryCleanLiveRoSpec]
    exact ⟨rt, H, qnm, es, cap, len, tomb, ver, upGen, qi, tl, slots, hinv, hqnm, hTab,
      fun rc => by c0_hsteps; exact hQ rc⟩)
  clear hJaft
  c0_hsteps_nogrp
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => numNames.toNat - i.toNat)
    (fun i => i.toNat ≤ numNames.toNat) (fun _ => Eq m) emp
    (fun _ hL => hL 0#64 m (Nat.zero_le _) (by rw [sep_emp]))
    fun _ i m1 hle hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hle ⊢
  refine wp_load_cell64 (by fperm hmBlk : (cell64 (blk + 8#64) numNames ⋆ _) m) ?_
  by_cases hlt : i.toNat < numNames.toNat
  · have hult : i.ult numNames = true := by simp [BitVec.ult, hlt]
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hil : i.toNat < nms.length := by omega
    obtain ⟨bnV, hbnV⟩ := hNmsOk i.toNat hlt hil
    obtain ⟨Rarr, hmArr⟩ := ec_array64_cell_at hil (by fperm hmBlk : (array64 namesPtr nms ⋆ _) m)
    have hsh : namesPtr + i * 8#64 = namesPtr + BitVec.ofNat 64 i.toNat * 8#64 := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← hsh] at hmArr
    c0_hsteps_nogrp
    refine wp_load_cell64 (by fperm hmBlk : (cell64 blk namesPtr ⋆ _) m) ?_
    c0_hsteps_nogrp
    refine wp_load_cell64 hmArr ?_
    by_cases hbnEq : nms[i.toNat]'hil = nm
    · c0_hsteps; exact hQ 1#32
    · c0_hsteps_nogrp
      apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
      dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
      refine ⟨rt, H, bnV, qnm, hinv, hbnV, hqnm, fun rc => ?_⟩
      by_cases hrc : rc ≠ 0#32
      · clear ih; c0_hsteps; exact hQ 1#32
      · have hrc0 : rc = 0#32 := Decidable.of_not_not hrc; subst hrc0
        have hgo := ih (i + 1#64) m (by rw [hi1]; omega) (by rw [hi1]; omega) (by rw [sep_emp])
        clear ih; c0_hsteps; exact hgo
  · have hult : i.ult numNames = false := by unfold BitVec.ult; exact decide_eq_false hlt
    clear ih; c0_hsteps; exact hAfter

/-- Read-only `lk_sc_name_list_ok` spec for non-null `LkCleanBlock *blk`. -/
@[expose] def sfScNameListOkBlkRoSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, env, blk, selfNm, nms, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (xs : List LkName)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot)
      (namesPtr numNames : BitVec 64) (blkNms : List (BitVec 64)),
      LkLiveHeapInv rt H m ∧ LiveLpsIn H nms xs ∧
      (selfNm ≠ 0#64 → ∃ sn, LiveNameIn H selfNm sn) ∧
      SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m ∧
      SfCleanBlkAt H blk namesPtr numNames blkNms m ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

/-- Direct `sfCanonΓL1` lift of `lk_sc_name_list_ok` for `blk ≠ 0`. -/
theorem sfCanonΓL1_has_sc_name_list_ok_blk (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_list_ok" sfScNameListOkBlkRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    ec_sub_filt (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    ec_sub_filt (fun (f : Fn) => f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_name_eq] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hObj hNm
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hCk : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok] lkStd3CleanCheck_fns :=
    ec_sub_filt (fun (f : Fn) =>
      f.name == "lk_sc_name_ok" || f.name == "lk_sc_name_list_ok") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get, lk_name_eq, lk_sc_name_ok])
    (f := lk_sc_name_list_ok)
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using
      ec_scCache_sub_rtCoreEnv hCore (List.nil_sublist _) (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_name_list_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, blk, selfNm, nms, ⟨⟩⟩ m Q ⟨rt, H, xs0, es, cap, len, tomb, ver, upGen,
    qi, tl, slots, namesPtr, numNames, blkNms, hinv, hxs0, hself, hTab, hBlk, hQ⟩
  dsimp [lk_sc_name_list_ok]; unfold Func.wp lk_sc_name_list_ok_body
  c0_hsteps_nogrp
  refine wp_while_record (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List LkName)
    (fun s => (s.1, s.2.1, ())) (fun s => 256 - s.2.1.toNat)
    (fun s => s.2.1.toNat ≤ 256 ∧ LiveLpsIn H s.1 s.2.2) (fun _ => Eq m) emp
    (fun _L hL => hL (nms, 0#32, xs0) m ⟨Nat.zero_le _, hxs0⟩ (by rw [sep_emp]))
    fun _L ⟨cur, steps, xs⟩ m1 ⟨hle, hxs⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hle hxs ⊢
  by_cases hlt : steps.toNat < 256
  · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
    rcases ec_liveList_step hinv hxs with ⟨rfl, rfl⟩ |
        ⟨hd, tlL, dp, tp, hdr, Rh, R0, R1, rfl, hne, hns, hand, ht, hmH, hR0, hR1, hhd, htl⟩
    · clear ih; c0_hsteps; exact hQ 1#32
    have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hne1 : cur ≠ 1#64 := fun h => by subst h; cases hand
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨dp, R0, by simpa using hR0, ?_⟩
    c0_hsteps_nogrp
    rintro ⟨_Jjoin, ⟨⟩⟩ ⟨hJjoin, _⟩; dsimp only [Blocks.get] at hJjoin
    have mkJoin : ∀ okV : BitVec 32, _Jjoin (okV, ()) m := fun okV => hJjoin (okV, ()) m (by
      by_cases hok0 : okV = 0#32
      · subst hok0; clear ih hJjoin; c0_hsteps; exact hQ 0#32
      · c0_hsteps
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
        dsimp only [vals, Arg.val]
        refine ⟨tp, R1, (by rw [show cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
          cur + 16#64 by bv_omega]; exact hR1), ?_⟩
        have hnext := ih (tp, steps + 1#32, tlL) m (by dsimp only; rw [hs1]; omega)
          ⟨by dsimp only; rw [hs1]; omega, htl⟩ (by rw [sep_emp])
        clear ih hJjoin; c0_hsteps; exact hnext)
    clear hJjoin
    by_cases hs0 : selfNm = 0#64
    · subst hs0; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_ok_blk ro hnd
      dsimp only [vals, Arg.val, sfScNameOkBlkRoSpec]
      exact ⟨rt, H, hd, es, cap, len, tomb, ver, upGen, qi, tl, slots, namesPtr, numNames, blkNms,
        hinv, hhd, hTab, hBlk, fun okV => by c0_hsteps; exact mkJoin okV⟩
    obtain ⟨sn, hsn⟩ := hself hs0
    by_cases hdeq : dp = selfNm
    · subst hdeq; c0_hsteps; exact mkJoin 1#32
    c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
    dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
    refine ⟨rt, H, hd, sn, hinv, hhd, hsn, fun rc => ?_⟩
    by_cases hrc : rc = 0#32
    · subst hrc; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_ok_blk ro hnd
      dsimp only [vals, Arg.val, sfScNameOkBlkRoSpec]
      exact ⟨rt, H, hd, es, cap, len, tomb, ver, upGen, qi, tl, slots, namesPtr, numNames, blkNms,
        hinv, hhd, hTab, hBlk, fun okV => by c0_hsteps; exact mkJoin okV⟩
    · c0_hsteps; exact mkJoin 1#32
  · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; exact decide_eq_false hlt
    clear ih
    by_cases hcur1 : cur = 1#64 <;> (try subst hcur1) <;> c0_hsteps <;> exact hQ _

/-- Read-only `lk_sc_cinfo_names_ok` spec for `blk ≠ 0` and `inductInfo | ctorInfo | recInfo`. -/
@[expose] def sfScCinfoNamesOkBlkRoSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, env, blk, nm, ci, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (n : LkName) (ciVal : LkConstInfo)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot)
      (namesPtr numNames : BitVec 64) (blkNms : List (BitVec 64)),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm n ∧ LiveCInfoIn H ci ciVal ∧
      ((∃ iv, ciVal = .inductInfo iv) ∨ (∃ cv, ciVal = .ctorInfo cv) ∨
        (∃ rv, ciVal = .recInfo rv)) ∧
      SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m ∧
      SfCleanBlkAt H blk namesPtr numNames blkNms m ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

/-- Direct `sfCanonΓL1` lift of `lk_sc_cinfo_names_ok` for `blk ≠ 0` and
`inductInfo | ctorInfo | recInfo`. -/
theorem sfCanonΓL1_has_sc_cinfo_names_ok_blk (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_cinfo_names_ok" sfScCinfoNamesOkBlkRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    ec_sub_filt (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil] using
      FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hCk : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok, lk_sc_cinfo_names_ok]
      lkStd3CleanCheck_fns :=
    ec_sub_filt (fun (f : Fn) => f.name == "lk_sc_name_ok" ||
      f.name == "lk_sc_name_list_ok" || f.name == "lk_sc_cinfo_names_ok") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_name_ok, lk_sc_name_list_ok])
    (f := lk_sc_cinfo_names_ok)
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using
      ec_scCache_sub_rtCoreEnv hCore (List.nil_sublist _) (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_cinfo_names_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, blk, nm, ci, ⟨⟩⟩ m Q ⟨rt, H, n, ciVal, es, cap, len, tomb, ver, upGen,
    qi, tl, slots, namesPtr, numNames, blkNms, hinv, hnm, hci, hKind, hTab, hBlk, hQ⟩
  dsimp [lk_sc_cinfo_names_ok]; unfold Func.wp lk_sc_cinfo_names_ok_body
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  rcases hKind with ⟨iv, rfl⟩ | ⟨cv, rfl⟩ | ⟨rv, rfl⟩
  · rcases hci with ⟨vp, hcCi, _, cvp, npp, nip, ap, cp, nnp, hcV, _, _, _, hap, hcp, _⟩
    obtain ⟨_, hcins, _, hdrCi, RhCi, htCi, hmHCi⟩ := ec_liveCtor_tag hinv hcCi (by decide)
    obtain ⟨R0Ci, hR0Ci⟩ := ec_liveCtor_field64 hinv hcCi 0 (by simp)
    obtain ⟨R3V, hR3V⟩ := ec_liveCtor_field64 hinv hcV 3 (by simp)
    obtain ⟨R4V, hR4V⟩ := ec_liveCtor_field64 hinv hcV 4 (by simp)
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hcins])]; refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htCi]
    refine ec_wp_get hGet (i := 0#32) (by simpa using hR0Ci) ?_; c0_hsteps
    refine ec_wp_get hGet (i := 3#32) (by
      rw [show ((3#32 : BitVec 32).setWidth 64 <<< 3) = BitVec.ofNat 64 3 * 8#64 by decide]
      exact hR3V) ?_
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_list_ok_blk ro hnd
    dsimp only [vals, Arg.val, sfScNameListOkBlkRoSpec]
    refine ⟨rt, H, iv.all, es, cap, len, tomb, ver, upGen, qi, tl, slots, namesPtr, numNames,
      blkNms, hinv, hap, fun h => absurd rfl h, hTab, hBlk, fun rc1 => ?_⟩
    by_cases hrc1 : rc1 = 0#32
    · subst hrc1; c0_hsteps; exact hQ 0#32
    · c0_hsteps
      refine ec_wp_get hGet (i := 4#32) (by
        rw [show ((4#32 : BitVec 32).setWidth 64 <<< 3) = BitVec.ofNat 64 4 * 8#64 by decide]
        exact hR4V) ?_
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_list_ok_blk ro hnd
      dsimp only [vals, Arg.val, sfScNameListOkBlkRoSpec]
      exact ⟨rt, H, iv.ctors, es, cap, len, tomb, ver, upGen, qi, tl, slots, namesPtr, numNames,
        blkNms, hinv, hcp, fun h => absurd rfl h, hTab, hBlk, fun rc2 => by c0_hsteps; exact hQ rc2⟩
  · rcases hci with ⟨vp, hcCi, cvp, ip, cip, npp, nfp, hcV, _, hip, _, _, _⟩
    obtain ⟨_, hcins, _, hdrCi, RhCi, htCi, hmHCi⟩ := ec_liveCtor_tag hinv hcCi (by decide)
    obtain ⟨R0Ci, hR0Ci⟩ := ec_liveCtor_field64 hinv hcCi 0 (by simp)
    obtain ⟨R1V, hR1V⟩ := ec_liveCtor_field64 hinv hcV 1 (by simp)
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hcins])]; refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htCi]
    refine ec_wp_get hGet (i := 0#32) (by simpa using hR0Ci) ?_; c0_hsteps
    refine ec_wp_get hGet (i := 1#32) (by
      rw [show ((1#32 : BitVec 32).setWidth 64 <<< 3) = BitVec.ofNat 64 1 * 8#64 by decide]
      exact hR1V) ?_
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_ok_blk ro hnd
    dsimp only [vals, Arg.val, sfScNameOkBlkRoSpec]
    exact ⟨rt, H, cv.induct, es, cap, len, tomb, ver, upGen, qi, tl, slots, namesPtr, numNames,
      blkNms, hinv, hip, hTab, hBlk, fun rc => by c0_hsteps; exact hQ rc⟩
  · rcases hci with ⟨vp, hcCi, cvp, ap, npp, nip, nmp, nminp, rp, hcV, _, hap, _, _, _, _, hrp⟩
    obtain ⟨_, hcins, _, hdrCi, RhCi, htCi, hmHCi⟩ := ec_liveCtor_tag hinv hcCi (by decide)
    obtain ⟨R0Ci, hR0Ci⟩ := ec_liveCtor_field64 hinv hcCi 0 (by simp)
    obtain ⟨R1V, hR1V⟩ := ec_liveCtor_field64 hinv hcV 1 (by simp)
    obtain ⟨R6V, hR6V⟩ := ec_liveCtor_field64 hinv hcV 6 (by simp)
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hcins])]; refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htCi]
    refine ec_wp_get hGet (i := 0#32) (by simpa using hR0Ci) ?_; c0_hsteps
    refine ec_wp_get hGet (i := 1#32) (by
      rw [show ((1#32 : BitVec 32).setWidth 64 <<< 3) = BitVec.ofNat 64 1 * 8#64 by decide]
      exact hR1V) ?_
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_list_ok_blk ro hnd
    dsimp only [vals, Arg.val, sfScNameListOkBlkRoSpec]
    refine ⟨rt, H, rv.all, es, cap, len, tomb, ver, upGen, qi, tl, slots, namesPtr, numNames,
      blkNms, hinv, hap, fun h => absurd rfl h, hTab, hBlk, fun rc1 => ?_⟩
    by_cases hrc1 : rc1 = 0#32
    · subst hrc1; c0_hsteps; exact hQ 0#32
    · c0_hsteps
      refine ec_wp_get hGet (i := 6#32) (by
        rw [show ((6#32 : BitVec 32).setWidth 64 <<< 3) = BitVec.ofNat 64 6 * 8#64 by decide]
        exact hR6V) ?_
      c0_hsteps_nogrp
      refine wp_while_record (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List LkRecursorRule)
        (fun s => (s.1, s.2.1, ())) (fun s => 256 - s.2.1.toNat)
        (fun s => s.2.1.toNat ≤ 256 ∧ LkListRealizes H LkPersistMap.empty
          (LkRecursorRule.Realizes H LkPersistMap.empty) s.2.2 s.1) (fun _ => Eq m) emp
        (fun _ hL => hL (rp, 0#32, rv.rules) m ⟨Nat.zero_le _, hrp⟩ (by rw [sep_emp]))
        fun _ ⟨rs, steps, rls⟩ m1 ⟨hle, hrls⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hle hrls ⊢
      by_cases hlt : steps.toNat < 256
      · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
        rcases ec_liveList_step hinv hrls with ⟨rfl, rfl⟩ |
            ⟨rr, tlR, rrp, tp, hdr, Rh, R0, R1, rfl, hne, hns, hand, ht, hmH, hR0, hR1, hrr, htl⟩
        · clear ih; c0_hsteps; exact hQ 1#32
        have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hne1 : rs ≠ 1#64 := fun h => by subst h; cases hand
        rcases hrr with ⟨cp, nfp, rhp, hcRr, hcp, _, _⟩
        obtain ⟨hrr0, _, hrrand, _, _, _, _⟩ := ec_liveCtor_tag hinv hcRr (by decide)
        obtain ⟨R0Rr, hR0Rr⟩ := ec_liveCtor_field64 hinv hcRr 0 (by simp)
        c0_hsteps
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by simp [hns])]; refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps
        refine ec_wp_get hGet (i := 0#32) (by simpa using hR0) ?_; c0_hsteps
        refine ec_wp_get hGet (i := 0#32) (by simpa using hR0Rr) ?_
        apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_ok_blk ro hnd
        dsimp only [vals, Arg.val, sfScNameOkBlkRoSpec]
        refine ⟨rt, H, rr.ctor, es, cap, len, tomb, ver, upGen, qi, tl, slots, namesPtr, numNames,
          blkNms, hinv, hcp, hTab, hBlk, fun rc2 => ?_⟩
        by_cases hrc2 : rc2 = 0#32
        · subst hrc2; clear ih; c0_hsteps; exact hQ 0#32
        · c0_hsteps
          refine ec_wp_get hGet (i := 1#32) (by rw [show rs + 8#64 +
            ((1#32 : BitVec 32).setWidth 64 <<< 3) = rs + 16#64 by bv_omega]; exact hR1) ?_
          have hgo := ih (tp, steps + 1#32, tlR) m (by dsimp only; rw [hs1]; omega)
            ⟨by dsimp only; rw [hs1]; omega, htl⟩ (by rw [sep_emp])
          clear ih; c0_hsteps; exact hgo
      · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; exact decide_eq_false hlt
        clear ih
        by_cases hrs1 : rs = 1#64 <;> (try subst hrs1) <;> c0_hsteps <;> exact hQ _

end

#assert_std3 SfCleanBlkAt
#assert_std3 sfCleanBlkAt_of_frame
#assert_std3 sfScCinfoIsSafeDeclIndRoSpec
#assert_std3 sfCanonΓL1_has_sc_cinfo_is_safe_decl_ind
#assert_std3 sfScNameOkBlkRoSpec
#assert_std3 sfCanonΓL1_has_sc_name_ok_blk
#assert_std3 sfScNameListOkBlkRoSpec
#assert_std3 sfCanonΓL1_has_sc_name_list_ok_blk
#assert_std3 sfScCinfoNamesOkBlkRoSpec
#assert_std3 sfCanonΓL1_has_sc_cinfo_names_ok_blk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvCleanBase
