/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinFullLink
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Kissat Callback Tier-1/3 Null-Miss & Tier-2 Semantic Recognizer
(`SingleFile/UnivV2KissatSoundCbRecog`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`lk_sf_v2_accel_cb_kissat_tier13_null_miss`**: on `mv_kissat` / `mv_kissat_cic` layout
   (`sbaH = 0#64`, `pm = 0#64`), Tier-1 (`lk_sf_v2_native_bin_cb`) and Tier-3
   (`lk_sf_v2_mode_v_cb`) unconditionally zero-mutation miss (`0#64`) with **ZERO `hJitExec`,
   ZERO `V2ModeVJitExecSound`, ZERO `hpin4`, ZERO `hfaith4`, ZERO `hFMv`**!
2. **`v2Kissat_nb5Recognize_sound`**: whenever compiled `lk_sf_v2_nb5_recognize` returns `1#32`,
   proves the exact 5-arg `LkExpr` trigger shape (`evalWpName symBs (ByteArray.mk b0)
   (ByteArray.mk b1) workCap hwp`), `V2SymMatchesBin symBs bvSolveVerifiedBin`, and `qbe3MaxBytes`
   budget fit!
3. **`v2Kissat_nb5PinScan_sound`**: whenever compiled `lk_sf_v2_is_ba_mk_name` pin scan returns
   `baMkNm ≠ 0#64`, proves `LiveNameIn H baMkNm lkV2BaMkName` (`ByteArray.mk`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbRecog

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Qbe3WpKernelSound Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 WpDecode NativeBinCb NativeBinWpCore
open NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem SfNativeBinTrigsMem rb_sep_to_roLoadMem)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivV2AccelSoundBase (lkV2BaMkName lkV2BaMkApp V2SymMatchesBin lkSfV2AccelCtxMem)
open UnivV2AccelSoundModeVWp (lk_sf_v2_accel_cb_wp lkSfV2AccelCbSpec)
open UnivV2AccelSoundNb5 (lkSfV2Nb5PinScanLoopSpec)
open UnivV2AccelTcSafeNb5Wp (lkSfV2IsBaMkNameSpec lkSfV2Nb5TableFindSpec
  lkSfV2Nb5TableFindLoopSpec)
open UnivV2AccelTcSafeNb5Wp2 (lkSfV2Nb5RecognizeSpec lkSfV2Nb5RecArgsSpec lkSfV2Nb5RecTailSpec)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatSoundCbRecog leaked arch imports: {arch.toList}"

private theorem ksr_ctor_good {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor (lkHeapGoodMpz H) LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨hp, hns, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp0, _⟩⟩
  · exact ⟨hp, hns, Or.inl ⟨o, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpay], ht, hoth, hpay⟩⟩
  · cases hp0

private theorem ksr_str_good {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (hs : LiveStrIn H p bs) : LiveStrIn (lkHeapGoodMpz H) p bs := by
  rcases hs with ⟨hp0, hns, hlt, ⟨o, sz, ac, ul, ho, htg, hpy, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · exact ⟨hp0, hns, hlt,
      Or.inl ⟨o, sz, ac, ul, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hpy, hsz⟩⟩
  · cases hp

private def ksr_exprTag : LkExpr → BitVec 32
  | .bvar _ => 0#32 | .fvar _ => 1#32 | .mvar _ => 2#32 | .sort _ => 3#32
  | .const _ _ => 4#32 | .app _ _ => 5#32 | .lam _ _ _ _ => 6#32 | .forallE _ _ _ _ => 7#32
  | .letE _ _ _ _ _ => 8#32 | .lit _ => 9#32 | .mdata _ _ => 10#32 | .proj _ _ _ => 11#32

private theorem ksr_expr_hdr {H : LkHeapMap} {mOk : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (he : LiveExprIn H p e) :
    ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = ksr_exprTag e ∧
      (hdrTag hdr).toNat ≤ 11 ∧ (hdrNumObjs hdr).toNat ≤ 4 ∧ RoCell64 mOk p hdr ∧
      RoCell64 mOk (p + (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)))) e.data := by
  have go : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      tag ≤ 11 → objs.length ≤ 4 →
      (sc = scalarToBytes i64 e.data ∨ ∃ b : UInt8, sc = scalarToBytes i64 e.data ++ [b]) →
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      tag = (ksr_exprTag e).toNat →
      ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = ksr_exprTag e ∧
        (hdrTag hdr).toNat ≤ 11 ∧ (hdrNumObjs hdr).toNat ≤ 4 ∧ RoCell64 mOk p hdr ∧
        RoCell64 mOk (p + (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))))
          e.data := fun {tag objs sc} ht ho hscEq hct hteq => by
    obtain ⟨hdr, hne, hev, htg, hno, hcH, _, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hct)
    have htgE : hdrTag hdr = ksr_exprTag e := by
      apply BitVec.eq_of_toNat_eq
      rw [htg, hteq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnoNat : (hdrNumObjs hdr).toNat = objs.length := by
      rw [hno, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsh : ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)).toNat = objs.length * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        show (3 : BitVec 64).toNat = 3 from rfl, hnoNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hOff : 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)) =
        8#64 + BitVec.ofNat 64 (objs.length * 8) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcD : RoCell64 mOk (p + (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))))
        e.data := by
      rw [hOff, ← BitVec.add_assoc]; rcases hsc with ⟨R, hms⟩
      rcases hscEq with rfl | ⟨b, rfl⟩
      · exact ⟨R, by change (bytes _ (scalarToBytes i64 e.data) ⋆ R) mOk; exact hms⟩
      · have hlen8 : (scalarToBytes i64 e.data).length = 8 := by
          rw [scalarToBytes_length]; rfl
        have hlen1 : ([b] : List UInt8).length = 1 := rfl
        have hsp := bytes_append_split (p + 8#64 + BitVec.ofNat 64 (objs.length * 8))
          (scalarToBytes i64 e.data) [b] 8 hlen8 (by rw [List.length_append, hlen8, hlen1]; decide)
        change (bytes (p + 8#64 + BitVec.ofNat 64 (objs.length * 8))
          (scalarToBytes i64 e.data ++ [b]) ⋆ R) mOk at hms
        rw [hsp] at hms
        exact ⟨_, by change (bytes _ (scalarToBytes i64 e.data) ⋆ _) mOk; fperm hms⟩
    exact ⟨hdr, hne, hev, htgE, by rw [htgE]; exact hteq ▸ ht, by omega, hcH, hcD⟩
  cases e with
  | bvar _ => rcases he with ⟨_, hct, _⟩; exact go (by decide) (by simp) (Or.inl rfl) hct rfl
  | fvar _ => rcases he with ⟨_, hct, _⟩; exact go (by decide) (by simp) (Or.inl rfl) hct rfl
  | mvar _ => rcases he with ⟨_, hct, _⟩; exact go (by decide) (by simp) (Or.inl rfl) hct rfl
  | sort _ => rcases he with ⟨_, hct, _⟩; exact go (by decide) (by simp) (Or.inl rfl) hct rfl
  | const _ _ =>
      rcases he with ⟨_, _, hct, _, _, _⟩; exact go (by decide) (by simp) (Or.inl rfl) hct rfl
  | app _ _ => rcases he with ⟨_, _, hct, _, _⟩; exact go (by decide) (by simp) (Or.inl rfl) hct rfl
  | lam _ _ _ _ =>
    rcases he with ⟨_, _, _, hct, _, _, _⟩; exact go (by decide) (by simp) (Or.inr ⟨_, rfl⟩) hct rfl
  | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hct, _, _, _⟩; exact go (by decide) (by simp) (Or.inr ⟨_, rfl⟩) hct rfl
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hct, _, _, _, _⟩
    exact go (by decide) (by simp) (Or.inr ⟨_, rfl⟩) hct rfl
  | lit _ => rcases he with ⟨_, hct, _⟩; exact go (by decide) (by simp) (Or.inl rfl) hct rfl
  | mdata _ _ =>
      rcases he with ⟨_, _, hct, _, _⟩; exact go (by decide) (by simp) (Or.inl rfl) hct rfl
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hct, _, _, _⟩; exact go (by decide) (by simp) (Or.inl rfl) hct rfl

private theorem ksr_isPtr_true {p : BitVec 64} {m : Mem 64} {K : Post [i32]}
    (hne : p ≠ 0#64) (hev : (p &&& 1#64) = 0#64) (hK : K (1#32, ()) m) :
    lkCps lkRoIsPtrSpec (p, ()) K m := by
  dsimp only [lkCps, lkRoIsPtrSpec]
  rw [show (p != 0#64 && (p &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
    ite_eq_left rfl]
  exact hK

private theorem ksr_roExprIsGround {H : LkHeapMap} {mOk m : Mem 64} {p : BitVec 64} {e : LkExpr}
    {R : Mem 64 → Prop} {K : Post [i32]}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (he : LiveExprIn H p e) (hm : (Eq mOk ⋆ R) m)
    (hK : K (if exprDataIsGround e.data then 1#32 else 0#32, ()) m) :
    lkCps lkRoExprIsGroundSpec (p, ()) K m := by
  obtain ⟨hdr, hne, hev, _, htle, hno, hcH, hcD⟩ := ksr_expr_hdr hRo he
  have hOffBnd : 8 ≤ (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat ∧
      (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat + 8 ≤ 2 ^ 64 := by
    have hsh :
        ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)).toNat = (hdrNumObjs hdr).toNat * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, hsh,
      Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨R0, hR0⟩ := lkDecodeRoCell64_sep_of_off hOffBnd.1 hOffBnd.2 hcH hcD
  rw [← BitVec.add_assoc] at hR0
  have hmPair : (cell64 p hdr ⋆
      cell64 (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) e.data ⋆
      (R0 ⋆ R)) m := by
    have h1 := sep_mono (P := Eq mOk)
      (P' := cell64 p hdr ⋆ cell64 (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)))
        e.data ⋆ R0) (fun _ hx => hx ▸ hR0) hm
    fperm h1
  exact Or.inr (Or.inr ⟨hdr, e.data, R0 ⋆ R, hne, hev, hmPair,
    by unfold BitVec.ult; simp [show (11#32 : BitVec 32).toNat = 11 from rfl]; omega, hK⟩)

private theorem ksr_liveName_one_anon {H : LkHeapMap} {nm : LkName}
    (h : LiveNameIn H 1#64 nm) : nm = .anonymous := by
  cases nm with
  | anonymous => rfl
  | str _ _ => rcases h with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact absurd hns (by decide)
  | num _ _ => rcases h with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact absurd hns (by decide)

private theorem ksr_liveLevels_one_nil {α : Type} {R : α → BitVec 64 → Prop}
    {H : LkHeapMap} {P : LkPersistMap} {xs : List α}
    (h : LkListRealizes H P R xs 1#64) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => rcases h with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact absurd hns (by decide)

private theorem ksr_isBaMkName_ro_sound (ro : RoState) {H : LkHeapMap} {mOk m : Mem 64}
    {nm : BitVec 64} {nmV : LkName} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hLive : LiveNameIn H nm nmV)
    (hm : (Eq mOk ⋆ F) m)
    (hQ : ∀ ok : BitVec 32, (ok = 0#32 ∨ (ok = 1#32 ∧ nmV = lkV2BaMkName)) → Q (ok, ()) m) :
    lkCps (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec) (nm, ()) Q m := by
  have hLift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mOk) → ∃ R', (P ⋆ R') m := fun {P} ⟨R, hp⟩ =>
    ⟨R ⋆ F, by
      have h1 := sep_mono (P := Eq mOk) (P' := P ⋆ R) (fun _ hx => hx ▸ hp) hm; fperm h1⟩
  have hA0 : ∀ p : BitVec 64, p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 8#64 := fun p => by change p + 8#64 + 0#64 = p + 8#64; bv_omega
  have hA1 : ∀ p : BitVec 64, p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 16#64 := fun p => by change p + 8#64 + 8#64 = p + 16#64; bv_omega
  have hStrRo : ∀ {sP : BitVec 64} {sBs : List UInt8} {K : Mem 64 → Prop}, LiveStrIn H sP sBs →
      ((sBs ++ [0]).length < 2 ^ 64 →
        (∃ Rsz, (cell64 (sP + 8#64) (BitVec.ofNat 64 (sBs ++ [0]).length) ⋆ Rsz)
          (roLoadMem ro.mem m)) →
        (∃ Rbs, (bytes (sP + 32#64) (sBs ++ [0]) ⋆ Rbs) (roLoadMem ro.mem m)) →
        K m) →
      lkCps lkRoIsPtrSpec (sP, ()) (fun (p, ()) m1 =>
        if p = 0#32 then Q (0#32, ()) m1
        else lkCps lkRoObjTagSpec (sP, ()) (fun (t, ()) m2 =>
          if t ≠ 249#32 then Q (0#32, ()) m2 else K m2) m1) m := fun {sP sBs K} hStr hK => by
    obtain ⟨hdr, hne, hev, ht, hlLt, hch, hcsz, hbs⟩ :=
      lkDecodeObjsRo_roString hRo (ksr_str_good hStr)
    dsimp only [lkCps, lkRoIsPtrSpec]
    rw [show (sP != 0#64 && (sP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
      ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    obtain ⟨Rh, hmh⟩ := hLift hch
    refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
    rw [ht, ite_eq_right (by decide : ¬ (249#32 : BitVec 32) ≠ 249#32)]
    obtain ⟨Rsz, hmsz⟩ := hLift hcsz; obtain ⟨Rbs, hmbs⟩ := hLift hbs
    exact hK hlLt (rb_sep_to_roLoadMem (roMem := ro.mem) hmsz)
      (rb_sep_to_roLoadMem (roMem := ro.mem) hmbs)
  dsimp only [lkSfV2IsBaMkNameSpec, lkCps, lkRoIsPtrSpec]
  cases nmV with
  | anonymous =>
    subst hLive
    rw [show ((1#64 : BitVec 64) != 0#64 && (1#64 &&& 1#64) == 0#64) = false by decide,
      ite_eq_right (by decide : ¬ (false = true)), ite_eq_left rfl]
    exact hQ 0#32 (Or.inl rfl)
  | num _ _ =>
    rcases hLive with ⟨_, _, hct, _, _⟩
    obtain ⟨hdr, hne, hev, ht, _, hch, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hct)
    rw [show (nm != 0#64 && (nm &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
      ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    obtain ⟨Rh, hmh⟩ := hLift hch
    refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
    rw [ht, ite_eq_left (by decide : (2#32 : BitVec 32) ≠ 1#32)]
    exact hQ 0#32 (Or.inl rfl)
  | str pre s1Bs =>
    rcases hLive with ⟨preP, s1P, hct, hPreL, hs1L⟩
    obtain ⟨hdr, hne, hev, ht, _, hch, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hct)
    rw [show (nm != 0#64 && (nm &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
      ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    obtain ⟨Rh, hmh⟩ := hLift hch
    refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
    rw [ht, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
    have hcPre : ∃ R, (cell64 (nm + 8#64) preP ⋆ R) mOk := by
      rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
    have hcS1 : ∃ R, (cell64 (nm + 16#64) s1P ⋆ R) mOk := by
      rcases harr with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
      rw [show (8#64 : BitVec 64) + 8 = 16#64 from rfl] at hma; exact ⟨_, by fperm hma⟩
    obtain ⟨Rpr, hmpr⟩ := hLift hcPre; obtain ⟨Rs1, hms1⟩ := hLift hcS1
    refine ⟨preP, Rpr, by rw [hA0]; exact hmpr, s1P, Rs1, by rw [hA1]; exact hms1, ?_⟩
    cases pre with
    | anonymous =>
      subst hPreL
      rw [show ((1#64 : BitVec 64) != 0#64 && (1#64 &&& 1#64) == 0#64) = false by decide,
        ite_eq_right (by decide : ¬ (false = true)), ite_eq_left rfl]
      exact hQ 0#32 (Or.inl rfl)
    | num _ _ =>
      rcases hPreL with ⟨_, _, hctP, _, _⟩
      obtain ⟨hdrP, hneP, hevP, htP, _, hchP, _, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hctP)
      rw [show (preP != 0#64 && (preP &&& 1#64) == 0#64) = true by
          simp [bne_iff_ne.mpr hneP, hevP],
        ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      obtain ⟨RhP, hmhP⟩ := hLift hchP
      refine Or.inr (Or.inr ⟨hdrP, RhP, hneP, hevP, hmhP, ?_⟩); dsimp only
      rw [htP, ite_eq_left (by decide : (2#32 : BitVec 32) ≠ 1#32)]
      exact hQ 0#32 (Or.inl rfl)
    | str pre0 s0Bs =>
      rcases hPreL with ⟨pre0P, s0P, hctP, hPre0L, hs0L⟩
      obtain ⟨hdrP, hneP, hevP, htP, _, hchP, harrP, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hctP)
      rw [show (preP != 0#64 && (preP &&& 1#64) == 0#64) = true by
          simp [bne_iff_ne.mpr hneP, hevP],
        ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      obtain ⟨RhP, hmhP⟩ := hLift hchP
      refine Or.inr (Or.inr ⟨hdrP, RhP, hneP, hevP, hmhP, ?_⟩); dsimp only
      rw [htP, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
      have hcPre0 : ∃ R, (cell64 (preP + 8#64) pre0P ⋆ R) mOk := by
        rcases harrP with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
      have hcS0 : ∃ R, (cell64 (preP + 16#64) s0P ⋆ R) mOk := by
        rcases harrP with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
        rw [show (8#64 : BitVec 64) + 8 = 16#64 from rfl] at hma; exact ⟨_, by fperm hma⟩
      obtain ⟨Rpr0, hmpr0⟩ := hLift hcPre0
      refine ⟨pre0P, Rpr0, by rw [hA0]; exact hmpr0, ?_⟩; dsimp only
      by_cases hp0 : pre0P ≠ 1#64; · rw [ite_eq_left hp0]; exact hQ 0#32 (Or.inl rfl)
      rw [ite_eq_right hp0]
      have hpre0Eq : pre0 = .anonymous :=
        ksr_liveName_one_anon (Classical.not_not.mp hp0 ▸ hPre0L)
      subst hpre0Eq
      obtain ⟨Rs0, hms0⟩ := hLift hcS0
      refine ⟨s0P, Rs0, by rw [hA1]; exact hms0, ?_⟩
      exact hStrRo hs1L fun hl1Lt hsz1E hbs1E => by
        obtain ⟨Rsz1, hmsz1⟩ := hsz1E; obtain ⟨Rb1, hmbs1⟩ := hbs1E
        refine ⟨_, Rsz1, hmsz1, ?_⟩
        by_cases hsz1 : BitVec.ofNat 64 (s1Bs ++ [0]).length ≠ 3#64
        · rw [ite_eq_left hsz1]; exact hQ 0#32 (Or.inl rfl)
        rw [ite_eq_right hsz1]
        have hlen1 : (s1Bs ++ [0]).length = 3 := by
          have h := congrArg BitVec.toNat (Classical.not_not.mp hsz1)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1Lt] at h; exact h
        have hlen1' : s1Bs.length = 2 := by simp at hlen1; omega
        rcases s1Bs with _ | ⟨b10, _ | ⟨b11, _ | _⟩⟩ <;> try (simp at hlen1')
        refine ⟨b10, b11, 0, Rb1, by exact hmbs1, ?_⟩
        by_cases hb1 : b10 ≠ 109 ∨ b11 ≠ 107 ∨ (0 : UInt8) ≠ 0
        · rw [ite_eq_left hb1]; exact hQ 0#32 (Or.inl rfl)
        rw [ite_eq_right hb1]
        have h1b := not_or.mp hb1
        have h2b := not_or.mp h1b.2
        have hb10 : b10 = 109 := Classical.not_not.mp h1b.1
        have hb11 : b11 = 107 := Classical.not_not.mp h2b.1
        subst hb10; subst hb11
        exact hStrRo hs0L fun hl0Lt hsz0E hbs0E => by
          obtain ⟨Rsz0, hmsz0⟩ := hsz0E; obtain ⟨Rb0, hmbs0⟩ := hbs0E
          refine ⟨_, Rsz0, hmsz0, ?_⟩
          by_cases hsz0 : BitVec.ofNat 64 (s0Bs ++ [0]).length ≠ 10#64
          · rw [ite_eq_left hsz0]; exact hQ 0#32 (Or.inl rfl)
          rw [ite_eq_right hsz0]
          have hlen0 : (s0Bs ++ [0]).length = 10 := by
            have h := congrArg BitVec.toNat (Classical.not_not.mp hsz0)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl0Lt] at h; exact h
          have hlen0' : s0Bs.length = 9 := by simp at hlen0; omega
          rcases s0Bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ |
            ⟨c7, _ | ⟨c8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hlen0')
          refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, 0, Rb0, by exact hmbs0, ?_⟩
          by_cases hc0 : c0 ≠ 66 ∨ c1 ≠ 121 ∨ c2 ≠ 116 ∨ c3 ≠ 101 ∨ c4 ≠ 65 ∨ c5 ≠ 114 ∨
              c6 ≠ 114 ∨ c7 ≠ 97 ∨ c8 ≠ 121 ∨ (0 : UInt8) ≠ 0
          · rw [ite_eq_left hc0]; exact hQ 0#32 (Or.inl rfl)
          · rw [ite_eq_right hc0]
            simp only [not_or, Classical.not_not] at hc0
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := hc0
            exact hQ 1#32 (Or.inr ⟨rfl, by
              unfold lkV2BaMkName lkStrName2 lkStrName1
              rw [Spec.byteArray_toList_eq_data_toList, Spec.byteArray_toList_eq_data_toList]
              exact congr (congrArg LkName.str (congrArg (LkName.str .anonymous) (by decide)))
                (by decide)⟩)

private theorem ksr_strEqSlice_ro_sound (ro : RoState) {H : LkHeapMap} {mOk m : Mem 64}
    {sO ptr len : BitVec 64} {sBs sliceBs : List UInt8} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hStr : LiveStrIn H sO sBs)
    (hLen : sliceBs.length = len.toNat) (hm : (Eq mOk ⋆ F) m)
    (hSlice : ∃ Rp, (bytes ptr sliceBs ⋆ Rp) (roLoadMem ro.mem m))
    (hQ : ∀ ok : BitVec 32, (ok = 0#32 ∨ (ok = 1#32 ∧ sBs = sliceBs)) → Q (ok, ()) m) :
    lkCps (lkSfNbStrEqSliceRealSpec ro) (sO, ptr, len, ()) Q m := by
  have hLift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mOk) → ∃ R', (P ⋆ R') m := fun {P} ⟨R, hp⟩ =>
    ⟨R ⋆ F, by
      have h1 := sep_mono (P := Eq mOk) (P' := P ⋆ R) (fun _ hx => hx ▸ hp) hm; fperm h1⟩
  unfold lkCps lkSfNbStrEqSliceRealSpec lkSfNbStrEqSliceSpec; dsimp only
  by_cases hmax : len = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hmax]; exact hQ 0#32 (Or.inl rfl)
  rw [ite_eq_right hmax]
  obtain ⟨hdr, hne, hev, ht, hlLt, hch, hcsz, hbs⟩ :=
    lkDecodeObjsRo_roString hRo (ksr_str_good hStr)
  let ds : List UInt8 := sBs ++ [0]
  dsimp only [lkCps, lkRoIsPtrSpec]
  rw [show (sO != 0#64 && (sO &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
    ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  obtain ⟨Rh, hmh⟩ := hLift hch
  dsimp only [lkCps, lkRoObjTagSpec]
  refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩)
  rw [ht, ite_eq_right (by decide : ¬ (249#32 : BitVec 32) ≠ 249#32)]
  obtain ⟨Rsz, hmsz⟩ := hLift hcsz
  refine ⟨BitVec.ofNat 64 ds.length, Rsz, hmsz, ?_⟩
  by_cases hsz : BitVec.ofNat 64 ds.length ≠ len + 1#64
  · rw [ite_eq_left hsz]; exact hQ 0#32 (Or.inl rfl)
  rw [ite_eq_right hsz]
  have hltMax : len.toNat + 1 < 2 ^ 64 := by bv_omega
  have hdsLen : ds.length = len.toNat + 1 := by
    have h := congrArg BitVec.toNat (Classical.not_not.mp hsz)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlLt, BitVec.toNat_add,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hltMax] at h
    exact h
  obtain ⟨Rd, hmd⟩ := hLift hbs; obtain ⟨Rp, hmp⟩ := hSlice
  refine ⟨ds, sliceBs, Rd, Rp, hdsLen, hLen, hmd, hmp, ?_⟩
  by_cases heq : ds = sliceBs ++ [0]
  · rw [ite_eq_left heq]
    exact hQ 1#32 (Or.inr ⟨rfl, List.append_inj_left' heq rfl⟩)
  · rw [ite_eq_right heq]; exact hQ 0#32 (Or.inl rfl)

private theorem ksr_bvSolve_drop_findSegStart :
    let trigBs := bvSolveVerifiedBin.triggerName.toUTF8.data.toList
    trigBs.drop (findSegStartPure trigBs trigBs.length) =
      match trigBs.reverse.takeWhile (· != 46) with
      | [] => trigBs
      | seg => seg.reverse := by
  have hnm : bvSolveVerifiedBin.triggerName =
      "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf" := rfl
  dsimp only; rw [hnm]; decide

public section

/-- Exact-trigger-bytes NativeBin table memory predicate (`0` new structures!):
identical to `SfNativeBinTableMem` with the trigger byte slice pinned to
`bin.triggerName.toUTF8.data.toList` (as emitted by `mkNativeBinRodataDefs`!). -/
@[expose] def SfNativeBinTableExactMem (ro : RoState) (bins : List VerifiedNativeBin)
    (tbl : BitVec 64) (m : Mem 64) : Prop :=
  bins.length ≤ 1024 ∧
  ∃ (entries : List (NativeBinEntryVal × List UInt8)),
    entries.length = bins.length ∧
    (∀ i (hi : i < bins.length) (hiE : i < entries.length),
      let bin := bins[i]'hi
      let p := entries[i]'hiE
      ro.codeAddr bin.fn = some p.1.fnPtr ∧
      p.1.maxWork = BitVec.ofNat 64 bin.maxWorkCap ∧
      p.1.outLen = 0#64 ∧
      p.2 = bin.triggerName.toUTF8.data.toList ∧
      p.2.length = p.1.trigLen.toNat ∧ p.1.trigLen.toNat < 2 ^ 64) ∧
    (lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆ SfNativeBinTrigsMem entries) m

theorem sfNativeBinTableExactMem_to_mem {ro : RoState} {bins : List VerifiedNativeBin}
    {tbl : BitVec 64} {m : Mem 64} (h : SfNativeBinTableExactMem ro bins tbl m) :
    SfNativeBinTableMem ro bins tbl m := by
  rcases h with ⟨hLen, entries, hEl, hOk, hm⟩
  exact ⟨hLen, entries, hEl, fun i hi hiE =>
    let ⟨h1, h2, h3, _, h5, h6⟩ := hOk i hi hiE; ⟨h1, h2, h3, h5, h6⟩, hm⟩

end

private theorem ksr_tableFind_ro_sound (ro : RoState) {H : LkHeapMap} {mOk m : Mem 64}
    {tbl symStr : BitVec 64} {sBs : List UInt8} {F : Mem 64 → Prop} {Q : Post [i64]}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hStr : LiveStrIn H symStr sBs)
    (hm : (Eq mOk ⋆ SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ F) m)
    (hQ : ∀ idx : BitVec 64,
      ((idx = 0#64 ∧ V2SymMatchesBin sBs bvSolveVerifiedBin) ∨ idx = 1#64) → Q (idx, ()) m) :
    lkCps (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
      (tbl, 1#64, symStr, ()) Q m := by
  obtain ⟨mT, mR, huT, hdT, ⟨_, entries, hEntL, hEntOk, hmT⟩, hmR⟩ := sep_iff.mp (by fperm hm :
    (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ (Eq mOk ⋆ F)) m)
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEntL)
  obtain ⟨_, _, _, hTrigBsEq, hTrigEq, _⟩ := hEntOk 0 (by decide) (by simp)
  have hTrigEqBv : trigBs = bvSolveVerifiedBin.triggerName.toUTF8.data.toList := by
    simpa using hTrigBsEq
  have hTrigTn : ent.trigLen.toNat = trigBs.length := hTrigEq.symm
  have hTrigLt : trigBs.length < 2 ^ 64 := hTrigTn ▸ ent.trigLen.isLt
  have hmFull : (lkSfNativeBinEntryMem tbl ent ⋆ bytes ent.trigPtr trigBs ⋆ Eq mOk ⋆ F) m := by
    have h0 := sep_iff.mpr ⟨mT, mR, huT, hdT, hmT, hmR⟩
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, SfNativeBinTrigsMem,
      sep_emp] at h0
    fperm h0
  dsimp only [lkSfV2Nb5TableFindSpec, lkSfV2Nb5TableFindLoopSpec, lkCps]
  refine ⟨[ent], rfl, by decide, ?_, ?_⟩
  · have h1 := rb_sep_to_roLoadMem (roMem := ro.mem) (by fperm hmFull :
      (lkSfNativeBinEntryMem tbl ent ⋆ _) m)
    simpa [BitVec.add_zero] using h1
  by_cases hgood : ent.fnPtr ≠ 0#64 ∧ ent.outLen = 0#64 ∧ ent.trigPtr ≠ 0#64 ∧ ent.trigLen ≠ 0#64
  · rw [ite_eq_left hgood]
    obtain ⟨Rbs, hmbsRo⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) (by fperm hmFull :
      (bytes ent.trigPtr trigBs ⋆ _) m)
    refine ⟨trigBs, Rbs, by rw [hTrigTn]; exact Nat.le_refl _, hTrigLt, hmbsRo, ?_⟩; dsimp only
    let ssN : Nat := findSegStartPure trigBs ent.trigLen.toNat
    have hssLe : ssN ≤ trigBs.length := by
      have go : ∀ k, findSegStartPure trigBs k ≤ k := fun k => by
        induction k with
        | zero => exact Nat.le_refl 0
        | succ n ih =>
          unfold findSegStartPure; split
          · exact Nat.le_refl _
          · exact Nat.le_trans ih (Nat.le_succ n)
      have := go ent.trigLen.toNat; omega
    have hssTn : (BitVec.ofNat 64 ssN).toNat = ssN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hEntCells : ∃ R1, (cell64 (tbl + BitVec.ofNat 64 (0 * 40)) ent.trigPtr ⋆
        cell64 (tbl + BitVec.ofNat 64 (0 * 40) + 8#64) ent.trigLen ⋆ R1) (roLoadMem ro.mem m) := by
      unfold lkSfNativeBinEntryMem at hmFull
      obtain ⟨R1, hR1⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) (by fperm hmFull :
        ((cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen) ⋆ _) m)
      exact ⟨R1, by simpa [BitVec.add_zero] using (by fperm hR1)⟩
    refine ⟨hEntCells, ?_⟩
    have hKFull : (∃ R2, (cell64 (tbl + BitVec.ofNat 64 (0 * 40)) ent.trigPtr ⋆
          cell64 (tbl + BitVec.ofNat 64 (0 * 40) + 8#64) ent.trigLen ⋆ R2) (roLoadMem ro.mem m)) ∧
        lkCps (lkSfNbStrEqSliceRealSpec ro) (symStr, ent.trigPtr, ent.trigLen, ())
          (fun (eqF, ()) m3 =>
            if eqF ≠ 0#32 then Q (BitVec.ofNat 64 0, ()) m3 else Q (1#64, ()) m3) m := by
      refine ⟨hEntCells, ksr_strEqSlice_ro_sound ro hRo hStr hTrigTn.symm (by fperm hm)
        ⟨Rbs, hmbsRo⟩ fun ok hok => ?_⟩
      dsimp only
      rcases hok with rfl | ⟨rfl, hsEq⟩
      · rw [ite_eq_right (by intro h; exact h rfl)]; exact hQ 1#64 (Or.inr rfl)
      · rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        exact hQ 0#64 (Or.inl ⟨rfl, Or.inr (hsEq.trans hTrigEqBv)⟩)
    by_cases hsl0 : ent.trigLen - BitVec.ofNat 64 ssN ≠ 0#64
    · rw [ite_eq_left hsl0]
      have hDropLen : (trigBs.drop ssN).length = (ent.trigLen - BitVec.ofNat 64 ssN).toNat := by
        rw [List.length_drop, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hTrigTn, hssTn]; omega),
          hTrigTn, hssTn]
      have hDropBytes : ∃ Rp, (bytes (ent.trigPtr + BitVec.ofNat 64 ssN) (trigBs.drop ssN) ⋆ Rp)
          (roLoadMem ro.mem m) := by
        have hEqBs : trigBs = trigBs.take ssN ++ trigBs.drop ssN := (List.take_append_drop _ _).symm
        have hTakeL : (trigBs.take ssN).length = ssN := List.length_take_of_le hssLe
        have hmSplit := hmbsRo
        rw [hEqBs] at hmSplit; unfold bytes at hmSplit
        rw [Mem.At_append_sep (trigBs.take ssN) (trigBs.drop ssN) ent.trigPtr (by
          rw [hTakeL, List.length_drop]; omega), hTakeL] at hmSplit
        exact ⟨_, by unfold bytes; fperm hmSplit⟩
      refine ksr_strEqSlice_ro_sound ro hRo hStr hDropLen (by fperm hm) hDropBytes fun ok hok => ?_
      dsimp only
      rcases hok with rfl | ⟨rfl, hsEq⟩
      · rw [ite_eq_right (by intro h; exact h rfl)]; exact hKFull
      · rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        have hMatchSeg : V2SymMatchesBin sBs bvSolveVerifiedBin := by
          left; rw [hsEq]; dsimp only [ssN]; rw [hTrigTn, hTrigEqBv]
          exact ksr_bvSolve_drop_findSegStart
        exact hQ 0#64 (Or.inl ⟨rfl, hMatchSeg⟩)
    · rw [ite_eq_right hsl0]; exact hKFull
  · rw [ite_eq_right hgood]; exact hQ 1#64 (Or.inr rfl)

private theorem ksr_recTail_ro_sound (ro : RoState)
    {rt tbl nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 aHwpP b0LP b1LP wLP : BitVec 64}
    {aHwpE : LkExpr} {n0 n1 nw : Nat} {H : LkHeapMap} {ext : AllocMap}
    {S : BitVec 64 → Prop} {mOk mBad m : Mem 64} {F Fz : Mem 64 → Prop} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (haHwpL : LiveExprIn H aHwpP aHwpE)
    (hb0LL : LiveLitIn H b0LP (.natVal n0)) (hb1LL : LiveLitIn H b1LP (.natVal n1))
    (hwLL : LiveLitIn H wLP (.natVal nw))
    (hRb0L : HeapReach H S b0LP) (hRb1L : HeapReach H S b1LP)
    (hBack : ∀ a0 a1 a2 a3 a4 a5 a6 m',
      (Eq mOk ⋆ Eq mBad ⋆ lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
        lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆ F) m')
    (hm0 : (Eq mOk ⋆ Eq mBad ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F) m)
    (hFail : ∀ w0 w1 w2 w3 w4 w5 w6 m',
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆ F) m' → Q (0#32, ()) m')
    (hOk : ∀ (b0N b1N : BitVec 64) (b0 b1 : ByteArray) (m' : Mem 64),
      b0.size + b1.size + nw ≤ qbe3MaxBytes → nw ≤ bvSolveVerifiedBin.maxWorkCap →
      LiveNatIn H b0N n0 → LiveNatIn H b1N n1 → HeapReach H S b0N → HeapReach H S b1N →
      encodeBytesU8 b0.data.toList = n0 → encodeBytesU8 b1.data.toList = n1 →
      lkDataIsGround aHwpE.data = true →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
        lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
          (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 nw) aHwpP ⋆ F) m' →
      Q (1#32, ()) m') :
    lkSfV2Nb5RecTailSpec ro lkRoIsPtrSpec lkRoExprIsGroundSpec lkRoCtorGetSpec
      lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec tbl nbTrig 0#64 aHwpP b0LP b1LP wLP m Q := by
  dsimp only [lkSfV2Nb5RecTailSpec, lkCps]
  have hGet0 : ∀ {p x : BitVec 64} {tag : Nat} {sc : List UInt8} {m' : Mem 64} {R' : Mem 64 → Prop},
      LkTwoZoneCtor H LkPersistMap.empty p tag [x] sc → (Eq mOk ⋆ R') m' →
      ∃ R, (cell64 (p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64))) x ⋆ R) m' := by
    intro p x tag sc m' R' hct hm'
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hct)
    rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma
    have h1 := sep_mono (P := Eq mOk) (fun _ hx => hx ▸ hma) hm'
    rw [show p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = p + 8#64 by
      change p + 8#64 + 0#64 = p + 8#64; bv_omega]
    exact ⟨_, by fperm h1⟩
  rcases hb0LL with ⟨b0N, hctB0, hb0L⟩; rcases hb1LL with ⟨b1N, hctB1, hb1L⟩
  rcases hwLL with ⟨wN, hctW, hwL⟩
  obtain ⟨Rb0g, hmb0g⟩ := hGet0 hctB0 (by fperm hm0 : (Eq mOk ⋆ _) m)
  obtain ⟨Rb1g, hmb1g⟩ := hGet0 hctB1 (by fperm hm0 : (Eq mOk ⋆ _) m)
  refine ⟨b0N, Rb0g, hmb0g, b1N, Rb1g, hmb1g, nb5, _,
    by unfold lkSfNativeBinTrigMem at hm0; framecalc using hm0, fun m3 hm3 => ?_⟩
  have hm3' : (Eq mOk ⋆ Eq mBad ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 0#64 nb6 ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F) m3 := by
    unfold lkSfNativeBinTrigMem; framecalc using hm3
  obtain ⟨Rwg, hmwg⟩ := hGet0 hctW (by fperm hm3' : (Eq mOk ⋆ _) m3)
  refine ⟨wN, Rwg, hmwg, ?_⟩
  rcases plug_liveNat_roOrBadMpz hRo hBad hwL with hwRo | ⟨hdw, mAw, mSw, mDw, RwBad, hnw, hew, htw,
    hsw, hmwBad⟩
  · refine Or.inl (Or.inr (Or.inr ⟨mOk, nw, 0#64, _, hwRo,
      by unfold lkSfNativeBinTrigMem at hm3'; framecalc using hm3', fun hnwLt m5 hm5 => ?_,
      fun _ => by
        dsimp only; rw [ite_eq_left rfl]
        exact hFail nb0 nb1 nb2 nb3 nb4 0#64 nb6 m3 (hBack _ _ _ _ _ _ _ _ hm3')⟩))
    dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    have hm5' : (Eq mOk ⋆ Eq mBad ⋆
        lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 (BitVec.ofNat 64 nw) nb6 ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F) m5 := by
      unfold lkSfNativeBinTrigMem; framecalc using hm5
    obtain ⟨mT, mR, huT, hdT, ⟨_, entries, hEntL, hEntOk, hmT⟩, hmR⟩ := sep_iff.mp (by fperm hm5' :
      (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ _) m5)
    rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEntL)
    obtain ⟨_, hMaxW, _, _, _, _⟩ := hEntOk 0 (by decide) (by simp)
    have hMaxRo : ∃ Rmw, (cell64 (tbl + 0#64 * 40#64 + 24#64) ent.maxWork ⋆ Rmw)
        (roLoadMem ro.mem m5) := by
      have h0 := sep_iff.mpr ⟨mT, mR, huT, hdT, hmT, hmR⟩
      unfold lkSfNativeBinTableMem lkSfNativeBinEntryMem at h0
      simp only [List.map_cons, List.map_nil] at h0
      have h1 := rb_sep_to_roLoadMem (roMem := ro.mem) (by fperm h0 :
        (cell64 (tbl + 24#64) ent.maxWork ⋆ _) m5)
      simpa [BitVec.add_zero] using h1
    obtain ⟨Rmw, hmMw⟩ := hMaxRo
    refine ⟨BitVec.ofNat 64 nw, ent.maxWork, _, Rmw,
      by unfold lkSfNativeBinTrigMem at hm5'; framecalc using hm5', hmMw, ?_⟩
    by_cases hmw : ent.maxWork.ult (BitVec.ofNat 64 nw) = true
    · rw [ite_eq_left hmw]; exact hFail _ _ _ _ _ _ _ m5 (hBack _ _ _ _ _ _ _ _ hm5')
    rw [ite_eq_right hmw]
    have hwcLe : nw ≤ bvSolveVerifiedBin.maxWorkCap := by
      simp only [List.getElem_cons_zero] at hMaxW
      rw [hMaxW] at hmw; simp only [BitVec.ult, decide_eq_true_eq] at hmw
      have hnwTn : (BitVec.ofNat 64 nw).toNat = nw := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwLt]
      rw [hnwTn] at hmw
      have hmc : (BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap).toNat ≤
          bvSolveVerifiedBin.maxWorkCap := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
      omega
    rcases plug_liveNat_roOrBadMpz hRo hBad hb0L with hb0Ro |
        ⟨hd0, mA0, mS0, mD0, R0Bad, hn0, he0, ht0, hs0, hm0Bad⟩
    · refine Or.inl ⟨mOk, n0, nb3, _, hb0Ro,
        by unfold lkSfNativeBinTrigMem at hm5'; framecalc using hm5',
        fun l0 m6 hsz0 hl0Max hm6 => ?_,
        fun v' m6 hm6 => by
          dsimp only; rw [ite_eq_left rfl]
          exact hFail nb0 nb1 nb2 v' nb4 (BitVec.ofNat 64 nw) nb6 m6 (hBack _ _ _ _ _ _ _ _
            (by unfold lkSfNativeBinTrigMem; framecalc using hm6))⟩
      dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      rcases plug_liveNat_roOrBadMpz hRo hBad hb1L with hb1Ro |
          ⟨hd1, mA1, mS1, mD1, R1Bad, hn1, he1, ht1, hs1, hm1Bad⟩
      · refine Or.inl ⟨mOk, n1, nb4, _, hb1Ro, by framecalc using hm6,
          fun l1 m7 hsz1 hl1Max hm7 => ?_,
          fun v' m7 hm7 => by
            dsimp only; rw [ite_eq_left rfl]
            exact hFail nb0 nb1 nb2 (BitVec.ofNat 64 l0) v' (BitVec.ofNat 64 nw) nb6 m7
              (hBack _ _ _ _ _ _ _ _ (by unfold lkSfNativeBinTrigMem; framecalc using hm7))⟩
        dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        have hm7' : (Eq mOk ⋆ Eq mBad ⋆
            lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 (BitVec.ofNat 64 l0)
              (BitVec.ofNat 64 l1) (BitVec.ofNat 64 nw) nb6 ⋆
            SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F) m7 := by
          unfold lkSfNativeBinTrigMem; framecalc using hm7
        refine ⟨BitVec.ofNat 64 l0, BitVec.ofNat 64 l1, BitVec.ofNat 64 nw, _,
          by unfold lkSfNativeBinTrigMem at hm7'; framecalc using hm7', ?_⟩
        let cap64 : BitVec 64 := 0x1000000000#64
        by_cases hov : cap64.ult (BitVec.ofNat 64 l0) = true ∨
            (cap64 - BitVec.ofNat 64 l0).ult (BitVec.ofNat 64 l1) = true ∨
            (cap64 - BitVec.ofNat 64 l0 - BitVec.ofNat 64 l1).ult (BitVec.ofNat 64 nw) = true
        · rw [ite_eq_left hov]; exact hFail _ _ _ _ _ _ _ m7 (hBack _ _ _ _ _ _ _ _ hm7')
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
        obtain ⟨_, hprNe, hprEv, _, _, _, _, _⟩ := ksr_expr_hdr hRo haHwpL
        refine ksr_isPtr_true hprNe hprEv ?_
        rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        have hm7Back := hBack _ _ _ _ _ _ _ _ hm7'
        refine ksr_roExprIsGround hRo haHwpL (by fperm hm7') ?_; dsimp only
        by_cases hgp : (if exprDataIsGround aHwpE.data then 1#32 else 0#32) = 0#32
        · rw [ite_eq_left hgp]; exact hFail _ _ _ _ _ _ _ m7 hm7Back
        rw [ite_eq_right hgp]
        have hGrHwp : lkDataIsGround aHwpE.data = true := by
          change exprDataIsGround aHwpE.data = true
          cases hge : exprDataIsGround aHwpE.data
          · rw [hge] at hgp; exact absurd rfl hgp
          · rfl
        refine ⟨nb0, nb1, nb2, nb6, _, by unfold lkSfNativeBinTrigMem at hm7'; framecalc using hm7',
          fun m10 hm10 => ?_⟩
        obtain ⟨_, h0Enc, h0Len⟩ := sizedBytesLen?_iff_native.mp hsz0
        obtain ⟨_, h1Enc, h1Len⟩ := sizedBytesLen?_iff_native.mp hsz1
        let ba0 : ByteArray := ByteArray.mk (LeanQbe.T.Native.decodeBytes n0).toArray
        let ba1 : ByteArray := ByteArray.mk (LeanQbe.T.Native.decodeBytes n1).toArray
        have hb0Sz : ba0.size = l0 := by
          dsimp only [ba0, ByteArray.size]
          rw [List.size_toArray, LeanQbe.T.Native.decodeBytes_length, h0Len]
        have hb1Sz : ba1.size = l1 := by
          dsimp only [ba1, ByteArray.size]
          rw [List.size_toArray, LeanQbe.T.Native.decodeBytes_length, h1Len]
        have hb0Enc : encodeBytesU8 ba0.data.toList = n0 := by
          have heq : encodeBytesU8 (LeanQbe.T.Native.decodeBytes n0) =
              LeanQbe.T.Native.encodeBytes (LeanQbe.T.Native.decodeBytes n0) := by
            simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]
          simpa [ba0, heq] using LeanQbe.T.Native.encodeBytes_decodeBytes h0Enc
        have hb1Enc : encodeBytesU8 ba1.data.toList = n1 := by
          have heq : encodeBytesU8 (LeanQbe.T.Native.decodeBytes n1) =
              LeanQbe.T.Native.encodeBytes (LeanQbe.T.Native.decodeBytes n1) := by
            simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]
          simpa [ba1, heq] using LeanQbe.T.Native.encodeBytes_decodeBytes h1Enc
        refine hOk b0N b1N ba0 ba1 m10 (by omega) hwcLe hb0L hb1L
          (TwoZoneReach.step hRb0L (Or.inl ⟨_, _, _, hctB0, by simp⟩))
          (TwoZoneReach.step hRb1L (Or.inl ⟨_, _, _, hctB1, by simp⟩)) hb0Enc hb1Enc hGrHwp ?_
        rw [hb0Sz, hb1Sz]
        exact hBack _ _ _ _ _ _ _ _ (by unfold lkSfNativeBinTrigMem; framecalc using hm10)
      · have hm6Bad : ∃ R, (lkMpzCell b1N hd1 mA1 mS1 mD1 ⋆ R) m6 := by
          have h1 := sep_mono (P := Eq mBad) (P' := lkMpzCell b1N hd1 mA1 mS1 mD1 ⋆ R1Bad)
            (fun _ hx => hx ▸ hm1Bad) (by fperm hm6 : (Eq mBad ⋆ _) m6)
          exact ⟨_, by fperm h1⟩
        obtain ⟨R6Bad, hm6Bad⟩ := hm6Bad
        refine Or.inr ⟨hd1, mA1, mS1, mD1, R6Bad, hn1, he1, hm6Bad, ht1, hs1, ?_⟩
        dsimp only; rw [ite_eq_left rfl]
        exact hFail nb0 nb1 nb2 (BitVec.ofNat 64 l0) nb4 (BitVec.ofNat 64 nw) nb6 m6
          (hBack _ _ _ _ _ _ _ _ (by unfold lkSfNativeBinTrigMem; framecalc using hm6))
    · have hm5Bad : ∃ R, (lkMpzCell b0N hd0 mA0 mS0 mD0 ⋆ R) m5 := by
        have h1 := sep_mono (P := Eq mBad) (P' := lkMpzCell b0N hd0 mA0 mS0 mD0 ⋆ R0Bad)
          (fun _ hx => hx ▸ hm0Bad) (by fperm hm5' : (Eq mBad ⋆ _) m5)
        exact ⟨_, by fperm h1⟩
      obtain ⟨R5Bad, hm5Bad⟩ := hm5Bad
      refine Or.inr ⟨hd0, mA0, mS0, mD0, R5Bad, hn0, he0, hm5Bad, ht0, hs0, ?_⟩
      dsimp only; rw [ite_eq_left rfl]
      exact hFail nb0 nb1 nb2 nb3 nb4 (BitVec.ofNat 64 nw) nb6 m5 (hBack _ _ _ _ _ _ _ _ hm5')
  · have hm3Bad : ∃ R, (lkMpzCell wN hdw mAw mSw mDw ⋆ R) m3 := by
      have h1 := sep_mono (P := Eq mBad) (P' := lkMpzCell wN hdw mAw mSw mDw ⋆ RwBad)
        (fun _ hx => hx ▸ hmwBad) (by fperm hm3' : (Eq mBad ⋆ _) m3)
      exact ⟨_, by fperm h1⟩
    obtain ⟨R3Bad, hm3Bad⟩ := hm3Bad
    refine Or.inr ⟨hdw, mAw, mSw, mDw, R3Bad, hnw, hew, hm3Bad, htw, hsw, ?_⟩
    dsimp only; rw [ite_eq_left rfl]
    exact hFail nb0 nb1 nb2 nb3 nb4 0#64 nb6 m3 (hBack _ _ _ _ _ _ _ _ hm3')

private theorem ksr_recArgs_ro_sound (ro : RoState)
    {rt tbl nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 aHwpP aWP aB1P aB0P : BitVec 64}
    {aHwpE aWE aB1E aB0E : LkExpr} {H : LkHeapMap} {ext : AllocMap}
    {S : BitVec 64 → Prop} {mOk mBad m : Mem 64} {F Fz : Mem 64 → Prop} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (haHwpL : LiveExprIn H aHwpP aHwpE) (haWL : LiveExprIn H aWP aWE)
    (haB1L : LiveExprIn H aB1P aB1E) (haB0L : LiveExprIn H aB0P aB0E)
    (hRaB1 : HeapReach H S aB1P) (hRaB0 : HeapReach H S aB0P)
    (hBack : ∀ a0 a1 a2 a3 a4 a5 a6 m',
      (Eq mOk ⋆ Eq mBad ⋆ lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
        lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆ F) m')
    (hm0 : (Eq mOk ⋆ Eq mBad ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F) m)
    (hFail : ∀ w0 w1 w2 w3 w4 w5 w6 m',
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆ F) m' → Q (0#32, ()) m')
    (hOk : ∀ (b0N b1N : BitVec 64) (b0 b1 : ByteArray) (workCap n0 n1 : Nat) (m' : Mem 64),
      aB0E = lkV2BaMkApp (.lit (.natVal n0)) →
      aB1E = lkV2BaMkApp (.lit (.natVal n1)) →
      aWE = .lit (.natVal workCap) →
      b0.size + b1.size + workCap ≤ qbe3MaxBytes → workCap ≤ bvSolveVerifiedBin.maxWorkCap →
      LiveNatIn H b0N n0 → LiveNatIn H b1N n1 → HeapReach H S b0N → HeapReach H S b1N →
      encodeBytesU8 b0.data.toList = n0 → encodeBytesU8 b1.data.toList = n1 →
      lkDataIsGround aHwpE.data = true →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
        lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
          (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆ F) m' →
      Q (1#32, ()) m') :
    lkSfV2Nb5RecArgsSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec lkRoCtorGetSpec
      (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
      lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
      tbl nbTrig 0#64 aHwpP aWP aB1P aB0P m Q := by
  unfold lkSfV2Nb5RecArgsSpec; dsimp only [lkCps]
  have hm := hBack _ _ _ _ _ _ _ _ hm0
  have hLift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mOk) → ∃ R', (P ⋆ R') m := fun {P} ⟨R, hp⟩ =>
    ⟨R ⋆ (Eq mBad ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F), by
      have h1 := sep_mono (P := Eq mOk) (P' := P ⋆ R) (fun _ hx =>
        hx ▸ hp) (by fperm hm0 : (Eq mOk ⋆ _) m)
      fperm h1⟩
  have hA0 : ∀ p : BitVec 64, p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 8#64 := fun p => by change p + 8#64 + 0#64 = p + 8#64; bv_omega
  have hA1 : ∀ p : BitVec 64, p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 16#64 := fun p => by change p + 8#64 + 8#64 = p + 16#64; bv_omega
  have hCtor2 : ∀ {p f x : BitVec 64} {tag : Nat} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag [f, x] sc →
      (∃ R, (cell64 (p + 8#64) f ⋆ R) m) ∧ (∃ R, (cell64 (p + 16#64) x ⋆ R) m) := fun hct => by
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hct)
    constructor
    · refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma
      exact ⟨_, by fperm hma⟩
    · refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
      rw [show (8#64 : BitVec 64) + 8 = 16#64 from rfl] at hma; exact ⟨_, by fperm hma⟩
  have hCtor1 : ∀ {p x : BitVec 64} {tag : Nat} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag [x] sc →
      ∃ R, (cell64 (p + 8#64) x ⋆ R) m := fun hct => by
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hct)
    refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
  have hLitTag : ∀ {p : BitVec 64} {l : LkLiteral}, LiveLitIn H p l →
      ∃ hdr, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
        hdrTag hdr = (match l with | .natVal _ => 0#32 | .strVal _ => 1#32) ∧
        ∃ R, (cell64 p hdr ⋆ R) m := fun {p} {l} hl => by
    cases l with
    | natVal _ =>
      rcases hl with ⟨_, hct, _⟩
      obtain ⟨hdr, hne, hev, ht, _, hch, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hct)
      obtain ⟨R, hmh⟩ := hLift hch; exact ⟨hdr, hne, hev, ht, R, hmh⟩
    | strVal _ =>
      rcases hl with ⟨_, hct, _⟩
      obtain ⟨hdr, hne, hev, ht, _, hch, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hct)
      obtain ⟨R, hmh⟩ := hLift hch; exact ⟨hdr, hne, hev, ht, R, hmh⟩
  dsimp only [lkCps, lkRoIsPtrSpec]
  obtain ⟨hdrB0, hneB0, hevB0, htB0, _, _, hchB0, _⟩ := ksr_expr_hdr hRo haB0L
  rw [show (aB0P != 0#64 && (aB0P &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hneB0, hevB0],
    ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  obtain ⟨RB0, hmB0⟩ := hLift hchB0
  refine Or.inr (Or.inr ⟨hdrB0, RB0, hneB0, hevB0, hmB0, ?_⟩); dsimp only
  cases aB0E with
  | app b0FnE b0LeE =>
    dsimp only [ksr_exprTag] at htB0
    rw [htB0, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
    obtain ⟨hdrB1, hneB1, hevB1, htB1, _, _, hchB1, _⟩ := ksr_expr_hdr hRo haB1L
    rw [show (aB1P != 0#64 && (aB1P &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hneB1, hevB1],
      ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    obtain ⟨RB1, hmB1⟩ := hLift hchB1
    refine Or.inr (Or.inr ⟨hdrB1, RB1, hneB1, hevB1, hmB1, ?_⟩); dsimp only
    cases aB1E with
    | app b1FnE b1LeE =>
      dsimp only [ksr_exprTag] at htB1
      rw [htB1, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
      obtain ⟨hdrW, hneW, hevW, htW, _, _, hchW, _⟩ := ksr_expr_hdr hRo haWL
      rw [show (aWP != 0#64 && (aWP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hneW, hevW],
        ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      obtain ⟨RW, hmW⟩ := hLift hchW
      refine Or.inr (Or.inr ⟨hdrW, RW, hneW, hevW, hmW, ?_⟩); dsimp only
      cases aWE with
      | lit wLit =>
        dsimp only [ksr_exprTag] at htW
        rw [htW, ite_eq_right (by decide : ¬ (9#32 : BitVec 32) ≠ 9#32)]
        rcases haB0L with ⟨b0FnP, b0LeP, hctB0, hb0FnL, hb0LeL⟩
        rcases haB1L with ⟨b1FnP, b1LeP, hctB1, hb1FnL, hb1LeL⟩
        rcases haWL with ⟨wLP, hctW, hwLL⟩
        obtain ⟨⟨Rf0, hmf0⟩, ⟨Rl0, hml0⟩⟩ := hCtor2 hctB0
        obtain ⟨⟨Rf1, hmf1⟩, ⟨Rl1, hml1⟩⟩ := hCtor2 hctB1
        obtain ⟨Rwl, hmwl⟩ := hCtor1 hctW
        refine ⟨b0FnP, Rf0, by rw [hA0]; exact hmf0, b1FnP, Rf1, by rw [hA0]; exact hmf1, ?_⟩
        obtain ⟨hdrF0, hneF0, hevF0, htF0, _, _, hcF0, _⟩ := ksr_expr_hdr hRo hb0FnL
        rw [show (b0FnP != 0#64 && (b0FnP &&& 1#64) == 0#64) = true by
            simp [bne_iff_ne.mpr hneF0, hevF0],
          ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨RF0, hmF0⟩ := hLift hcF0
        refine Or.inr (Or.inr ⟨hdrF0, RF0, hneF0, hevF0, hmF0, ?_⟩); dsimp only
        cases b0FnE with
        | const nm0 us0 =>
          dsimp only [ksr_exprTag] at htF0
          rw [htF0, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
          rcases hb0FnL with ⟨nm0P, us0P, hctF0, hnm0L, hus0L⟩
          obtain ⟨⟨Rnm0, hmnm0⟩, ⟨Rus0, hmus0⟩⟩ := hCtor2 hctF0
          refine ⟨us0P, Rus0, by rw [hA1]; exact hmus0, ?_⟩; dsimp only
          by_cases hu0 : us0P ≠ 1#64; · rw [ite_eq_left hu0]; exact hFail _ _ _ _ _ _ _ m hm
          rw [ite_eq_right hu0]
          have hus0Nil : us0 = [] := ksr_liveLevels_one_nil (Classical.not_not.mp hu0 ▸ hus0L.1)
          subst hus0Nil
          refine ⟨nm0P, Rnm0, by rw [hA0]; exact hmnm0, ?_⟩
          refine ksr_isBaMkName_ro_sound ro hRo hnm0L (by fperm hm0) fun ok0 hok0 => ?_
          rcases hok0 with rfl | ⟨rfl, rfl⟩
          · rw [ite_eq_left rfl]; exact hFail _ _ _ _ _ _ _ m hm
          rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
          obtain ⟨hdrF1, hneF1, hevF1, htF1, _, _, hcF1, _⟩ := ksr_expr_hdr hRo hb1FnL
          rw [show (b1FnP != 0#64 && (b1FnP &&& 1#64) == 0#64) = true by
              simp [bne_iff_ne.mpr hneF1, hevF1],
            ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
          obtain ⟨RF1, hmF1⟩ := hLift hcF1
          refine Or.inr (Or.inr ⟨hdrF1, RF1, hneF1, hevF1, hmF1, ?_⟩); dsimp only
          cases b1FnE with
          | const nm1 us1 =>
            dsimp only [ksr_exprTag] at htF1
            rw [htF1, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
            rcases hb1FnL with ⟨nm1P, us1P, hctF1, hnm1L, hus1L⟩
            obtain ⟨⟨Rnm1, hmnm1⟩, ⟨Rus1, hmus1⟩⟩ := hCtor2 hctF1
            refine ⟨us1P, Rus1, by rw [hA1]; exact hmus1, ?_⟩; dsimp only
            by_cases hu1 : us1P ≠ 1#64; · rw [ite_eq_left hu1]; exact hFail _ _ _ _ _ _ _ m hm
            rw [ite_eq_right hu1]
            have hus1Nil : us1 = [] := ksr_liveLevels_one_nil (Classical.not_not.mp hu1 ▸ hus1L.1)
            subst hus1Nil
            refine ⟨nm1P, Rnm1, by rw [hA0]; exact hmnm1, ?_⟩
            refine ksr_isBaMkName_ro_sound ro hRo hnm1L (by fperm hm0) fun ok1 hok1 => ?_
            rcases hok1 with rfl | ⟨rfl, rfl⟩
            · rw [ite_eq_left rfl]; exact hFail _ _ _ _ _ _ _ m hm
            rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
            refine ⟨b0LeP, Rl0, by rw [hA1]; exact hml0, b1LeP, Rl1, by rw [hA1]; exact hml1, ?_⟩
            obtain ⟨hdrL0, hneL0, hevL0, htL0, _, _, hcL0, _⟩ := ksr_expr_hdr hRo hb0LeL
            rw [show (b0LeP != 0#64 && (b0LeP &&& 1#64) == 0#64) = true by
                simp [bne_iff_ne.mpr hneL0, hevL0],
              ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
            obtain ⟨RL0, hmL0⟩ := hLift hcL0
            refine Or.inr (Or.inr ⟨hdrL0, RL0, hneL0, hevL0, hmL0, ?_⟩); dsimp only
            cases b0LeE with
            | lit b0Lit =>
              dsimp only [ksr_exprTag] at htL0
              rw [htL0, ite_eq_right (by decide : ¬ (9#32 : BitVec 32) ≠ 9#32)]
              obtain ⟨hdrL1, hneL1, hevL1, htL1, _, _, hcL1, _⟩ := ksr_expr_hdr hRo hb1LeL
              rw [show (b1LeP != 0#64 && (b1LeP &&& 1#64) == 0#64) = true by
                  simp [bne_iff_ne.mpr hneL1, hevL1],
                ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
              obtain ⟨RL1, hmL1⟩ := hLift hcL1
              refine Or.inr (Or.inr ⟨hdrL1, RL1, hneL1, hevL1, hmL1, ?_⟩); dsimp only
              cases b1LeE with
              | lit b1Lit =>
                dsimp only [ksr_exprTag] at htL1
                rw [htL1, ite_eq_right (by decide : ¬ (9#32 : BitVec 32) ≠ 9#32)]
                rcases hb0LeL with ⟨b0LP, hctL0, hb0LL⟩
                rcases hb1LeL with ⟨b1LP, hctL1, hb1LL⟩
                obtain ⟨Rb0l, hmb0l⟩ := hCtor1 hctL0
                obtain ⟨Rb1l, hmb1l⟩ := hCtor1 hctL1
                refine ⟨b0LP, Rb0l, by rw [hA0]; exact hmb0l, b1LP, Rb1l, by rw [hA0]; exact hmb1l,
                  wLP, Rwl, by rw [hA0]; exact hmwl, ?_⟩
                obtain ⟨hd0, hn0, he0, ht0, R0, hm0L⟩ := hLitTag hb0LL
                refine Or.inr (Or.inr ⟨hd0, R0, hn0, he0, hm0L, ?_⟩); dsimp only
                cases b0Lit with
                | strVal _ =>
                  dsimp only at ht0; rw [ht0, ite_eq_left (by decide)]
                  exact hFail _ _ _ _ _ _ _ m hm
                | natVal n0 =>
                  dsimp only at ht0
                  rw [ht0, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
                  obtain ⟨hd1, hn1, he1, ht1, R1, hm1L⟩ := hLitTag hb1LL
                  refine Or.inr (Or.inr ⟨hd1, R1, hn1, he1, hm1L, ?_⟩); dsimp only
                  cases b1Lit with
                  | strVal _ =>
                    dsimp only at ht1; rw [ht1, ite_eq_left (by decide)]
                    exact hFail _ _ _ _ _ _ _ m hm
                  | natVal n1 =>
                    dsimp only at ht1
                    rw [ht1, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
                    obtain ⟨hdw, hnw, hew, htw, Rw, hmwL⟩ := hLitTag hwLL
                    refine Or.inr (Or.inr ⟨hdw, Rw, hnw, hew, hmwL, ?_⟩); dsimp only
                    cases wLit with
                    | strVal _ =>
                      dsimp only at htw; rw [htw, ite_eq_left (by decide)]
                      exact hFail _ _ _ _ _ _ _ m hm
                    | natVal nw =>
                      dsimp only at htw
                      rw [htw, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
                      have hRb0L : HeapReach H S b0LP :=
                        TwoZoneReach.step (TwoZoneReach.step hRaB0 (Or.inl ⟨_, _, _,
                          hctB0, by simp⟩))
                          (Or.inl ⟨_, _, _, hctL0, by simp⟩)
                      have hRb1L : HeapReach H S b1LP :=
                        TwoZoneReach.step (TwoZoneReach.step hRaB1 (Or.inl ⟨_, _, _,
                          hctB1, by simp⟩))
                          (Or.inl ⟨_, _, _, hctL1, by simp⟩)
                      exact ksr_recTail_ro_sound ro hRo hBad haHwpL hb0LL hb1LL hwLL hRb0L hRb1L
                        hBack hm0 hFail fun b0N b1N b0 b1 m' h1 h2 h3 h4 h5 h6 h7 h8 h9 hm' =>
                          hOk b0N b1N b0 b1 nw n0 n1 m' rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 hm'
              | _ => rw [htL1,
                  ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
            | _ => rw [htL0,
                ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
          | _ => rw [htF1,
              ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
        | _ => rw [htF0,
            ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
      | _ => rw [htW,
          ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
    | _ => rw [htB1,
        ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
  | _ => rw [htB0,
      ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm

private theorem ksr_pinEntriesAt_of_univPinArray {pins : BitVec 64} {pes : List PinEntryTuple}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (univPinArrayMem pins pes ⋆ F) m) :
    lkSfPinEntriesAt pins 0 (pes.map fun e => (e.1, e.2.1, e.2.2.1)) m := by
  have go : ∀ (idx : Nat) (ps : List PinEntryTuple) (F0 : Mem 64 → Prop),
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
  exact go 0 pes F (by rwa [show BitVec.ofNat 64 (0 * 32) = 0#64 from rfl, BitVec.add_zero])

private theorem ksr_pinEntriesAt_get {pins : BitVec 64} {m : Mem 64} :
    ∀ {idx : Nat} {ps : List (BitVec 64 × BitVec 64 × BitVec 32)} {k : Nat} (hk : k < ps.length),
      lkSfPinEntriesAt pins idx ps m →
      ∃ R, (cell64 (pins + BitVec.ofNat 64 ((idx + k) * 32)) (ps[k]'hk).1 ⋆
            cell64 (pins + BitVec.ofNat 64 ((idx + k) * 32) + 8#64) (ps[k]'hk).2.1 ⋆
            cell (t := i32) (pins + BitVec.ofNat 64 ((idx + k) * 32) + 16#64) (ps[k]'hk).2.2 ⋆
            R) m
  | _, [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | idx, _ :: _, 0, _, h => by simpa [Nat.add_zero] using h.1
  | idx, _ :: rest, k + 1, hk, h => by
    have h1 := ksr_pinEntriesAt_get (idx := idx + 1) (ps := rest) (k := k) (by simpa using hk) h.2
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1

public section

/-- **Compiled `lk_sf_v2_accel_cb` Tier-1 & Tier-3 Unconditional Zero-Mutation Miss
(`lk_sf_v2_accel_cb_kissat_tier13_null_miss`):**
on real `mv_kissat` / `mv_kissat_cic` layout (`sbaH = 0#64` in `nbCtx` and `pm = 0#64` in `mctx`):
- Tier 1 (`lk_sf_v2_native_bin_cb`) unconditionally zero-mutation misses (`0#64`) — **ZERO
  `hpin4`, ZERO `hfaith4`**!
- Tier 3 (`lk_sf_v2_mode_v_cb`) unconditionally zero-mutation misses (`0#64`) — **ZERO `hJitExec`,
  ZERO `V2ModeVJitExecSound`, ZERO `hFMv`**! -/
theorem lk_sf_v2_accel_cb_kissat_tier13_null_miss (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_nb4 : Spec [i64, i64, i64, i64] [i64]} {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mv : Spec [i64, i64, i64, i64] [i64]}
    (h4M : SpecMono S_nb4) (h5M : SpecMono S_nb5) (hMvM : SpecMono S_mv)
    (hNb4 : Γ.Has "lk_sf_v2_native_bin_cb" S_nb4)
    (hNb5 : Γ.Has "lk_sf_v2_native_bin5_cb" S_nb5)
    (hMv : Γ.Has "lk_sf_v2_mode_v_cb" S_mv)
    (h4Null : ∀ {rt wctx e nbCtx env upEnv tcSt pins nPins tbl nEnt trBuf singH zbaH u64H
        mrd fl rsv : BitVec 64} {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m →
      (lkSfNativeBinCtxMem nbCtx tcSt pins nPins tbl nEnt trBuf singH 0#64 zbaH u64H
        mrd fl rsv ⋆ Rm) m →
      Q (0#64, ()) m → S_nb4 (rt, wctx, e, nbCtx, ()) m Q (fun _ _ _ _ => False))
    (hMvNull : ∀ {rt wctx e mctx env upEnv tcSt hCfg trBuf resOk csW cs jitFn o1 o2 mrd fl rsv :
        BitVec 64} {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m →
      (lkSfModeVCtxMem mctx tcSt hCfg trBuf resOk 0#64 csW cs jitFn o1 o2 mrd fl rsv ⋆ Rm) m →
      Q (0#64, ()) m → S_mv (rt, wctx, e, mctx, ()) m Q (fun _ _ _ _ => False))
    {rt wctx e actx mctx nbCtx tcSt hkCfg mvTrig nbTrig envP
      rsl ev pins np tbl singH csH pExec
      u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (hactx0 : actx ≠ 0#64) (he0 : e ≠ 0#64)
    (hmctx0 : mctx ≠ 0#64) (hnbCtx0 : nbCtx ≠ 0#64) (hhk0 : hkCfg ≠ 0#64) (henv0 : envP ≠ 0#64)
    (hm0 : ∃ R0, (lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ cell (t := i32) (wctx + 64#64) 0#32 ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH 0#64 0#64 0#64
        nbMrd nbFl nbRsv ⋆ R0) m)
    (hNb5Run : lkCps S_nb5 (rt, wctx, e, nbCtx, ev, ()) (fun (res5, ()) m2 =>
      ∃ (werr2 : BitVec 32) (Rw2 : Mem 64 → Prop),
        (cell (t := i32) (wctx + 64#64) werr2 ⋆ Rw2) m2 ∧
        if res5 ≠ 0#64 ∨ werr2 ≠ 0#32 then Q (res5, ()) m2
        else
          (∃ (u8' u9' u10' u11' u12' : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 actx mctx ⋆ cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆
             lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec
               u8' u9' u10' u11' u12' ⋆ R2) m2) ∧ Q (0#64, ()) m2) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_accel_cb.body (rt, wctx, e, actx, ()) m Q X := by
  refine lk_sf_v2_accel_cb_wp ro Γ Ψ h4M h5M hMvM hNb4 hNb5 hMv _ m Q X ?_
  dsimp only [lkSfV2AccelCbSpec]
  rw [ite_eq_right (by rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h
                       exact hactx0 h; exact he0 h)]
  obtain ⟨R0, hmC⟩ := hm0
  refine ⟨mctx, nbCtx, _, by fperm hmC, ?_⟩
  rw [ite_eq_right hnbCtx0]
  refine h4Null (env := envP) (upEnv := 0#64) (by rw [ite_eq_right henv0]; fperm hmC)
    (by fperm hmC) ?_
  refine ⟨0#32, _, by fperm hmC, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
  refine ⟨mctx, _, by unfold lkSfV2AccelCtxMem at hmC; fperm hmC, ?_⟩
  rw [ite_eq_right hmctx0]
  refine ⟨hkCfg, _, by unfold lkSfModeVCtxMem at hmC; fperm hmC, ?_⟩
  rw [ite_eq_right hhk0]
  refine ⟨nbCtx, ev, _, _, by unfold lkSfV2AccelCtxMem at hmC; fperm hmC,
    by unfold lkSfHookCfgMem at hmC; fperm hmC, ?_⟩
  refine lkCps_mono h5M hNb5Run fun ⟨res5, ⟨⟩⟩ m2 ⟨werr2, Rw2, hmW2, h2⟩ => ?_
  dsimp only at h2 ⊢
  refine ⟨werr2, Rw2, hmW2, ?_⟩
  by_cases h2d : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left h2d] at h2 ⊢; exact h2
  · rw [ite_eq_right h2d] at h2 ⊢
    obtain ⟨⟨u8', u9', u10', u11', u12', R2, hm2⟩, hQ0⟩ := h2
    refine ⟨mctx, _, by fperm hm2, ?_⟩
    rw [ite_eq_right hmctx0]
    exact hMvNull (env := envP) (upEnv := 0#64) (by rw [ite_eq_right henv0]; fperm hm2)
      (by fperm hm2) hQ0

/-- **Semantic Tier-2 5-Arg Recognizer Soundness (`v2Kissat_nb5Recognize_sound`):**
whenever compiled `lk_sf_v2_nb5_recognize` returns `1#32` on `e` (denoting `eE`), proves:
1. Exact trigger shape `eE = lkMkAppSpine (.const evNm []) [.lit (.strVal symBs),
   lkV2BaMkApp (.lit (.natVal n0)), lkV2BaMkApp (.lit (.natVal n1)), .lit (.natVal workCap),
   aHwpE]`,
2. Exact symbol match `V2SymMatchesBin symBs bvSolveVerifiedBin`,
3. Exact length-sentineled `ByteArray` encodings, `qbe3MaxBytes` fit, and groundness! -/
theorem v2Kissat_nb5Recognize_sound {M : Nat} (ro : RoState)
    {rt e ev tbl nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 : BitVec 64}
    {eE : LkExpr} {evNm : LkName} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {S : BitVec 64 → Prop} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hev0 : ev ≠ 0#64) (hSt : LkAlgHeapInvLe M H R)
    (heL : LiveExprIn H e eE) (hRE : HeapReach H S e)
    (hEvL : LiveNameIn H ev evNm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
           lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆ F) m)
    (hFail : ∀ w0 w1 w2 w3 w4 w5 w6 m',
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆ F) m' → Q (0#32, ()) m')
    (hOk : ∀ (e1P e2P e3P e4P aSymP aWP aHwpP b0N b1N : BitVec 64)
        (symBs : List UInt8) (b0 b1 : ByteArray) (workCap n0 n1 : Nat)
        (aHwpE : LkExpr) (m' : Mem 64),
      V2SymMatchesBin symBs bvSolveVerifiedBin →
      eE = lkMkAppSpine (.const evNm [])
        [.lit (.strVal symBs), lkV2BaMkApp (.lit (.natVal n0)),
         lkV2BaMkApp (.lit (.natVal n1)), .lit (.natVal workCap), aHwpE] →
      lkDataIsGround eE.data = true → lkDataIsGround aHwpE.data = true →
      b0.size + b1.size + workCap ≤ qbe3MaxBytes → workCap ≤ bvSolveVerifiedBin.maxWorkCap →
      LiveNatIn H b0N n0 → LiveNatIn H b1N n1 → HeapReach H S b0N → HeapReach H S b1N →
      encodeBytesU8 b0.data.toList = n0 → encodeBytesU8 b1.data.toList = n1 →
      LiveExprIn H aSymP (.lit (.strVal symBs)) → HeapReach H S aSymP →
      LiveExprIn H aWP (.lit (.natVal workCap)) → HeapReach H S aWP →
      LiveExprIn H aHwpP aHwpE → HeapReach H S aHwpP →
      LkTwoZoneCtor H LkPersistMap.empty e 5 [e1P, aHwpP] (scalarToBytes i64 eE.data) →
      (∃ s1, LkTwoZoneCtor H LkPersistMap.empty e1P 5 [e2P, aWP] s1) →
      (∃ s2 b1p, LkTwoZoneCtor H LkPersistMap.empty e2P 5 [e3P, b1p] s2) →
      (∃ s3 b0p, LkTwoZoneCtor H LkPersistMap.empty e3P 5 [e4P, b0p] s3) →
      (∃ s4 hd, LkTwoZoneCtor H LkPersistMap.empty e4P 5 [hd, aSymP] s4) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
         (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆ F) m' →
      Q (1#32, ()) m') :
    lkCps (lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
        (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
        (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec)
      (e, ev, tbl, 1#64, nbTrig, ()) Q m := by
  obtain ⟨w, mOk, mBad, hRo, hBad, hmSp, hRepack⟩ :=
    plug_twoZoneExt_split_goodMpz hSt (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
          lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆ F)) m)
  let Fz : Mem 64 → Prop := MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty []
  have hm0 : (Eq mOk ⋆ Eq mBad ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F) m := by
    dsimp only [Fz]; framecalc using hmSp
  have hBack : ∀ a0 a1 a2 a3 a4 a5 a6 m',
      (Eq mOk ⋆ Eq mBad ⋆ lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆ F) m' :=
         fun a0 a1 a2 a3 a4 a5 a6 m' hm' => by
    have h1 := hRepack w.regs (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
        lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
          F) m' (by dsimp only [Fz] at hm'; framecalc using hm')
    framecalc using h1
  have hLift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mOk) → ∃ R', (P ⋆ R') m := fun {P} ⟨R, hp⟩ =>
    ⟨R ⋆ (Eq mBad ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Fz ⋆ F), by
      have h1 := sep_mono (P := Eq mOk) (P' := P ⋆ R) (fun _ hx =>
        hx ▸ hp) (by fperm hm0 : (Eq mOk ⋆ _) m)
      fperm h1⟩
  have hA0 : ∀ p : BitVec 64, p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 8#64 := fun p => by change p + 8#64 + 0#64 = p + 8#64; bv_omega
  have hA1 : ∀ p : BitVec 64, p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 16#64 := fun p => by change p + 8#64 + 8#64 = p + 16#64; bv_omega
  have hCtor2 : ∀ {p f x : BitVec 64} {tag : Nat} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag [f, x] sc →
      (∃ R, (cell64 (p + 8#64) f ⋆ R) m) ∧ (∃ R, (cell64 (p + 16#64) x ⋆ R) m) := fun hct => by
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hct)
    constructor
    · refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma
      exact ⟨_, by fperm hma⟩
    · refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
      rw [show (8#64 : BitVec 64) + 8 = 16#64 from rfl] at hma; exact ⟨_, by fperm hma⟩
  have hCtor1 : ∀ {p x : BitVec 64} {tag : Nat} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag [x] sc →
      ∃ R, (cell64 (p + 8#64) x ⋆ R) m := fun hct => by
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hct)
    refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
  unfold lkSfV2Nb5RecognizeSpec; dsimp only [lkCps]
  rw [ite_eq_right hev0]
  obtain ⟨hdr0, hne0, hev0p, ht0, _, _, hch0, _⟩ := ksr_expr_hdr hRo heL
  refine ksr_isPtr_true hne0 hev0p ?_
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  obtain ⟨Rh0, hmh0⟩ := hLift hch0
  refine Or.inr (Or.inr ⟨hdr0, Rh0, hne0, hev0p, hmh0, ?_⟩); dsimp only
  cases eE with
  | app e1E aHwpE =>
    dsimp only [ksr_exprTag] at ht0
    rw [ht0, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
    refine ksr_roExprIsGround hRo heL (by fperm hm0) ?_; dsimp only
    by_cases hg0 : (if exprDataIsGround (LkExpr.app e1E aHwpE).data then 1#32 else 0#32) = 0#32
    · rw [ite_eq_left hg0]; exact hFail _ _ _ _ _ _ _ m hm
    rw [ite_eq_right hg0]
    have hGrE : lkDataIsGround (LkExpr.app e1E aHwpE).data = true := by
      change exprDataIsGround (LkExpr.app e1E aHwpE).data = true
      cases hge : exprDataIsGround (LkExpr.app e1E aHwpE).data
      · rw [hge] at hg0; exact absurd rfl hg0
      · rfl
    rcases heL with ⟨e1P, aHwpP, hct0, he1L, haHwpL⟩
    obtain ⟨⟨Re1, hme1⟩, ⟨Rhwp, hmhwp⟩⟩ := hCtor2 hct0
    refine ⟨aHwpP, Rhwp, by rw [hA1]; exact hmhwp, e1P, Re1, by rw [hA0]; exact hme1, ?_⟩
    obtain ⟨hdr1, hne1, hev1, ht1, _, _, hch1, _⟩ := ksr_expr_hdr hRo he1L
    refine ksr_isPtr_true hne1 hev1 ?_
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    obtain ⟨Rh1, hmh1⟩ := hLift hch1
    refine Or.inr (Or.inr ⟨hdr1, Rh1, hne1, hev1, hmh1, ?_⟩); dsimp only
    cases e1E with
    | app e2E aWE =>
      dsimp only [ksr_exprTag] at ht1
      rw [ht1, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
      rcases he1L with ⟨e2P, aWP, hct1, he2L, haWL⟩
      obtain ⟨⟨Re2, hme2⟩, ⟨RaW, hmaW⟩⟩ := hCtor2 hct1
      refine ⟨aWP, RaW, by rw [hA1]; exact hmaW, e2P, Re2, by rw [hA0]; exact hme2, ?_⟩
      obtain ⟨hdr2, hne2, hev2, ht2, _, _, hch2, _⟩ := ksr_expr_hdr hRo he2L
      refine ksr_isPtr_true hne2 hev2 ?_
      rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      obtain ⟨Rh2, hmh2⟩ := hLift hch2
      refine Or.inr (Or.inr ⟨hdr2, Rh2, hne2, hev2, hmh2, ?_⟩); dsimp only
      cases e2E with
      | app e3E aB1E =>
        dsimp only [ksr_exprTag] at ht2
        rw [ht2, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
        rcases he2L with ⟨e3P, aB1P, hct2, he3L, haB1L⟩
        obtain ⟨⟨Re3, hme3⟩, ⟨RaB1, hmaB1⟩⟩ := hCtor2 hct2
        refine ⟨aB1P, RaB1, by rw [hA1]; exact hmaB1, e3P, Re3, by rw [hA0]; exact hme3, ?_⟩
        obtain ⟨hdr3, hne3, hev3, ht3, _, _, hch3, _⟩ := ksr_expr_hdr hRo he3L
        refine ksr_isPtr_true hne3 hev3 ?_
        rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rh3, hmh3⟩ := hLift hch3
        refine Or.inr (Or.inr ⟨hdr3, Rh3, hne3, hev3, hmh3, ?_⟩); dsimp only
        cases e3E with
        | app e4E aB0E =>
          dsimp only [ksr_exprTag] at ht3
          rw [ht3, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
          rcases he3L with ⟨e4P, aB0P, hct3, he4L, haB0L⟩
          obtain ⟨⟨Re4, hme4⟩, ⟨RaB0, hmaB0⟩⟩ := hCtor2 hct3
          refine ⟨aB0P, RaB0, by rw [hA1]; exact hmaB0, e4P, Re4, by rw [hA0]; exact hme4, ?_⟩
          obtain ⟨hdr4, hne4, hev4, ht4, _, _, hch4, _⟩ := ksr_expr_hdr hRo he4L
          refine ksr_isPtr_true hne4 hev4 ?_
          rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
          obtain ⟨Rh4, hmh4⟩ := hLift hch4
          refine Or.inr (Or.inr ⟨hdr4, Rh4, hne4, hev4, hmh4, ?_⟩); dsimp only
          cases e4E with
          | app hdE aSymE =>
            dsimp only [ksr_exprTag] at ht4
            rw [ht4, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
            rcases he4L with ⟨hdP, aSymP, hct4, hhdL, haSymL⟩
            obtain ⟨⟨Rhd, hmhd⟩, ⟨RaSym, hmaSym⟩⟩ := hCtor2 hct4
            refine ⟨aSymP, RaSym, by rw [hA1]; exact hmaSym, hdP, Rhd, by rw [hA0]; exact hmhd, ?_⟩
            obtain ⟨hdrH, hneH, hevH, htH, _, _, hchH, _⟩ := ksr_expr_hdr hRo hhdL
            refine ksr_isPtr_true hneH hevH ?_
            rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
            obtain ⟨RhH, hmhH⟩ := hLift hchH
            refine Or.inr (Or.inr ⟨hdrH, RhH, hneH, hevH, hmhH, ?_⟩); dsimp only
            cases hdE with
            | const hnm usH =>
              dsimp only [ksr_exprTag] at htH
              rw [htH, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
              rcases hhdL with ⟨hnmP, usHP, hctH, hhnmL, husHL⟩
              obtain ⟨⟨Rhnm, hmhnm⟩, ⟨RusH, hmusH⟩⟩ := hCtor2 hctH
              refine ⟨usHP, RusH, by rw [hA1]; exact hmusH, ?_⟩; dsimp only
              by_cases huH : usHP ≠ 1#64; · rw [ite_eq_left huH]; exact hFail _ _ _ _ _ _ _ m hm
              rw [ite_eq_right huH]
              have husHNil : usH = [] :=
                ksr_liveLevels_one_nil (Classical.not_not.mp huH ▸ husHL.1)
              subst husHNil
              refine ⟨hnmP, Rhnm, by rw [hA0]; exact hmhnm, ?_⟩
              refine ⟨hnm, evNm,
                plug_liveName_to_upNameAt hRo hBad hSt.2.2.2.2.1 (by fperm hm0) hhnmL,
                plug_liveName_to_upNameAt hRo hBad hSt.2.2.2.2.1 (by fperm hm0) hEvL, ?_⟩
              dsimp only
              by_cases hneEq : (if hnm = evNm then (1#32 : BitVec 32) else 0#32) = 0#32
              · rw [ite_eq_left hneEq]; exact hFail _ _ _ _ _ _ _ m hm
              rw [ite_eq_right hneEq]
              have hnmEq : hnm = evNm := Classical.byContradiction fun hne => by
                rw [ite_eq_right hne] at hneEq; exact hneEq rfl
              subst hnmEq
              obtain ⟨hdrS, hneS, hevS, htS, _, _, hchS, _⟩ := ksr_expr_hdr hRo haSymL
              refine ksr_isPtr_true hneS hevS ?_
              rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
              obtain ⟨RhS, hmhS⟩ := hLift hchS
              refine Or.inr (Or.inr ⟨hdrS, RhS, hneS, hevS, hmhS, ?_⟩); dsimp only
              cases aSymE with
              | lit symLit =>
                dsimp only [ksr_exprTag] at htS
                rw [htS, ite_eq_right (by decide : ¬ (9#32 : BitVec 32) ≠ 9#32)]
                rcases haSymL with ⟨symLP, hctS, hsymLL⟩
                obtain ⟨Rsl, hmsl⟩ := hCtor1 hctS
                refine ⟨symLP, Rsl, by rw [hA0]; exact hmsl, ?_⟩
                cases symLit with
                | natVal _ =>
                  rcases hsymLL with ⟨_, hctSL, _⟩
                  obtain ⟨hdrSL, hneSL, hevSL, htSL, _, hchSL, _, _, _⟩ :=
                    lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hctSL)
                  refine ksr_isPtr_true hneSL hevSL ?_
                  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
                  obtain ⟨RhSL, hmhSL⟩ := hLift hchSL
                  refine Or.inr (Or.inr ⟨hdrSL, RhSL, hneSL, hevSL, hmhSL, ?_⟩); dsimp only
                  rw [htSL, ite_eq_left (by decide)]; exact hFail _ _ _ _ _ _ _ m hm
                | strVal symBs =>
                  rcases hsymLL with ⟨symStrP, hctSL, hsymStrL⟩
                  obtain ⟨hdrSL, hneSL, hevSL, htSL, _, hchSL, _, _, _⟩ :=
                    lkDecodeObjsRo_ctor_ro hRo (ksr_ctor_good hctSL)
                  refine ksr_isPtr_true hneSL hevSL ?_
                  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
                  obtain ⟨RhSL, hmhSL⟩ := hLift hchSL
                  refine Or.inr (Or.inr ⟨hdrSL, RhSL, hneSL, hevSL, hmhSL, ?_⟩); dsimp only
                  rw [htSL, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
                  obtain ⟨Rss, hmss⟩ := hCtor1 hctSL
                  refine ⟨symStrP, Rss, by rw [hA0]; exact hmss, ?_⟩
                  refine ksr_tableFind_ro_sound ro hRo hsymStrL (by fperm hm0) fun idx hidx => ?_
                  rcases hidx with ⟨rfl, hSymMatch⟩ | rfl
                  · rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 1#64) = false)]
                    have hRe1 : HeapReach H S e1P :=
                      TwoZoneReach.step hRE (Or.inl ⟨_, _, _, hct0, by simp⟩)
                    have hRaHwp : HeapReach H S aHwpP :=
                      TwoZoneReach.step hRE (Or.inl ⟨_, _, _, hct0, by simp⟩)
                    have hRe2 : HeapReach H S e2P :=
                      TwoZoneReach.step hRe1 (Or.inl ⟨_, _, _, hct1, by simp⟩)
                    have hRaW : HeapReach H S aWP :=
                      TwoZoneReach.step hRe1 (Or.inl ⟨_, _, _, hct1, by simp⟩)
                    have hRe3 : HeapReach H S e3P :=
                      TwoZoneReach.step hRe2 (Or.inl ⟨_, _, _, hct2, by simp⟩)
                    have hRaB1 : HeapReach H S aB1P :=
                      TwoZoneReach.step hRe2 (Or.inl ⟨_, _, _, hct2, by simp⟩)
                    have hRe4 : HeapReach H S e4P :=
                      TwoZoneReach.step hRe3 (Or.inl ⟨_, _, _, hct3, by simp⟩)
                    have hRaB0 : HeapReach H S aB0P :=
                      TwoZoneReach.step hRe3 (Or.inl ⟨_, _, _, hct3, by simp⟩)
                    have hRaSym : HeapReach H S aSymP :=
                      TwoZoneReach.step hRe4 (Or.inl ⟨_, _, _, hct4, by simp⟩)
                    refine ksr_recArgs_ro_sound ro hRo hBad haHwpL haWL haB1L haB0L hRaB1 hRaB0
                      hBack hm0 hFail fun b0N b1N b0 b1 wc n0 n1 m' hB0Eq hB1Eq hWEq
                        h1 h2 h3 h4 h5 h6 h7 h8 h9 hm' => ?_
                    subst hB0Eq; subst hB1Eq; subst hWEq
                    exact hOk e1P e2P e3P e4P aSymP aWP aHwpP b0N b1N symBs b0 b1 wc n0 n1
                      aHwpE m' hSymMatch rfl hGrE h9 h1 h2 h3 h4 h5 h6 h7 h8
                      ⟨symLP, hctS, ⟨symStrP, hctSL, hsymStrL⟩⟩ hRaSym haWL hRaW haHwpL hRaHwp
                      hct0 ⟨_, hct1⟩ ⟨_, _, hct2⟩ ⟨_, _, hct3⟩ ⟨_, _, hct4⟩ hm'
                  · rw [ite_eq_left (by decide : ((1#64 : BitVec 64).ult 1#64) = false)]
                    exact hFail _ _ _ _ _ _ _ m hm
              | _ => rw [htS,
                  ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
            | _ => rw [htH,
                ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
          | _ => rw [ht4,
              ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
        | _ => rw [ht3,
            ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
      | _ => rw [ht2,
          ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
    | _ => rw [ht1,
        ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
  | _ => rw [ht0, ite_eq_left (by dsimp only [ksr_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm

/-- **Semantic Tier-2 Pin-Scan Soundness (`v2Kissat_nb5PinScan_sound`):**
whenever the `lk_sf_v2_is_ba_mk_name` pin scan returns `baMkNm ≠ 0#64`, proves
`LiveNameIn H baMkNm lkV2BaMkName ∧ 0 < rest baMkNm` (exact `ByteArray.mk` name)! -/
theorem v2Kissat_nb5PinScan_sound {M : Nat} (ro : RoState)
    {rt nbCtx pins np : BitVec 64} {pes : List PinEntryTuple} {peMs : List UnivPinSpec}
    {H : LkHeapMap} {R rest : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {K : BitVec 64 → Mem 64 → Prop}
    (hSt : LkAlgHeapInvLe M H R) (hlen : pes.length = peMs.length)
    (hLive : ∀ (j : Nat) (hj : j < pes.length),
      LiveNameIn H (pes[j]'hj).1 (peMs[j]'(by omega)).name ∧ 0 < rest (pes[j]'hj).1)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 (nbCtx + 8#64) pins ⋆
      cell64 (nbCtx + 16#64) np ⋆ univPinArrayMem pins pes ⋆ F) m)
    (hK : ∀ baMkNm, (baMkNm = 0#64 ∨ (LiveNameIn H baMkNm lkV2BaMkName ∧ 0 < rest baMkNm)) →
      K baMkNm m) :
    lkSfV2Nb5PinScanLoopSpec
      (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
      nbCtx pins np 0 (pes.map Prod.fst) m K := by
  obtain ⟨w, mOk, mBad, hRo, _, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hSt (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        univPinArrayMem pins pes ⋆ F)) m)
  have hm0 : (Eq mOk ⋆ cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
      univPinArrayMem pins pes ⋆
      (Eq mBad ⋆ MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    fperm hmSp
  have hpeAt := ksr_pinEntriesAt_of_univPinArray (by fperm hm0 : (univPinArrayMem pins pes ⋆ _) m)
  have hrec : ∀ k idx, idx ≤ pes.length → pes.length - idx ≤ k →
      lkSfV2Nb5PinScanLoopSpec
        (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        nbCtx pins np idx ((pes.map Prod.fst).drop idx) m K := by
    intro k; induction k with
    | zero =>
      intro idx _ hk
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      exact ⟨⟨_, by fperm hm0⟩, hK 0#64 (Or.inl rfl)⟩
    | succ k ih =>
      intro idx _ hk
      by_cases hlt : idx < pes.length
      · have hltM : idx < (pes.map Prod.fst).length := by simpa using hlt
        rw [List.drop_eq_getElem_cons hltM]
        have hElem : (pes.map Prod.fst)[idx]'hltM = (pes[idx]'hlt).1 := by simp
        rw [hElem]
        obtain ⟨Rp, hmP⟩ := ksr_pinEntriesAt_get (idx := 0) (k := idx) (by simp [hlt]) hpeAt
        rw [Nat.zero_add] at hmP
        obtain ⟨Rp1, hmP1⟩ : ∃ Rp1, (cell64 (pins + BitVec.ofNat 64 (idx * 32)) (pes[idx]'hlt).1 ⋆
            Rp1) m := by
          simp only [List.getElem_map] at hmP; exact ⟨_, by framecalc using hmP⟩
        refine ⟨⟨_, Rp1, by fperm hm0, hmP1⟩, ?_⟩
        obtain ⟨hNmL, hNmRest⟩ := hLive idx hlt
        refine ksr_isBaMkName_ro_sound ro hRo hNmL (by fperm hm0) fun ok hok => ?_
        dsimp only
        rcases hok with rfl | ⟨rfl, hBaEq⟩
        · rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
          exact ih (idx + 1) (by omega) (by omega)
        · rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
          rw [hBaEq] at hNmL
          exact ⟨_, Rp1, by fperm hm0, hmP1, hK (pes[idx]'hlt).1 (Or.inr ⟨hNmL, hNmRest⟩)⟩
      · rw [List.drop_eq_nil_of_le (by simp; omega)]
        exact ⟨⟨_, by fperm hm0⟩, hK 0#64 (Or.inl rfl)⟩
  exact hrec pes.length 0 (Nat.zero_le _) (Nat.le_refl _)

end

#assert_std3 SfNativeBinTableExactMem
#assert_std3 sfNativeBinTableExactMem_to_mem
#assert_std3 lk_sf_v2_accel_cb_kissat_tier13_null_miss
#assert_std3 v2Kissat_nb5Recognize_sound
#assert_std3 v2Kissat_nb5PinScan_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbRecog
