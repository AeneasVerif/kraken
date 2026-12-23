/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.SpecEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 MR 128 Safe-Miss RO Name & ProofGate Queue WPs (`SingleFile/UnivV2AccelTcPlugRo2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) compiled C0 safe-miss specs for
MR 128 (`LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk` + `LkBadMpzRo H mObjBad`, ZERO `mpAlloc < 2^31`
and ZERO `depth ≤ 64` preconditions):

1. `PlugRoNat`, `PlugRoName`, `PlugVisOk`: MR 128 read-only Nat/Name/visited-buffer predicates
   backed directly by `LiveNameIn H` (immediately yielding `UpNameAt` via
   `plug_liveName_to_upNameAt`!).
2. `lkRoNatEqSafeSpec` (`lk_ro_nat_eq_safe_wp`), `lkRoNameLastPartEqSafeSpec`
   (`lk_ro_name_last_part_eq_safe_wp`), `lkRoNameEqSafeSpec` (`lk_ro_name_eq_safe_wp`).
3. `lkRoStdQuotTagSafeSpec` (`lk_ro_std_quot_tag_safe_wp`), `lkRoNameIsStdQuotSafeSpec`
   (`lk_ro_name_is_std_quot_safe_wp`).
4. `lkRoVisContainsSafeSpec` (`lk_ro_vis_contains_safe_wp`), `lkRoVisEnqueueSafeSpec`
   (`lk_ro_vis_enqueue_safe_wp`), `lkRoEnqueueNameListSafeSpec`
   (`lk_ro_enqueue_name_list_safe_wp`), `lkRoEnqueueRecCtorsSafeSpec`
   (`lk_ro_enqueue_rec_ctors_safe_wp`), `lkRoEnqueueCinfoNamesSafeSpec`
   (`lk_ro_enqueue_cinfo_names_safe_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec
open Accel.Hook.Codec Accel.Hook.Spec Accel.Hook.ProofGateSpec
open Accel.Hook.ProofGate Accel.Hook.EnvPinned
open Accel.Hook.ProofsBase Accel.Hook.Proofs Accel.Hook.ProofsEnvCore Accel.Hook.ProofGateCoreProofs
open TypeChecker.EngineWpState (SpecMono)
open UnivHeapDen hiding LkHeapDen
open UnivModeVTotalSafeRo
open UnivV2AccelTcPlugRo

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugRo2 leaked arch imports: {arch.toList}"


/-! ## 1. MR 128 Read-Only Nat, Name, & Visited-Buffer Predicates -/

public section

/-- Read-only MR 128 `Nat` witness: either a valid `RoNat mObjOk p n` or a bad-`mpAlloc` `.mpz`
cell in `mObjBad` (`mpAlloc.slt mpSize = true`). -/
@[expose] def PlugRoNat (mObjOk mObjBad : Mem 64) (p : BitVec 64) : Prop :=
  (∃ n : Nat, RoNat mObjOk p n) ∨
  (∃ (hdr : BitVec 64) (mpA mpS : BitVec 32) (mpD : BitVec 64) (Rbad : Mem 64 → Prop),
    p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = 250#32 ∧ mpA.slt mpS = true ∧
    (lkMpzCell p hdr mpA mpS mpD ⋆ Rbad) mObjBad)

/-- MR 128 read-only `Name` witness backed by `LiveNameIn H p nm` (possibly containing bad-`mpAlloc`
`.mpz` subterms, ZERO `depth ≤ 64`!). -/
@[expose] def PlugRoName (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (p : BitVec 64) : Prop :=
  LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
  ∃ nm : LkName, LiveNameIn H p nm

/-- Pointwise MR 128 visited-name buffer invariant (`0` `depth ≤ 64`, `0` `mpAlloc < 2^31`). -/
@[expose] def PlugVisOk (H : LkHeapMap) (mObjOk mObjBad : Mem 64)
    (visWs : List (BitVec 64)) (visLen : Nat) : Prop :=
  visLen ≤ visWs.length ∧
  ∀ k, k < visLen → ∀ (hkw : k < visWs.length), PlugRoName H mObjOk mObjBad (visWs[k]'hkw)

end

private theorem ro2_liveCtor_good {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor (lkHeapGoodMpz H) LkPersistMap.empty p tag objs sc := by
  rcases h with ⟨hp0, hns, ⟨o, ho, htg, hoth, hpy⟩ | ⟨_, hp, _⟩⟩
  · exact ⟨hp0, hns, Or.inl ⟨o, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hoth, hpy⟩⟩
  · cases hp

private theorem ro2_liveStr_good {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (h : LiveStrIn H p bs) : LiveStrIn (lkHeapGoodMpz H) p bs := by
  rcases h with ⟨hp0, hns, hlt, ⟨o, sz, ac, ul, ho, htg, hpy, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · exact ⟨hp0, hns, hlt,
      Or.inl ⟨o, sz, ac, ul, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hpy, hsz⟩⟩
  · cases hp

private theorem ro2_roBytes_to_cell64 {m : Mem 64} {p v : BitVec 64}
    (h : RoBytes m p (scalarToBytes i64 v)) : RoCell64 m p v := h

private theorem ro2_roArr {mObj : Mem 64} {p : BitVec 64} {vs : List (BitVec 64)} {i : Nat}
    (hi : i < vs.length) (h : RoArray64 mObj (p + 8#64) vs) :
    RoCell64 mObj (p + 8#64 + BitVec.ofNat 64 (i * 8)) (vs[i]'hi) := by
  induction i generalizing p vs with
  | zero =>
    cases vs with
    | nil => simp at hi
    | cons v tl =>
      rcases h with ⟨R, hm⟩; simp only [array64] at hm
      rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact ⟨_, by fperm hm⟩
  | succ k ih =>
    cases vs with
    | nil => simp at hi
    | cons v tl =>
      rcases h with ⟨R, hm⟩; simp only [array64] at hm
      have htl : RoArray64 mObj ((p + 8#64) + 8#64) tl := ⟨cell64 (p + 8#64) v ⋆ R, by fperm hm⟩
      have hrec := ih (p := p + 8#64) (by simpa using hi) htl
      have hoff : (p + 8#64) + 8#64 + BitVec.ofNat 64 (k * 8) =
          p + 8#64 + BitVec.ofNat 64 ((k + 1) * 8) := by
        rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add,
          BitVec.add_comm (BitVec.ofNat 64 (k * 8)) 8#64, ← BitVec.add_assoc]
      rwa [hoff] at hrec

private theorem ro2_plugRoName_cases {H : LkHeapMap} {mObjOk mObjBad : Mem 64} {p : BitVec 64}
    (h : PlugRoName H mObjOk mObjBad p) :
    p = 1#64 ∨
    (∃ (hdr preP strP hVal : BitVec 64) (s : List UInt8),
      p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = 1#32 ∧
      RoCell64 mObjOk p hdr ∧ RoCell64 mObjOk (p + 8#64) preP ∧
      RoCell64 mObjOk (p + 16#64) strP ∧ RoCell64 mObjOk (p + 24#64) hVal ∧
      RoString mObjOk strP s ∧ PlugRoName H mObjOk mObjBad preP) ∨
    (∃ (hdr preP natP hVal : BitVec 64),
      p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = 2#32 ∧
      RoCell64 mObjOk p hdr ∧ RoCell64 mObjOk (p + 8#64) preP ∧
      RoCell64 mObjOk (p + 16#64) natP ∧ RoCell64 mObjOk (p + 24#64) hVal ∧
      PlugRoNat mObjOk mObjBad natP ∧ PlugRoName H mObjOk mObjBad preP) := by
  rcases h with ⟨hRo, hBad, nm, hnm⟩
  cases nm with
  | anonymous => exact Or.inl hnm
  | str pre s =>
    rcases hnm with ⟨preP, strP, hct, hPre, hStr⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hct)
    have hc0 : RoCell64 mObjOk (p + 8#64) preP := by simpa using ro2_roArr (i := 0) (by simp) harr
    have hc1 : RoCell64 mObjOk (p + 16#64) strP := by
      have h := ro2_roArr (i := 1) (by simp) harr
      simpa [show p + 8#64 + 8#64 = p + 16#64 by bv_omega] using h
    have h24 : p + 8#64 + BitVec.ofNat 64 ([preP, strP].length * 8) = p + 24#64 := by
      simp only [List.length_cons, List.length_nil]; bv_omega
    rw [h24] at hsc
    exact Or.inr (Or.inl ⟨hdr, preP, strP, (LkName.str pre s).hash, s ++ [0], hne, hev, htg,
      hcH, hc0, hc1, ro2_roBytes_to_cell64 hsc, lkDecodeObjsRo_roString hRo (ro2_liveStr_good hStr),
      ⟨hRo, hBad, pre, hPre⟩⟩)
  | num pre n =>
    rcases hnm with ⟨preP, natP, hct, hPre, hNat⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hct)
    have hc0 : RoCell64 mObjOk (p + 8#64) preP := by simpa using ro2_roArr (i := 0) (by simp) harr
    have hc1 : RoCell64 mObjOk (p + 16#64) natP := by
      have h := ro2_roArr (i := 1) (by simp) harr
      simpa [show p + 8#64 + 8#64 = p + 16#64 by bv_omega] using h
    have h24 : p + 8#64 + BitVec.ofNat 64 ([preP, natP].length * 8) = p + 24#64 := by
      simp only [List.length_cons, List.length_nil]; bv_omega
    rw [h24] at hsc
    have hPN : PlugRoNat mObjOk mObjBad natP := by
      rcases plug_liveNat_roOrBadMpz hRo hBad hNat with h1 | h2
      · exact Or.inl ⟨n, h1⟩
      · exact Or.inr h2
    exact Or.inr (Or.inr ⟨hdr, preP, natP, (LkName.num pre n).hash, hne, hev, htg,
      hcH, hc0, hc1, ro2_roBytes_to_cell64 hsc, hPN, ⟨hRo, hBad, pre, hPre⟩⟩)

private theorem ro2_lift_badMpz {mObjOk mObjBad m : Mem 64} {R Rbad : Mem 64 → Prop}
    {p hdr mpD : BitVec 64} {mpA mpS : BitVec 32}
    (hBad : (lkMpzCell p hdr mpA mpS mpD ⋆ Rbad) mObjBad)
    (hm : (Eq mObjOk ⋆ Eq mObjBad ⋆ R) m) :
    ∃ Rf, (lkMpzCell p hdr mpA mpS mpD ⋆ Rf) m := by
  have hmB : (Eq mObjBad ⋆ (Eq mObjOk ⋆ R)) m := by fperm hm
  exact ⟨Rbad ⋆ (Eq mObjOk ⋆ R), by
    have h := sep_mono (P := Eq mObjBad) (fun _ hx => hx ▸ hBad) hmB; fperm h⟩

private theorem ro2_wp_name_hash_cell {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mOk m : Mem 64} {F : Mem 64 → Prop} {a : Arg Val i64} {hVal : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHash : Γ.Has "lk_ro_name_hash" lkRoNameHashSpec)
    (hne : a.val ≠ 0#64) (hev : (a.val &&& 1#64) = 0#64)
    (hc : RoCell64 mOk (a.val + 24#64) hVal) (hm : (Eq mOk ⋆ F) m)
    (hk : wp Γ Q X (k (hVal, ())) m) :
    wp Γ Q X (.call "lk_ro_name_hash" (as := [i64]) (bs := [i64]) (a, ()) k) m := by
  obtain ⟨Ra, hmA⟩ := roCell64_lift hc hm
  apply wp_call_of_spec; apply hHash
  exact .inr (.inr ⟨hVal, Ra, hne, hev, hmA, hk⟩)


/-! ## 2. Safe-Miss `lk_ro_nat_eq`, `lk_ro_name_last_part_eq`, & `lk_ro_name_eq` -/

public section

/-- Extended `lk_ro_nat_eq` spec adding total-safety handling for bad-`mpAlloc` `.mpz` inputs
(`mpAlloc.slt mpSize = true` returns `0#32` via `lk_ro_mpz_valid`). -/
@[expose] def lkRoNatEqSafeSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q X =>
    lkRoNatEqSpec (a, b, ()) m Q X ∨
    (∃ (mObjOk mObjBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoNat mObjOk mObjBad a ∧ PlugRoNat mObjOk mObjBad b ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m)

/-- `XFree` proof for `lkRoNatEqSafeSpec`. -/
theorem lkRoNatEqSafeSpec_xfree : lkRoNatEqSafeSpec.XFree := by
  rintro ⟨a, b, ⟨⟩⟩ m Q _ _ (h1 | h2)
  · exact Or.inl h1
  · exact Or.inr h2

/-- Postcondition monotonicity (`SpecMono`) for `lkRoNatEqSafeSpec`. -/
theorem lkRoNatEqSafeSpec_mono : SpecMono lkRoNatEqSafeSpec := by
  rintro ⟨a, b, ⟨⟩⟩ m Q1 Q2 _ _ (⟨mr, na, nb, R, ha, hb, hm, hQ⟩ |
    ⟨mOk, mBad, R, ha, hb, hm, hQ⟩) hi
  · exact Or.inl ⟨mr, na, nb, R, ha, hb, hm, hi _ _ hQ⟩
  · exact Or.inr ⟨mOk, mBad, R, ha, hb, hm, fun r hr => hi _ _ (hQ r hr)⟩

/-- Real compiled C0 WP for `lk_ro_nat_eq.body` under `lkRoNatEqSafeSpec`. -/
theorem lk_ro_nat_eq_safe_wp (Γ : Env)
    (hIsScalar : Γ.Has "lk_ro_is_scalar" lkRoIsScalarSpec)
    (hValid : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec) :
    ∀ xs m Q X, lkRoNatEqSafeSpec xs m Q X → Func.wp Γ lk_ro_nat_eq.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X (hStd | ⟨mOk, mBad, R, ha, hb, hm, hQ⟩)
  · exact lk_ro_nat_eq_wp Γ hIsScalar hValid (a, b, ()) m Q X hStd
  rcases ha with ⟨na, hRoA⟩ | ⟨haH, aA, aS, aD, RaB, hneA, hevA, htgA, hsltA, hmBA⟩
  · rcases hb with ⟨nb, hRoB⟩ | ⟨hbH, bA, bS, bD, RbB, hneB, hevB, htgB, hsltB, hmBB⟩
    · refine lk_ro_nat_eq_wp Γ hIsScalar hValid (a, b, ()) m Q X
        ⟨mOk, na, nb, Eq mBad ⋆ R, hRoA, hRoB, by fperm hm, ?_⟩
      by_cases heq : na = nb
      · simp only [beq_iff_eq.mpr heq, ↓reduceIte]; exact hQ 1#32 (Or.inr rfl)
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact hQ 0#32 (Or.inl rfl)
    · dsimp [lk_ro_nat_eq]; unfold Func.wp lk_ro_nat_eq_body
      by_cases hab : a = b
      · subst hab
        obtain ⟨Rf, hmBad⟩ := ro2_lift_badMpz hmBB hm
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hValid; dsimp only [vals, Arg.val, lkRoMpzValidSpec]
            refine .inr (.inr (.inl ⟨hbH, bA, bS, bD, Rf, hneB, hevB, hmBad, htgB,
              Or.inr (Or.inl hsltB), ?_⟩))
            sym =>
              fsteps
              tactic => exact Or.inl rfl
      · sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_scalar hIsScalar
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_ro_is_scalar hIsScalar
                rcases hRoA with ⟨ha1, _⟩ |
                  ⟨hdra, alloca, sza, da, la, hnea, heva, htaga, hszaPos, halla, hdnea, hlena, _,
                    hlasta, _, hmpza, harra, _⟩
                · simp only [Arg.val, ha1, hevB, beq_self_eq_true,
                    show (0#64 == 1#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
                  sym =>
                    fsteps
                    tactic => exact Or.inl rfl
                · simp only [Arg.val, heva, hevB, show (0#64 == 1#64) = false by decide,
                    Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨RfB, hmBadB⟩ := ro2_lift_badMpz hmBB hm
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_ro_mpz_valid_roNat hValid hnea heva htaga hszaPos halla hdnea
                        hlena hlasta hmpza harra (by fperm hm : (Eq mOk ⋆ (Eq mBad ⋆ R)) m) ?_
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hValid
                          dsimp only [vals, Arg.val, lkRoMpzValidSpec]
                          refine .inr (.inr (.inl ⟨hbH, bA, bS, bD, RfB, hneB, hevB, hmBadB, htgB,
                            Or.inr (Or.inl hsltB), ?_⟩))
                          sym =>
                            fsteps
                            tactic => exact Or.inl rfl
  · dsimp [lk_ro_nat_eq]; unfold Func.wp lk_ro_nat_eq_body
    obtain ⟨RfA, hmBadA⟩ := ro2_lift_badMpz hmBA hm
    by_cases hab : a = b
    · subst hab
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hValid; dsimp only [vals, Arg.val, lkRoMpzValidSpec]
          refine .inr (.inr (.inl ⟨haH, aA, aS, aD, RfA, hneA, hevA, hmBadA, htgA,
            Or.inr (Or.inl hsltA), ?_⟩))
          sym =>
            fsteps
            tactic => exact Or.inl rfl
    · sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_scalar hIsScalar
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_scalar hIsScalar
              simp only [Arg.val, hevA, show (0#64 == 1#64) = false by decide,
                Bool.false_eq_true, ↓reduceIte]
              have hbCases : (b &&& 1#64) = 0#64 ∨ (b &&& 1#64) = 1#64 := by
                rcases Nat.mod_two_eq_zero_or_one b.toNat with h | h
                · left; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, Nat.and_one_is_mod, h]
                · right; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, Nat.and_one_is_mod, h]
              rcases hbCases with hb0 | hb1
              · simp only [hb0, show (0#64 == 1#64) = false by decide, Bool.false_eq_true,
                  ↓reduceIte]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hValid
                    dsimp only [vals, Arg.val, lkRoMpzValidSpec]
                    refine .inr (.inr (.inl ⟨haH, aA, aS, aD, RfA, hneA, hevA, hmBadA, htgA,
                      Or.inr (Or.inl hsltA), ?_⟩))
                    sym =>
                      fsteps
                      tactic => exact Or.inl rfl
              · simp only [hb1, beq_self_eq_true, ↓reduceIte]
                sym =>
                  fsteps
                  tactic => exact Or.inl rfl

/-- Total-safety MR 128 spec for `lk_ro_name_last_part_eq` over `PlugRoName`. -/
@[expose] def lkRoNameLastPartEqSafeSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoName H mObjOk mObjBad a ∧ PlugRoName H mObjOk mObjBad b ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

/-- `XFree` proof for `lkRoNameLastPartEqSafeSpec`. -/
theorem lkRoNameLastPartEqSafeSpec_xfree : lkRoNameLastPartEqSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoNameLastPartEqSafeSpec`. -/
theorem lkRoNameLastPartEqSafeSpec_mono : SpecMono lkRoNameLastPartEqSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, R, ha, hb, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, R, ha, hb, hm, fun r hr => hi _ _ (hQ r hr)⟩

/-- Real compiled C0 WP for `lk_ro_name_last_part_eq.body` under `lkRoNameLastPartEqSafeSpec`. -/
theorem lk_ro_name_last_part_eq_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSafeSpec)
    (hStrEq : Γ.Has "lk_ro_string_eq" lkRoStringEqSpec) :
    ∀ xs m Q X, lkRoNameLastPartEqSafeSpec xs m Q X →
      Func.wp Γ lk_ro_name_last_part_eq.body xs m Q X := by
  dsimp [lk_ro_name_last_part_eq]
  rintro ⟨a, b, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, ha, hb, hm, hQ⟩
  unfold Func.wp lk_ro_name_last_part_eq_body
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  by_cases hab : a = b
  · subst hab
    sym =>
      fsteps
      tactic => exact Or.inr rfl
  rcases ro2_plugRoName_cases ha with rfl |
      ⟨hdra, _, pstra, _, sa, hnea, heva, htaga, hcaH, _, hcstra, _, hstra, _⟩ |
      ⟨hdra, _, pnata, _, hnea, heva, htaga, hcaH, _, hcnata, _, hnata, _⟩
  · rcases ro2_plugRoName_cases hb with rfl | _ | _
    · exact absurd rfl hab
    · sym =>
        fsteps
        tactic => exact Or.inl rfl
    · sym =>
        fsteps
        tactic => exact Or.inl rfl
  · have hneA1 : a ≠ 1#64 := fun h => by rw [h] at heva; cases heva
    rcases ro2_plugRoName_cases hb with rfl |
        ⟨hdrb, _, pstrb, _, sb, hneb, hevb, htagb, hcbH, _, hcstrb, _, hstrb, _⟩ |
        ⟨hdrb, _, _, _, hneb, hevb, htagb, hcbH, _, _, _, _, _⟩
    · sym =>
        fsteps
        tactic => exact Or.inl rfl
    · have hneB1 : b ≠ 1#64 := fun h => by rw [h] at hevb; cases hevb
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hmOk ?_; rw [htaga]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hmOk ?_; rw [htagb]
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (by rw [BitVec.add_assoc]; exact hcstra) hmOk ?_
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (by rw [BitVec.add_assoc]; exact hcstrb) hmOk ?_
        fsteps_nogrp
        ftactic =>
          refine wp_call_ro_string_eq hStrEq hstra hstrb hmOk ?_
          by_cases hs : sa = sb
          · simp only [beq_iff_eq.mpr hs, ↓reduceIte]
            sym =>
              fsteps
              tactic => exact Or.inr rfl
          · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte]
            sym =>
              fsteps
              tactic => exact Or.inl rfl
    · have hneB1 : b ≠ 1#64 := fun h => by rw [h] at hevb; cases hevb
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hmOk ?_; rw [htaga]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hmOk ?_; rw [htagb]
        fsteps
        tactic => exact Or.inl rfl
  · have hneA1 : a ≠ 1#64 := fun h => by rw [h] at heva; cases heva
    rcases ro2_plugRoName_cases hb with rfl |
        ⟨hdrb, _, _, _, _, hneb, hevb, htagb, hcbH, _, _, _, _, _⟩ |
        ⟨hdrb, _, pnatb, _, hneb, hevb, htagb, hcbH, _, hcnatb, _, hnatb, _⟩
    · sym =>
        fsteps
        tactic => exact Or.inl rfl
    · have hneB1 : b ≠ 1#64 := fun h => by rw [h] at hevb; cases hevb
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hmOk ?_; rw [htaga]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hmOk ?_; rw [htagb]
        fsteps
        tactic => exact Or.inl rfl
    · have hneB1 : b ≠ 1#64 := fun h => by rw [h] at hevb; cases hevb
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hmOk ?_; rw [htaga]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hmOk ?_; rw [htagb]
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (by rw [BitVec.add_assoc]; exact hcnata) hmOk ?_
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (by rw [BitVec.add_assoc]; exact hcnatb) hmOk ?_
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hNatEq
          refine Or.inr ⟨mOk, mBad, R, hnata, hnatb, hm, fun r hr => ?_⟩
          exact hQ r hr

/-- Total-safety MR 128 spec for `lk_ro_name_eq` over `PlugRoName` (ZERO `mpAlloc < 2^31`,
ZERO `depth ≤ 64`!). -/
@[expose] def lkRoNameEqSafeSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoName H mObjOk mObjBad a ∧ PlugRoName H mObjOk mObjBad b ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

/-- `XFree` proof for `lkRoNameEqSafeSpec`. -/
theorem lkRoNameEqSafeSpec_xfree : lkRoNameEqSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoNameEqSafeSpec`. -/
theorem lkRoNameEqSafeSpec_mono : SpecMono lkRoNameEqSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, R, ha, hb, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, R, ha, hb, hm, fun r hr => hi _ _ (hQ r hr)⟩

/-- Real compiled C0 WP for `lk_ro_name_eq.body` under `lkRoNameEqSafeSpec`. -/
theorem lk_ro_name_eq_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hHash : Γ.Has "lk_ro_name_hash" lkRoNameHashSpec)
    (hLast : Γ.Has "lk_ro_name_last_part_eq" lkRoNameLastPartEqSafeSpec) :
    ∀ xs m Q X, lkRoNameEqSafeSpec xs m Q X → Func.wp Γ lk_ro_name_eq.body xs m Q X := by
  dsimp [lk_ro_name_eq]
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, ha0, hb0, hm, hQ⟩
  unfold Func.wp lk_ro_name_eq_body
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hNonAnon : ∀ {p}, PlugRoName H mOk mBad p → p ≠ 1#64 →
      ∃ preP hVal, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
        RoCell64 mOk (p + 8#64) preP ∧ RoCell64 mOk (p + 24#64) hVal ∧
        PlugRoName H mOk mBad preP := by
    intro p hp hp1
    rcases ro2_plugRoName_cases hp with rfl |
        ⟨_, preP, _, hVal, _, hne, hev, _, _, hc0, _, hc2, _, hPre⟩ |
        ⟨_, preP, _, hVal, hne, hev, _, _, hc0, _, hc2, _, hPre⟩
    · exact absurd rfl hp1
    · exact ⟨preP, hVal, hne, hev, hc0, hc2, hPre⟩
    · exact ⟨preP, hVal, hne, hev, hc0, hc2, hPre⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (a, b, steps, ()) m' =>
        steps.toNat ≤ 64 ∧ m' = m ∧ PlugRoName H mOk mBad a ∧ PlugRoName H mOk mBad b
      refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => 64 - steps.toNat)
        (fun J hJ => hJ (a0, b0, 0#32, ()) m ⟨Nat.zero_le _, rfl, ha0, hb0⟩)
        (fun J (a, b, steps, ()) m' hInv ih => ?_)
      rcases hInv with ⟨hStLe, rfl, hA, hB⟩
      by_cases hStLt : steps.toNat < 64
      · have hult : steps.ult 64#32 = true := by unfold BitVec.ult; simpa using hStLt
        by_cases hab : a = b
        · subst hab
          sym =>
            fsteps
            tactic => exact Or.inr rfl
        · by_cases ha1 : a = 1#64
          · subst ha1
            sym =>
              fsteps
              tactic => exact Or.inl rfl
          · by_cases hb1 : b = 1#64
            · subst hb1
              sym =>
                fsteps
                tactic => exact Or.inl rfl
            · obtain ⟨pA, hValA, hnea, heva, hcA0, hcA2, hpA⟩ := hNonAnon hA ha1
              obtain ⟨pB, hValB, hneb, hevb, hcB0, hcB2, hpB⟩ := hNonAnon hB hb1
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_ro_is_ptr hIsPtr
                  simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
                    ↓reduceIte]
                fsteps_nogrp
                ftactic =>
                  apply wp_call_ro_is_ptr hIsPtr
                  simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
                    ↓reduceIte]
                fsteps_nogrp
                ftactic => refine ro2_wp_name_hash_cell hHash hnea heva hcA2 hmOk ?_
                fsteps_nogrp
                ftactic => refine ro2_wp_name_hash_cell hHash hneb hevb hcB2 hmOk ?_
                ftactic =>
                  by_cases hHeq : hValA = hValB
                  · subst hHeq
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hLast
                        refine ⟨H, mOk, mBad, R, hA, hB, hm, fun rL hrL => ?_⟩
                        rcases hrL with rfl | rfl
                        · sym =>
                            fsteps
                            tactic => exact Or.inl rfl
                        · sym =>
                            fsteps_nogrp
                            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcA0) hmOk ?_
                            fsteps_nogrp
                            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcB0) hmOk ?_
                            fsteps_nogrp
                            · tactic => bv_omega
                            · tactic =>
                                have hnext : (steps + 1).toNat = steps.toNat + 1 := by bv_omega
                                exact ⟨by omega, rfl, hpA, hpB⟩
                  · sym =>
                      fsteps
                      tactic => exact Or.inl rfl
      · have hult : steps.ult 64#32 = false := by unfold BitVec.ult; simp; omega
        by_cases hab : a = b
        · subst hab
          sym =>
            fsteps
            tactic => exact Or.inr rfl
        · sym =>
            fsteps
            tactic => exact Or.inl rfl


/-! ## 3. Safe-Miss `lk_ro_std_quot_tag` & `lk_ro_name_is_std_quot` -/

/-- Total-safety MR 128 spec for `lk_ro_std_quot_tag` over `PlugRoName`. -/
@[expose] def lkRoStdQuotTagSafeSpec : Spec [i64] [i32] :=
  fun (nmPtr, ()) m Q X =>
    lkRoStdQuotTagSpec (nmPtr, ()) m Q X ∨
    (∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoName H mObjOk mObjBad nmPtr ∧ (Eq mObjOk ⋆ Eq mObjBad ⋆ R) m ∧
      ∀ r : BitVec 32, Q (r, ()) m)

/-- `XFree` proof for `lkRoStdQuotTagSafeSpec`. -/
theorem lkRoStdQuotTagSafeSpec_xfree : lkRoStdQuotTagSafeSpec.XFree := by
  rintro ⟨p, ⟨⟩⟩ m Q _ _ (h1 | h2)
  · exact Or.inl h1
  · exact Or.inr h2

/-- Postcondition monotonicity (`SpecMono`) for `lkRoStdQuotTagSafeSpec`. -/
theorem lkRoStdQuotTagSafeSpec_mono : SpecMono lkRoStdQuotTagSafeSpec := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ (⟨mr, nm, R, hnm, hm, hQ⟩ | ⟨H, mOk, mBad, R, hp, hm, hQ⟩) hi
  · exact Or.inl ⟨mr, nm, R, hnm, hm, hi _ _ hQ⟩
  · exact Or.inr ⟨H, mOk, mBad, R, hp, hm, fun r => hi _ _ (hQ r)⟩

/-- Real compiled C0 WP for `lk_ro_std_quot_tag.body` under `lkRoStdQuotTagSafeSpec`. -/
theorem lk_ro_std_quot_tag_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec) :
    ∀ xs m Q X, lkRoStdQuotTagSafeSpec xs m Q X → Func.wp Γ lk_ro_std_quot_tag.body xs m Q X := by
  rintro ⟨nmPtr, ⟨⟩⟩ m Q X (hStd | ⟨H, mOk, mBad, R, hnm, hm, hQ⟩)
  · exact lk_ro_std_quot_tag_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m Q X hStd
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  rcases ro2_plugRoName_cases hnm with rfl |
      ⟨hdr, preP, strP, hVal, s, hne, hev, htg, hcH, hc0, hc1, hc2, hStr, hPre⟩ |
      ⟨hdr, _, _, _, hne, hev, htg, hcH, _, _, _, _, _⟩
  · exact lk_ro_std_quot_tag_wp Γ hIsPtr hTag hGet hStrP (1#64, ()) m Q X
      ⟨mOk, .anon, Eq mBad ⋆ R, rfl, hmOk, hQ _⟩
  · rcases ro2_plugRoName_cases hPre with rfl |
        ⟨phdr, p2P, pstrP, phVal, ps, hpne, hpev, hptg, hpcH, hpc0, hpc1, hpc2, hpStr, hP2⟩ |
        ⟨phdr, _, _, _, hpne, hpev, hptg, hpcH, _, _, _, _, _⟩
    · exact lk_ro_std_quot_tag_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m Q X
        ⟨mOk, .str .anon s hVal, Eq mBad ⋆ R,
         ⟨hdr, 1#64, strP, hne, hev, htg, hcH, hc0, hc1, hc2, rfl, hStr⟩, hmOk, hQ _⟩
    · rcases ro2_plugRoName_cases hP2 with rfl |
          ⟨_, _, _, _, _, _, hp2ev, _, _, _, _, _, _, _⟩ |
          ⟨_, _, _, _, _, hp2ev, _, _, _, _, _, _, _⟩
      · exact lk_ro_std_quot_tag_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m Q X
          ⟨mOk, .str (.str .anon ps phVal) s hVal, Eq mBad ⋆ R,
           ⟨hdr, preP, strP, hne, hev, htg, hcH, hc0, hc1, hc2,
            ⟨phdr, 1#64, pstrP, hpne, hpev, hptg, hpcH, hpc0, hpc1, hpc2, rfl, hpStr⟩, hStr⟩,
           hmOk, hQ _⟩
      · have hpNe1 : preP ≠ 1#64 := fun h => by rw [h] at hpev; cases hpev
        have hp2Ne1 : p2P ≠ 1#64 := fun h => by rw [h] at hp2ev; cases hp2ev
        dsimp [lk_ro_std_quot_tag]; unfold Func.wp lk_ro_std_quot_tag_body; dsimp only
        sym =>
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hc1) hmOk ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hpne, hpev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hpne hpev hpcH hmOk ?_; rw [hptg]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hpc0) hmOk ?_
          fsteps
      · have hpNe1 : preP ≠ 1#64 := fun h => by rw [h] at hpev; cases hpev
        have hp2Ne1 : p2P ≠ 1#64 := fun h => by rw [h] at hp2ev; cases hp2ev
        dsimp [lk_ro_std_quot_tag]; unfold Func.wp lk_ro_std_quot_tag_body; dsimp only
        sym =>
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hc1) hmOk ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hpne, hpev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hpne hpev hpcH hmOk ?_; rw [hptg]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hpc0) hmOk ?_
          fsteps
    · have hpNe1 : preP ≠ 1#64 := fun h => by rw [h] at hpev; cases hpev
      dsimp [lk_ro_std_quot_tag]; unfold Func.wp lk_ro_std_quot_tag_body; dsimp only
      sym =>
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hc1) hmOk ?_
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hpne, hpev, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hpne hpev hpcH hmOk ?_; rw [hptg]
        fsteps
  · dsimp [lk_ro_std_quot_tag]; unfold Func.wp lk_ro_std_quot_tag_body; dsimp only
    sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
      fsteps

/-- Total-safety MR 128 spec for `lk_ro_name_is_std_quot` over `PlugRoName`. -/
@[expose] def lkRoNameIsStdQuotSafeSpec : Spec [i64] [i32] :=
  fun (nmPtr, ()) m Q X =>
    lkRoNameIsStdQuotSpec (nmPtr, ()) m Q X ∨
    (∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoName H mObjOk mObjBad nmPtr ∧ (Eq mObjOk ⋆ Eq mObjBad ⋆ R) m ∧
      ∀ r : BitVec 32, Q (r, ()) m)

/-- `XFree` proof for `lkRoNameIsStdQuotSafeSpec`. -/
theorem lkRoNameIsStdQuotSafeSpec_xfree : lkRoNameIsStdQuotSafeSpec.XFree := by
  rintro ⟨p, ⟨⟩⟩ m Q _ _ (h1 | h2)
  · exact Or.inl h1
  · exact Or.inr h2

/-- Postcondition monotonicity (`SpecMono`) for `lkRoNameIsStdQuotSafeSpec`. -/
theorem lkRoNameIsStdQuotSafeSpec_mono : SpecMono lkRoNameIsStdQuotSafeSpec := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ (⟨mr, nm, R, hnm, hm, hQ⟩ | ⟨H, mOk, mBad, R, hp, hm, hQ⟩) hi
  · exact Or.inl ⟨mr, nm, R, hnm, hm, hi _ _ hQ⟩
  · exact Or.inr ⟨H, mOk, mBad, R, hp, hm, fun r => hi _ _ (hQ r)⟩

/-- Real compiled C0 WP for `lk_ro_name_is_std_quot.body` under `lkRoNameIsStdQuotSafeSpec`. -/
theorem lk_ro_name_is_std_quot_safe_wp (Γ : Env)
    (hQuotTag : Γ.Has "lk_ro_std_quot_tag" lkRoStdQuotTagSafeSpec) :
    ∀ xs m Q X, lkRoNameIsStdQuotSafeSpec xs m Q X →
      Func.wp Γ lk_ro_name_is_std_quot.body xs m Q X := by
  rintro ⟨nmPtr, ⟨⟩⟩ m Q X (hStd | ⟨H, mOk, mBad, R, hp, hm, hQ⟩)
  · dsimp [lk_ro_name_is_std_quot]; unfold Func.wp lk_ro_name_is_std_quot_body; dsimp only
    rcases hStd with ⟨mr, nm, R, hnm, hm, hQ⟩
    apply wp_call_of_spec; apply hQuotTag
    refine Or.inl ⟨mr, nm, R, hnm, hm, ?_⟩
    by_cases h0 : roStdQuotTagPure nm = 0#32
    · rw [h0]
      simp only [roNameIsStdQuotPure, h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hQ
      sym => fsteps
    · have hne : (roStdQuotTagPure nm != 0#32) = true := bne_iff_ne.mpr h0
      simp only [roNameIsStdQuotPure, hne, ↓reduceIte] at hQ
      sym => fsteps
  · dsimp [lk_ro_name_is_std_quot]; unfold Func.wp lk_ro_name_is_std_quot_body; dsimp only
    apply wp_call_of_spec; apply hQuotTag
    refine Or.inr ⟨H, mOk, mBad, R, hp, hm, fun r => ?_⟩
    by_cases h0 : r = 0#32
    · subst h0; sym => fsteps
    · sym => fsteps


/-! ## 4. Safe-Miss `lk_ro_vis_contains`, `lk_ro_vis_enqueue`, & `lk_ro_enqueue_cinfo_names` -/

/-- Total-safety MR 128 spec for `lk_ro_vis_contains` over `PlugVisOk`. -/
@[expose] def lkRoVisContainsSafeSpec : Spec [i64, i64, i64] [i32] :=
  fun (visPtr, visLen, nmPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (visWs : List (BitVec 64)) (R : Mem 64 → Prop),
      visWs.length * 8 < 2 ^ 64 ∧
      PlugVisOk H mObjOk mObjBad visWs visLen.toNat ∧
      PlugRoName H mObjOk mObjBad nmPtr ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 visPtr visWs ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

/-- `XFree` proof for `lkRoVisContainsSafeSpec`. -/
theorem lkRoVisContainsSafeSpec_xfree : lkRoVisContainsSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoVisContainsSafeSpec`. -/
theorem lkRoVisContainsSafeSpec_mono : SpecMono lkRoVisContainsSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, ws, R, h8, hvis, hnm, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, ws, R, h8, hvis, hnm, hm, fun r hr => hi _ _ (hQ r hr)⟩

/-- Real compiled C0 WP for `lk_ro_vis_contains.body` under `lkRoVisContainsSafeSpec`. -/
theorem lk_ro_vis_contains_safe_wp (Γ : Env)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec) :
    ∀ xs m Q X, lkRoVisContainsSafeSpec xs m Q X → Func.wp Γ lk_ro_vis_contains.body xs m Q X := by
  dsimp [lk_ro_vis_contains]
  rintro ⟨visPtr, visLen, nmPtr, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, visWs, R, hfit, hvis, hnm, hm, hQ⟩
  unfold Func.wp lk_ro_vis_contains_body; dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
        i.toNat ≤ visLen.toNat ∧ m = m'
      refine wp_loop_inv Inv (fun (i, ()) _ => visLen.toNat - i.toNat)
        (fun J hJ => hJ (0#64, ()) m ⟨Nat.zero_le _, rfl⟩)
        (fun J (i, ()) m' hInv ih => ?_)
      rcases hInv with ⟨hiLe, rfl⟩
      by_cases hiLt : i.toNat < visLen.toNat
      · have hult : i.ult visLen = true := by unfold BitVec.ult; simpa using hiLt
        have hiWs : i.toNat < visWs.length := by have := hvis.1; omega
        have hPi : PlugRoName H mOk mBad (visWs[i.toNat]'hiWs) := hvis.2 i.toNat hiLt hiWs
        have hmArr : (array64 visPtr visWs ⋆ (Eq mOk ⋆ Eq mBad ⋆ R)) m := by fperm hm
        sym =>
          fsteps_nogrp
          ftactic => refine Accel.Hook.ProofGateCoreProofs.wp_load_array64 hiWs hfit hmArr ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hNameEq
            refine ⟨H, mOk, mBad, array64 visPtr visWs ⋆ R, hPi, hnm, by fperm hm, fun r hr => ?_⟩
            rcases hr with rfl | rfl
            · sym =>
                fsteps_nogrp
                · tactic => bv_omega
                · tactic =>
                    have : (i + 1).toNat = i.toNat + 1 := by have := visLen.isLt; bv_omega
                    exact ⟨by omega, rfl⟩
            · sym =>
                fsteps
                tactic => exact Or.inr rfl
      · have hult : i.ult visLen = false := by unfold BitVec.ult; simp; omega
        sym =>
          fsteps
          tactic => exact Or.inl rfl

/-- Total-safety MR 128 spec for `lk_ro_vis_enqueue` over `PlugVisOk`. -/
@[expose] def lkRoVisEnqueueSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (visPtr, visCap, visLenOutPtr, nmPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (visWs : List (BitVec 64))
      (visLen0 : BitVec 64) (R : Mem 64 → Prop),
      visWs.length = visCap.toNat ∧ visWs.length * 8 < 2 ^ 64 ∧
      PlugVisOk H mObjOk mObjBad visWs visLen0.toNat ∧
      PlugRoName H mObjOk mObjBad nmPtr ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen' : BitVec 64) (m' : Mem 64),
        visWs'.length = visWs.length → (r = 0#32 ∨ r = 1#32) →
        PlugVisOk H mObjOk mObjBad visWs' visLen'.toNat →
        (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 visPtr visWs' ⋆ cell64 visLenOutPtr visLen' ⋆ R) m' →
        Q (r, ()) m'

/-- `XFree` proof for `lkRoVisEnqueueSafeSpec`. -/
theorem lkRoVisEnqueueSafeSpec_xfree : lkRoVisEnqueueSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoVisEnqueueSafeSpec`. -/
theorem lkRoVisEnqueueSafeSpec_mono : SpecMono lkRoVisEnqueueSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, ws, vl, R, hL, h8, hvis, hnm, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, ws, vl, R, hL, h8, hvis, hnm, hm,
     fun r ws' vl' m' hL' hr hvis' hm' => hi _ _ (hQ r ws' vl' m' hL' hr hvis' hm')⟩

/-- Real compiled C0 WP for `lk_ro_vis_enqueue.body` under `lkRoVisEnqueueSafeSpec`. -/
theorem lk_ro_vis_enqueue_safe_wp (Γ : Env)
    (hVisCont : Γ.Has "lk_ro_vis_contains" lkRoVisContainsSafeSpec) :
    ∀ xs m Q X, lkRoVisEnqueueSafeSpec xs m Q X → Func.wp Γ lk_ro_vis_enqueue.body xs m Q X := by
  dsimp [lk_ro_vis_enqueue]
  rintro ⟨visPtr, visCap, visLenOutPtr, nmPtr, ⟨⟩⟩ m Q X
    ⟨H, mOk, mBad, visWs, visLen0, R, hvisL, hvis8, hvisOk, hnm, hm, hQ⟩
  unfold Func.wp lk_ro_vis_enqueue_body; dsimp only
  have hmVl : (cell64 visLenOutPtr visLen0 ⋆ (Eq mOk ⋆ Eq mBad ⋆ array64 visPtr visWs ⋆ R)) m := by
    fperm hm
  sym =>
    ftactic => refine wp_load_cell64 hmVl ?_
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hVisCont
      refine ⟨H, mOk, mBad, visWs, cell64 visLenOutPtr visLen0 ⋆ R, hvis8, hvisOk, hnm,
        by fperm hm, fun r hr => ?_⟩
      rcases hr with rfl | rfl
      · refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
        refine wp_cmp_uge_vv_jnz
          (fun _ => hQ 0#32 visWs visLen0 m rfl (Or.inl rfl) hvisOk hm)
          (fun hvlLt => ?_)
        have hvlNat : visLen0.toNat < visCap.toNat := by simpa using hvlLt
        change wp Γ Q X (.store (rs := [i32]) (t := i64) (Arg.var nmPtr)
          (Arg.var (visPtr + visLen0 * (8 : BitVec 64))) _) m
        have ha : visPtr + visLen0 * (8 : BitVec 64) =
            visPtr + BitVec.ofNat 64 (8 * visLen0.toNat) := by
          have h1 : visLen0 * (8 : BitVec 64) = BitVec.ofNat 64 (8 * visLen0.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat]
            rw [Nat.mul_comm]
          rw [h1]
        have ⟨hokS, hm1⟩ := store_array64 (i := visLen0.toNat) nmPtr (by omega)
          (by fperm hm : (array64 visPtr visWs ⋆
            (Eq mOk ⋆ Eq mBad ⋆ cell64 visLenOutPtr visLen0 ⋆ R)) m)
        refine ⟨by rw [ha]; exact hokS, ?_⟩
        rw [ha]
        let m1 := storeMem m i64 (visPtr + BitVec.ofNat 64 (8 * visLen0.toNat)) nmPtr
        have hm1C : (cell64 visLenOutPtr visLen0 ⋆
            (Eq mOk ⋆ Eq mBad ⋆ array64 visPtr (visWs.set visLen0.toNat nmPtr) ⋆ R)) m1 := by
          fperm hm1
        change wp Γ Q X (.store (rs := [i32]) (t := i64) (Arg.var (visLen0 + 1#64))
          (Arg.var visLenOutPtr) (.ret (Arg.imm (t := i32) 1, ()))) m1
        have ⟨hok2, hm2⟩ := store_cell64 (visLen0 + 1#64) hm1C
        refine ⟨hok2, ?_⟩
        have hvl1 : (visLen0 + 1#64).toNat = visLen0.toNat + 1 := by
          have := visCap.isLt; bv_omega
        refine hQ 1#32 (visWs.set visLen0.toNat nmPtr) (visLen0 + 1#64) _
          (List.length_set) (Or.inr rfl) ⟨by rw [List.length_set]; omega, fun k hk hkw => ?_⟩
          (by dsimp only [Arg.val]; fperm hm2)
        rw [hvl1] at hk
        by_cases hkeq : k = visLen0.toNat
        · subst hkeq; rw [List.getElem_set_self]; exact hnm
        · rw [List.getElem_set_ne (Ne.symm hkeq)]
          exact hvisOk.2 k (by omega) (by rw [List.length_set] at hkw; exact hkw)
      · exact wp_cmp_ne_jnz
          (fun _ => hQ 1#32 visWs visLen0 m rfl (Or.inr rfl) hvisOk hm)
          (fun h => by cases h)

/-- Total-safety MR 128 spec for `lk_ro_enqueue_name_list` over `LiveLpsIn H` + `PlugVisOk`. -/
@[expose] def lkRoEnqueueNameListSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (nmsPtr, visPtr, visCap, visLenOutPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (nms : List LkName)
      (visWs : List (BitVec 64)) (visLen0 : BitVec 64) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      LiveLpsIn H nmsPtr nms ∧
      visWs.length = visCap.toNat ∧ visWs.length * 8 < 2 ^ 64 ∧
      PlugVisOk H mObjOk mObjBad visWs visLen0.toNat ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen' : BitVec 64) (m' : Mem 64),
        visWs'.length = visWs.length → (r = 0#32 ∨ r = 1#32) →
        PlugVisOk H mObjOk mObjBad visWs' visLen'.toNat →
        (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 visPtr visWs' ⋆ cell64 visLenOutPtr visLen' ⋆ R) m' →
        Q (r, ()) m'

/-- `XFree` proof for `lkRoEnqueueNameListSafeSpec`. -/
theorem lkRoEnqueueNameListSafeSpec_xfree : lkRoEnqueueNameListSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoEnqueueNameListSafeSpec`. -/
theorem lkRoEnqueueNameListSafeSpec_mono : SpecMono lkRoEnqueueNameListSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, nms, ws, vl, R, hRo, hBad, hN, hL, h8, hvis, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, nms, ws, vl, R, hRo, hBad, hN, hL, h8, hvis, hm,
     fun r ws' vl' m' hL' hr hvis' hm' => hi _ _ (hQ r ws' vl' m' hL' hr hvis' hm')⟩

/-- Real compiled C0 WP for `lk_ro_enqueue_name_list.body` under `lkRoEnqueueNameListSafeSpec`. -/
theorem lk_ro_enqueue_name_list_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSafeSpec) :
    ∀ xs m Q X, lkRoEnqueueNameListSafeSpec xs m Q X →
      Func.wp Γ lk_ro_enqueue_name_list.body xs m Q X := by
  dsimp [lk_ro_enqueue_name_list]
  rintro ⟨nms0, visPtr, visCap, visLenOutPtr, ⟨⟩⟩ m0 Q X
    ⟨H, mOk, mBad, nmList0, visWs0, visLen0, R, hRo, hBad, hnm0, hvisL0, hvis8, hvisOk0, hm0, hQ⟩
  unfold Func.wp lk_ro_enqueue_name_list_body; dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i32] → Mem 64 → Prop := fun (nms, steps, ()) m' =>
        steps.toNat ≤ 256 ∧ ∃ (rem : List LkName) (visWs : List (BitVec 64))
          (visLen : BitVec 64),
          visWs.length = visWs0.length ∧ LiveLpsIn H nms rem ∧
          PlugVisOk H mOk mBad visWs visLen.toNat ∧
          (Eq mOk ⋆ Eq mBad ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen ⋆ R) m'
      refine wp_loop_inv Inv (fun (_, steps, ()) _ => 256 - steps.toNat)
        (fun J hJ => hJ (nms0, 0#32, ()) m0 ⟨Nat.zero_le _, nmList0, visWs0, visLen0, rfl,
          hnm0, hvisOk0, hm0⟩)
        (fun J (nms, steps, ()) m' hInv ih => ?_)
      rcases hInv with ⟨hstLe, rem, visWs, visLen, hvisL, hrem, hvisOk, hm'⟩
      by_cases hstGe : 256 ≤ steps.toNat
      · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp; omega
        cases rem with
        | nil =>
          have hn1 : nms = 1#64 := hrem; subst hn1
          sym =>
            fsteps
            tactic => exact hQ 1#32 visWs visLen m' hvisL (Or.inr rfl) hvisOk hm'
        | cons _ _ =>
          rcases hrem with ⟨_, _, hct, _, _⟩
          obtain ⟨_, _, hev, _, _, _, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hct)
          have hne1 : nms ≠ 1#64 := fun h => by rw [h] at hev; cases hev
          sym =>
            fsteps
            tactic => exact hQ 0#32 visWs visLen m' hvisL (Or.inl rfl) hvisOk hm'
      have hstLt : steps.toNat < 256 := by omega
      have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simpa using hstLt
      cases rem with
      | nil =>
        have hn1 : nms = 1#64 := hrem; subst hn1
        sym =>
          fsteps
          tactic => exact hQ 1#32 visWs visLen m' hvisL (Or.inr rfl) hvisOk hm'
      | cons x rest =>
        rcases hrem with ⟨hdPtr, tlPtr, hct, hxL, hrest⟩
        obtain ⟨hdr, hne, hev, htag, _, hcH, harr, _, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hct)
        have hcHd : RoCell64 mOk (nms + 8#64) hdPtr := by
          simpa using ro2_roArr (i := 0) (by simp) harr
        have hcTl : RoCell64 mOk (nms + 16#64) tlPtr := by
          have h := ro2_roArr (i := 1) (by simp) harr
          simpa [show nms + 8#64 + 8#64 = nms + 16#64 by bv_omega] using h
        have hne1 : nms ≠ 1#64 := fun h => by rw [h] at hev; cases hev
        have hm'Ok : (Eq mOk ⋆ (Eq mBad ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen ⋆
          R)) m' := by
          fperm hm'
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm'Ok ?_; rw [htag]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcHd) hm'Ok ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hEnq
            refine ⟨H, mOk, mBad, visWs, visLen, R, by dsimp only [Arg.val]; rw [hvisL, hvisL0],
              by rw [hvisL]; exact hvis8,
              hvisOk, ⟨hRo, hBad, x, hxL⟩, hm', fun r visWs1 visLen1 m1 hvisL1 hr hvisOk1 hm1 => ?_⟩
            rcases hr with rfl | rfl
            · sym =>
                fsteps
                tactic =>
                  exact hQ 0#32 visWs1 visLen1 m1 (hvisL1.trans hvisL) (Or.inl rfl) hvisOk1 hm1
            · have hm1Ok : (Eq mOk ⋆ (Eq mBad ⋆ array64 visPtr visWs1 ⋆
                  cell64 visLenOutPtr visLen1 ⋆ R)) m1 := by fperm hm1
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcTl) hm1Ok ?_
                fsteps_nogrp
                · tactic => bv_omega
                · tactic =>
                    have hnext : (steps + 1).toNat = steps.toNat + 1 := by bv_omega
                    exact ⟨by omega, rest, visWs1, visLen1, hvisL1.trans hvisL, hrest, hvisOk1, hm1⟩

/-- Total-safety MR 128 spec for `lk_ro_enqueue_rec_ctors` over `LkRecursorRule.Realizes` +
`PlugVisOk`. -/
@[expose] def lkRoEnqueueRecCtorsSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rulesPtr, visPtr, visCap, visLenOutPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (rules : List LkRecursorRule)
      (visWs : List (BitVec 64)) (visLen0 : BitVec 64) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rules
        rulesPtr ∧
      visWs.length = visCap.toNat ∧ visWs.length * 8 < 2 ^ 64 ∧
      PlugVisOk H mObjOk mObjBad visWs visLen0.toNat ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen' : BitVec 64) (m' : Mem 64),
        visWs'.length = visWs.length → (r = 0#32 ∨ r = 1#32) →
        PlugVisOk H mObjOk mObjBad visWs' visLen'.toNat →
        (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 visPtr visWs' ⋆ cell64 visLenOutPtr visLen' ⋆ R) m' →
        Q (r, ()) m'

/-- `XFree` proof for `lkRoEnqueueRecCtorsSafeSpec`. -/
theorem lkRoEnqueueRecCtorsSafeSpec_xfree : lkRoEnqueueRecCtorsSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoEnqueueRecCtorsSafeSpec`. -/
theorem lkRoEnqueueRecCtorsSafeSpec_mono : SpecMono lkRoEnqueueRecCtorsSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, rs, ws, vl, R, hRo, hBad, hRs, hL, h8, hvis, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, rs, ws, vl, R, hRo, hBad, hRs, hL, h8, hvis, hm,
     fun r ws' vl' m' hL' hr hvis' hm' => hi _ _ (hQ r ws' vl' m' hL' hr hvis' hm')⟩

/-- Real compiled C0 WP for `lk_ro_enqueue_rec_ctors.body` under `lkRoEnqueueRecCtorsSafeSpec`. -/
theorem lk_ro_enqueue_rec_ctors_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSafeSpec) :
    ∀ xs m Q X, lkRoEnqueueRecCtorsSafeSpec xs m Q X →
      Func.wp Γ lk_ro_enqueue_rec_ctors.body xs m Q X := by
  dsimp [lk_ro_enqueue_rec_ctors]
  rintro ⟨rules0, visPtr, visCap, visLenOutPtr, ⟨⟩⟩ m0 Q X
    ⟨H, mOk, mBad, rList0, visWs0, visLen0, R, hRo, hBad, hr0, hvisL0, hvis8, hvisOk0, hm0, hQ⟩
  unfold Func.wp lk_ro_enqueue_rec_ctors_body; dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i32] → Mem 64 → Prop := fun (rules, steps, ()) m' =>
        steps.toNat ≤ 256 ∧ ∃ (rem : List LkRecursorRule) (visWs : List (BitVec 64))
          (visLen : BitVec 64),
          visWs.length = visWs0.length ∧
          LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rem
            rules ∧
          PlugVisOk H mOk mBad visWs visLen.toNat ∧
          (Eq mOk ⋆ Eq mBad ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen ⋆ R) m'
      refine wp_loop_inv Inv (fun (_, steps, ()) _ => 256 - steps.toNat)
        (fun J hJ => hJ (rules0, 0#32, ()) m0 ⟨Nat.zero_le _, rList0, visWs0, visLen0, rfl,
          hr0, hvisOk0, hm0⟩)
        (fun J (rules, steps, ()) m' hInv ih => ?_)
      rcases hInv with ⟨hstLe, rem, visWs, visLen, hvisL, hrem, hvisOk, hm'⟩
      by_cases hstGe : 256 ≤ steps.toNat
      · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp; omega
        cases rem with
        | nil =>
          have hr1 : rules = 1#64 := hrem; subst hr1
          sym =>
            fsteps
            tactic => exact hQ 1#32 visWs visLen m' hvisL (Or.inr rfl) hvisOk hm'
        | cons _ _ =>
          rcases hrem with ⟨_, _, hct, _, _⟩
          obtain ⟨_, _, hev, _, _, _, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hct)
          have hne1 : rules ≠ 1#64 := fun h => by rw [h] at hev; cases hev
          sym =>
            fsteps
            tactic => exact hQ 0#32 visWs visLen m' hvisL (Or.inl rfl) hvisOk hm'
      have hstLt : steps.toNat < 256 := by omega
      have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simpa using hstLt
      cases rem with
      | nil =>
        have hr1 : rules = 1#64 := hrem; subst hr1
        sym =>
          fsteps
          tactic => exact hQ 1#32 visWs visLen m' hvisL (Or.inr rfl) hvisOk hm'
      | cons rr rest =>
        rcases rr with ⟨ctorNm, nf, rhs⟩
        rcases hrem with ⟨hdPtr, tlPtr, hct, hrrL, hrest⟩
        rcases hrrL with ⟨ctorP, _, _, hctR, hCtorL, _, _⟩
        obtain ⟨hdr, hne, hev, htag, _, hcH, harr, _, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hct)
        obtain ⟨_, hneR, hevR, _, _, _, harrR, _, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hctR)
        have hcHd : RoCell64 mOk (rules + 8#64) hdPtr := by
          simpa using ro2_roArr (i := 0) (by simp) harr
        have hcTl : RoCell64 mOk (rules + 16#64) tlPtr := by
          have h := ro2_roArr (i := 1) (by simp) harr
          simpa [show rules + 8#64 + 8#64 = rules + 16#64 by bv_omega] using h
        have hcCtor : RoCell64 mOk (hdPtr + 8#64) ctorP := by
          simpa using ro2_roArr (i := 0) (by simp) harrR
        have hne1 : rules ≠ 1#64 := fun h => by rw [h] at hev; cases hev
        have hm'Ok : (Eq mOk ⋆ (Eq mBad ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen ⋆
          R)) m' := by
          fperm hm'
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm'Ok ?_; rw [htag]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcHd) hm'Ok ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneR, hevR, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcCtor) hm'Ok ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hEnq
            refine ⟨H, mOk, mBad, visWs, visLen, R, by dsimp only [Arg.val]; rw [hvisL, hvisL0],
              by rw [hvisL]; exact hvis8,
              hvisOk, ⟨hRo, hBad, ctorNm, hCtorL⟩, hm',
              fun r visWs1 visLen1 m1 hvisL1 hr hvisOk1 hm1 => ?_⟩
            rcases hr with rfl | rfl
            · sym =>
                fsteps
                tactic =>
                  exact hQ 0#32 visWs1 visLen1 m1 (hvisL1.trans hvisL) (Or.inl rfl) hvisOk1 hm1
            · have hm1Ok : (Eq mOk ⋆ (Eq mBad ⋆ array64 visPtr visWs1 ⋆
                  cell64 visLenOutPtr visLen1 ⋆ R)) m1 := by fperm hm1
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcTl) hm1Ok ?_
                fsteps_nogrp
                · tactic => bv_omega
                · tactic =>
                    have hnext : (steps + 1).toNat = steps.toNat + 1 := by bv_omega
                    exact ⟨by omega, rest, visWs1, visLen1, hvisL1.trans hvisL, hrest, hvisOk1, hm1⟩

/-- Total-safety MR 128 spec for `lk_ro_enqueue_cinfo_names` over `LiveCInfoIn H` + `PlugVisOk`. -/
@[expose] def lkRoEnqueueCinfoNamesSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (ciPtr, visPtr, visCap, visLenOutPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (ci : LkConstInfo)
      (visWs : List (BitVec 64)) (visLen0 : BitVec 64) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      LiveCInfoIn H ciPtr ci ∧
      visWs.length = visCap.toNat ∧ visWs.length * 8 < 2 ^ 64 ∧
      PlugVisOk H mObjOk mObjBad visWs visLen0.toNat ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen' : BitVec 64) (m' : Mem 64),
        visWs'.length = visWs.length → (r = 0#32 ∨ r = 1#32) →
        PlugVisOk H mObjOk mObjBad visWs' visLen'.toNat →
        (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 visPtr visWs' ⋆ cell64 visLenOutPtr visLen' ⋆ R) m' →
        Q (r, ()) m'

/-- `XFree` proof for `lkRoEnqueueCinfoNamesSafeSpec`. -/
theorem lkRoEnqueueCinfoNamesSafeSpec_xfree : lkRoEnqueueCinfoNamesSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoEnqueueCinfoNamesSafeSpec`. -/
theorem lkRoEnqueueCinfoNamesSafeSpec_mono : SpecMono lkRoEnqueueCinfoNamesSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, ci, ws, vl, R, hRo, hBad, hci, hL, h8, hvis, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, ci, ws, vl, R, hRo, hBad, hci, hL, h8, hvis, hm,
     fun r ws' vl' m' hL' hr hvis' hm' => hi _ _ (hQ r ws' vl' m' hL' hr hvis' hm')⟩

/-- Real compiled C0 WP for `lk_ro_enqueue_cinfo_names.body` under `lkRoEnqueueCinfoNamesSafeSpec`.
-/
theorem lk_ro_enqueue_cinfo_names_safe_wp (Γ : Env)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSafeSpec)
    (hEnqNms : Γ.Has "lk_ro_enqueue_name_list" lkRoEnqueueNameListSafeSpec)
    (hEnqRec : Γ.Has "lk_ro_enqueue_rec_ctors" lkRoEnqueueRecCtorsSafeSpec) :
    ∀ xs m Q X, lkRoEnqueueCinfoNamesSafeSpec xs m Q X →
      Func.wp Γ lk_ro_enqueue_cinfo_names.body xs m Q X := by
  dsimp [lk_ro_enqueue_cinfo_names]
  rintro ⟨ciPtr, visPtr, visCap, visLenOutPtr, ⟨⟩⟩ m Q X
    ⟨H, mOk, mBad, ci, visWs, visLen0, R, hRo, hBad, hci, hvisL, hvis8, hvisOk, hm, hQ⟩
  unfold Func.wp lk_ro_enqueue_cinfo_names_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen0 ⋆ R)) m := by
    fperm hm
  cases ci with
  | inductInfo iv =>
    rcases iv with ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
    rcases hci with ⟨vp, hct0, _, _, _, _, allP, ctP, _, hctV, _, _, _, hAll, hCt, _⟩
    obtain ⟨_, h0, he0, htag, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hctV)
    have hcv : RoCell64 mOk (ciPtr + 8#64) vp := by simpa using ro2_roArr (i := 0) (by simp) harr0
    have hcAll : RoCell64 mOk (vp + 8#64 + 24#64) allP := by
      simpa using ro2_roArr (i := 3) (by simp) harrV
    have hcCt : RoCell64 mOk (vp + 8#64 + 32#64) ctP := by
      simpa using ro2_roArr (i := 4) (by simp) harrV
    sym =>
      ftactic => refine wp_call_ro_obj_tag_ptr hTag h0 he0 hc0 hmOk ?_; rw [htag]
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcv) hmOk ?_
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet hcAll hmOk ?_
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hEnqNms
        refine ⟨H, mOk, mBad, all, visWs, visLen0, R, hRo, hBad, hAll, hvisL, hvis8, hvisOk, hm,
          fun r1 visWs1 visLen1 m1 hvisL1 hr1 hvisOk1 hm1 => ?_⟩
        rcases hr1 with rfl | rfl
        · sym =>
            fsteps
            tactic => exact hQ 0#32 visWs1 visLen1 m1 hvisL1 (Or.inl rfl) hvisOk1 hm1
        · have hm1Ok : (Eq mOk ⋆ (Eq mBad ⋆ array64 visPtr visWs1 ⋆
              cell64 visLenOutPtr visLen1 ⋆ R)) m1 := by fperm hm1
          sym =>
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet hcCt hm1Ok ?_
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hEnqNms
              refine ⟨H, mOk, mBad, ctors, visWs1, visLen1, R, hRo, hBad, hCt,
                by dsimp only [Arg.val]; rw [hvisL1, hvisL],
                by rw [hvisL1]; exact hvis8, hvisOk1, hm1,
                fun r2 visWs2 visLen2 m2 hvisL2 hr2 hvisOk2 hm2 =>
                  hQ r2 visWs2 visLen2 m2 (hvisL2.trans hvisL1) hr2 hvisOk2 hm2⟩
  | ctorInfo cv =>
    rcases cv with ⟨cval, ind, cidx, np, nf, iu⟩
    rcases hci with ⟨vp, hct0, _, indP, _, _, _, hctV, _, hInd, _, _, _⟩
    obtain ⟨_, h0, he0, htag, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hctV)
    have hcv : RoCell64 mOk (ciPtr + 8#64) vp := by simpa using ro2_roArr (i := 0) (by simp) harr0
    have hcInd : RoCell64 mOk (vp + 8#64 + 8#64) indP := by
      simpa using ro2_roArr (i := 1) (by simp) harrV
    sym =>
      ftactic => refine wp_call_ro_obj_tag_ptr hTag h0 he0 hc0 hmOk ?_; rw [htag]
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcv) hmOk ?_
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet hcInd hmOk ?_
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hEnq
        exact ⟨H, mOk, mBad, visWs, visLen0, R, hvisL, hvis8, hvisOk, ⟨hRo, hBad, ind, hInd⟩, hm,
          hQ⟩
  | recInfo rv =>
    rcases rv with ⟨cval, all, np, ni, nm, nmin, rules, k, iu⟩
    rcases hci with ⟨vp, hct0, _, allP, _, _, _, _, rulesP, hctV, _, hAll, _, _, _, _, hRules⟩
    obtain ⟨_, h0, he0, htag, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hctV)
    have hcv : RoCell64 mOk (ciPtr + 8#64) vp := by simpa using ro2_roArr (i := 0) (by simp) harr0
    have hcAll : RoCell64 mOk (vp + 8#64 + 8#64) allP := by
      simpa using ro2_roArr (i := 1) (by simp) harrV
    have hcRules : RoCell64 mOk (vp + 8#64 + 48#64) rulesP := by
      simpa using ro2_roArr (i := 6) (by simp) harrV
    sym =>
      ftactic => refine wp_call_ro_obj_tag_ptr hTag h0 he0 hc0 hmOk ?_; rw [htag]
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcv) hmOk ?_
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet hcAll hmOk ?_
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hEnqNms
        refine ⟨H, mOk, mBad, all, visWs, visLen0, R, hRo, hBad, hAll, hvisL, hvis8, hvisOk, hm,
          fun r1 visWs1 visLen1 m1 hvisL1 hr1 hvisOk1 hm1 => ?_⟩
        rcases hr1 with rfl | rfl
        · sym =>
            fsteps
            tactic => exact hQ 0#32 visWs1 visLen1 m1 hvisL1 (Or.inl rfl) hvisOk1 hm1
        · have hm1Ok : (Eq mOk ⋆ (Eq mBad ⋆ array64 visPtr visWs1 ⋆
              cell64 visLenOutPtr visLen1 ⋆ R)) m1 := by fperm hm1
          sym =>
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet hcRules hm1Ok ?_
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hEnqRec
              refine ⟨H, mOk, mBad, rules, visWs1, visLen1, R, hRo, hBad, hRules,
                by dsimp only [Arg.val]; rw [hvisL1, hvisL],
                by rw [hvisL1]; exact hvis8, hvisOk1, hm1,
                fun r2 visWs2 visLen2 m2 hvisL2 hr2 hvisOk2 hm2 =>
                  hQ r2 visWs2 visLen2 m2 (hvisL2.trans hvisL1) hr2 hvisOk2 hm2⟩
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ =>
    rcases hci with ⟨vp, hct0, _⟩
    obtain ⟨_, h0, he0, htag, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro2_liveCtor_good hct0)
    have hcv : RoCell64 mOk (ciPtr + 8#64) vp := by simpa using ro2_roArr (i := 0) (by simp) harr0
    sym =>
      ftactic => refine wp_call_ro_obj_tag_ptr hTag h0 he0 hc0 hmOk ?_; rw [htag]
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcv) hmOk ?_
      fsteps
      tactic => exact hQ 1#32 visWs visLen0 m rfl (Or.inr rfl) hvisOk hm

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 PlugRoNat
#assert_std3 PlugRoName
#assert_std3 PlugVisOk
#assert_std3 lkRoNatEqSafeSpec
#assert_std3 lkRoNatEqSafeSpec_xfree
#assert_std3 lkRoNatEqSafeSpec_mono
#assert_std3 lk_ro_nat_eq_safe_wp
#assert_std3 lkRoNameLastPartEqSafeSpec
#assert_std3 lkRoNameLastPartEqSafeSpec_xfree
#assert_std3 lkRoNameLastPartEqSafeSpec_mono
#assert_std3 lk_ro_name_last_part_eq_safe_wp
#assert_std3 lkRoNameEqSafeSpec
#assert_std3 lkRoNameEqSafeSpec_xfree
#assert_std3 lkRoNameEqSafeSpec_mono
#assert_std3 lk_ro_name_eq_safe_wp
#assert_std3 lkRoStdQuotTagSafeSpec
#assert_std3 lkRoStdQuotTagSafeSpec_xfree
#assert_std3 lkRoStdQuotTagSafeSpec_mono
#assert_std3 lk_ro_std_quot_tag_safe_wp
#assert_std3 lkRoNameIsStdQuotSafeSpec
#assert_std3 lkRoNameIsStdQuotSafeSpec_xfree
#assert_std3 lkRoNameIsStdQuotSafeSpec_mono
#assert_std3 lk_ro_name_is_std_quot_safe_wp
#assert_std3 lkRoVisContainsSafeSpec
#assert_std3 lkRoVisContainsSafeSpec_xfree
#assert_std3 lkRoVisContainsSafeSpec_mono
#assert_std3 lk_ro_vis_contains_safe_wp
#assert_std3 lkRoVisEnqueueSafeSpec
#assert_std3 lkRoVisEnqueueSafeSpec_xfree
#assert_std3 lkRoVisEnqueueSafeSpec_mono
#assert_std3 lk_ro_vis_enqueue_safe_wp
#assert_std3 lkRoEnqueueNameListSafeSpec
#assert_std3 lkRoEnqueueNameListSafeSpec_xfree
#assert_std3 lkRoEnqueueNameListSafeSpec_mono
#assert_std3 lk_ro_enqueue_name_list_safe_wp
#assert_std3 lkRoEnqueueRecCtorsSafeSpec
#assert_std3 lkRoEnqueueRecCtorsSafeSpec_xfree
#assert_std3 lkRoEnqueueRecCtorsSafeSpec_mono
#assert_std3 lk_ro_enqueue_rec_ctors_safe_wp
#assert_std3 lkRoEnqueueCinfoNamesSafeSpec
#assert_std3 lkRoEnqueueCinfoNamesSafeSpec_xfree
#assert_std3 lkRoEnqueueCinfoNamesSafeSpec_mono
#assert_std3 lk_ro_enqueue_cinfo_names_safe_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo2
