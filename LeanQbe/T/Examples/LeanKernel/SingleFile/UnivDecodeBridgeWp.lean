/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Track-1 End-to-End Decoder & Canon-Axiom Policy Bridge (`UnivDecodeBridgeWp`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of public declarations) Wave-C Track-1
(`SF-C1`) capstone uniting `SF-0b` (`UnivHeapDen` + `UnivDecodeSpec`), `SF-1a`
(`UnivCanonAxiomsWp`), `SF-1b` (`UnivDecodeHelpersWp{,2..9}`), and `SF-3b` (`UnivAddDeclIndWp`):

1. **Exact Pure Decoder Parity (re-exported from `UnivDecodeBridgeWpBase`):**
   - `univDecodeFilePure_eq_sfDecodeFilePure : ∀ bs, univDecodeFilePure bs = sfDecodeFilePure bs`
   - `univDecPinOne_eq_sfDecodeCInfoPure`
2. **Master Zero-Mock Compiled File Decoder & `SF-3b` `SfDecodeFileContract` Discharge:**
   - `lk_sf_decode_file_live_wp`: compiled `lk_sf_decode_file.body` satisfies
     `univDecodeFileSpec lkDecodeModel` in closed `ModuleOk` `lkDecodeBridgeEnv` (`175` C0 fns).
   - `lk_sf_decode_file_contract`: concrete `SfDecodeFileContract` for
     `univDecodeFileSpec lkDecodeModel` plugging directly into `SF-3b` (`UnivAddDeclIndWp`).
   - `lk_sf_decode_file_body_sound`: end-to-end compiled `lk_sf_decode_file.body` WP delivering the
     exact `SfDecodeFileContract` postcondition (`sfDecodeFilePure bs = some ds`, `SfDeclsLiveIn`,
     `LkLiveHeapInvCore ⋆ SfDeclsArrayMem ⋆ F0`).
3. **Master Zero-Mock Compiled Mode-V Blob Decoder + Formal `DecodeModeVSpecs` Obstruction:**
   - `lk_sf_decode_mode_v_blob_live_wp`: compiled `lk_sf_decode_mode_v_blob.body` satisfies
     `univDecodeModeVBlobSpec lkDecodeModel` in `lkDecodeBridgeEnv` via our linear
     `DecodeModeVLiveSpecs` + `lk_sf_dec_pin_one_live_wp`.
   - `decodeModeVSpecs_inc_finish_obstruction` & `decodeModeVSpecs_inc_setUnsafe_obstruction`:
     formal 3-call contradiction proving why upstream `DecodeModeVSpecs` (which lacks linearity
     `rc = 1` on `.inductValPartial`/`.ctorValPartial`) is uninhabitable for any byte-faithful
     `DecodeModel`, certifying why our linear `DecodeModeVLiveSpecs` is the exact zero-mock fix.
4. **`SF-1a` (`UnivCanonAxiomsWp`) → `SF-3b` (`SfDeclPolicyOn` / `SfStreamPolicyOn`) Bridge:**
   - `lkDecodeInv_emptyRaw_to_twoZoneInv`, `sfDeclPolicyOn_of_canonStd3_ax`,
     `sfDeclPolicyOn_of_nonAx`, `sfStreamPolicyOn_canonStd3_of_forall`,
     `lk_sf_check_canon_std3_axiom_heapOnly_policy_wp`, and
     `lk_sf_check_canon_std3_axiom_decodeModel_policy_wp`.
5. **Positive Concrete Finite-`Mem 64` Non-Vacuity Witnesses:**
   - `nv_lkDecodeModel_defP0_witness`: concrete finite `Mem 64` inhabiting `lkDecodeModel.inv` +
     `bytes filePtr sfStreamDefP0` + `SfDecodeFileContract` + compiled `lk_sf_decode_file.body`!
   - `nv_canonStd3_propext_policy_witness`: canonical `propext` axiom policy witness for
     `SfDeclPolicyOn LkAxiomIsCanonStd3` & `SfStreamPolicyOn LkAxiomIsCanonStd3`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpSpecs
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeBridgeWp leaked arch imports: {arch.toList}"

private theorem sat_split_b {Γ : Env} {s1 s2 : List SpecEntry} (h : Γ.Sat (s1 ++ s2)) :
    Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_mem_b {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs} (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) :
    Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_br2" tbl:ident : tactic =>
  `(tactic|
    dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 1. Byte-Slice Determinism Helper -/

private theorem bytes_eq_of_submem {p : BitVec 64} {bs1 bs2 : List UInt8}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hlen : bs1.length = bs2.length) (hfit : bs1.length ≤ 2 ^ 64)
    (h1 : (bytes p bs1 ⋆ R1) m) (h2 : (bytes p bs2 ⋆ R2) m) : bs1 = bs2 := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have g1 := load_bytes_at hi1 hfit h1
  have g2 := load_bytes_at hi2 (hlen ▸ hfit) h2
  rw [g1] at g2
  have htn := congrArg BitVec.toNat (Option.some.inj g2)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bs1[i]'hi1).toNat_lt,
    Nat.mod_eq_of_lt (bs2[i]'hi2).toNat_lt] at htn
  exact UInt8.toNat_inj.mp htn

public section

/-! ## 2. Master Zero-Mock Compiled `lk_sf_decode_file` WP & `SfDecodeFileContract` Discharge -/

/-- **Master Compiled `lk_sf_decode_file` WP on `lkDecodeBridgeEnv` (`0` mocks, `0` axioms):**
for EVERY `bs : List UInt8` (`bs.length < 2^64`), compiled `lk_sf_decode_file.body` satisfies
`univDecodeFileSpec lkDecodeModel` in our closed `175`-fn `ModuleOk` `lkDecodeBridgeEnv`! -/
theorem lk_sf_decode_file_live_wp :
    ∀ xs m Q X, univDecodeFileSpec lkDecodeModel xs m Q X →
      Func.wp lkDecodeBridgeEnv lk_sf_decode_file.body xs m Q X := by
  have ⟨_, hsatEx⟩ := sat_split_b lkDecodeBridgeEnv_sat
  exact lk_sf_decode_file_univ_wp lkDecodeModel lkDecodeBridgeEnv
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    lkDecodeBaseSpecs

/-- **Concrete `SF-3b` `SfDecodeFileContract` Discharge (`UnivAddDeclIndWp.lean:430-451`):**
combines `univDecodeFilePure_eq_sfDecodeFilePure` (`SF-1b ↔ SF-0b` parity),
`lkDecodeInv_to_liveHeapInvCore`, and `optRawArray64_to_array64` to discharge
`SfDecodeFileContract (univDecodeFileSpec lkDecodeModel)` unconditionally for EVERY
`rt, filePtr, outDeclsPtr, outNPtr, bs`! -/
theorem lk_sf_decode_file_contract (rt filePtr outDeclsPtr outNPtr : BitVec 64)
    (bs : List UInt8) :
    SfDecodeFileContract (univDecodeFileSpec lkDecodeModel) rt filePtr outDeclsPtr outNPtr bs where
  dec_mono := fun _ _ _ _ _ _ h imp => univDecodeFileSpec_mono lkDecodeModel _ _ _ _ _ _ h imp
  dec_sound := by
    intro m Q hbsLen ⟨Rf, hmBs⟩ hspec
    rcases hspec with ⟨h1, h2, h3, h4, bs0, st, roots, oldD, oldN, R, hfit0, hlenEq, hm, herr, hok⟩
    have hlenSame : bs.length = bs0.length := by
      have htn := congrArg BitVec.toNat hlenEq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsLen,
        Nat.mod_eq_of_lt hfit0] at htn
      exact htn
    have hbsEq : bs = bs0 :=
      bytes_eq_of_submem hlenSame (Nat.le_of_lt hbsLen) hmBs
        (show (bytes filePtr bs0 ⋆ _) m by framecalc using hm)
    subst hbsEq
    refine ⟨h1, h2, h3, h4, bs, st, roots, oldD, oldN, R, hfit0, hlenEq, hm,
      fun rc st' extra m' hrcNe hp hm' =>
        ⟨herr rc st' extra m' hrcNe hp hm', fun h0 => absurd h0 hrcNe⟩,
      fun st' extra declsPtr dPtrs tokD declsM m' hp hdec hdLen hmax hden hm' =>
        ⟨hok st' extra declsPtr dPtrs tokD declsM m' hp hdec hdLen hmax hden hm', fun _ => ?_⟩⟩
    have hsfEq : sfDecodeFilePure bs = some declsM :=
      (univDecodeFilePure_eq_sfDecodeFilePure bs).symm.trans hdec
    have hfit8 : declsM.length * 8 < 2 ^ 64 := by omega
    have hRd : ∃ Rd, (cell64 outDeclsPtr declsPtr ⋆
        cell64 outNPtr (BitVec.ofNat 64 declsM.length) ⋆ Rd) m' :=
      ⟨_, by framecalc using hm'⟩
    have hLive : SfDeclsLiveIn dPtrs declsM st'.1 := by
      refine ⟨hdLen, fun j p d hpj hdj => ?_⟩
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hdj
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hpj
      exact (hden j hj).2
    have hm1 : (lkDecodeModel.inv rt st' (bagAdd extra (bagAdd (bagOfNzList dPtrs) roots)) ⋆
        (optRawArray64 lkDecodeModel st' declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
          cell64 outDeclsPtr declsPtr ⋆
          cell64 outNPtr (BitVec.ofNat 64 declsM.length) ⋆ R)) m' := by
      framecalc using hm'
    obtain ⟨mA, mB, hu, hd, hinvA, hmB⟩ := sep_iff.mp hm1
    obtain ⟨Fds, hcoreA⟩ := lkDecodeInv_to_liveHeapInvCore hinvA
    have hm2 : (optRawArray64 lkDecodeModel st' declsPtr dPtrs tokD ⋆
        (LkLiveHeapInvCore rt st'.1 ⋆ Fds ⋆ bytes filePtr bs ⋆
          cell64 outDeclsPtr declsPtr ⋆
          cell64 outNPtr (BitVec.ofNat 64 declsM.length) ⋆ R)) m' := by
      have h0 : ((LkLiveHeapInvCore rt st'.1 ⋆ Fds) ⋆
          (optRawArray64 lkDecodeModel st' declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
            cell64 outDeclsPtr declsPtr ⋆ cell64 outNPtr (BitVec.ofNat 64 declsM.length) ⋆ R)) m' :=
        sep_iff.mpr ⟨mA, mB, hu, hd, hcoreA, hmB⟩
      framecalc using h0
    obtain ⟨Popt, hmArr, _⟩ := optRawArray64_to_array64 hm2
    have hsfArr : (SfDeclsArrayMem declsPtr 0 dPtrs ⋆
        (LkLiveHeapInvCore rt st'.1 ⋆ Popt ⋆ Fds ⋆ bytes filePtr bs ⋆
          cell64 outDeclsPtr declsPtr ⋆ cell64 outNPtr (BitVec.ofNat 64 declsM.length) ⋆ R)) m' :=
      sep_mono (fun _ ha => ⟨by omega, by simpa using ha⟩) (by framecalc using hmArr)
    exact ⟨declsM, declsPtr, dPtrs, st'.1,
      Popt ⋆ Fds ⋆ bytes filePtr bs ⋆ cell64 outDeclsPtr declsPtr ⋆
        cell64 outNPtr (BitVec.ofNat 64 declsM.length) ⋆ R,
      hsfEq, hfit8, hRd, hLive, by framecalc using hsfArr⟩

/-- **End-to-End Compiled `lk_sf_decode_file.body` Soundness Delivering `SfDecodeFileContract`:**
directly combines `lk_sf_decode_file_live_wp` and `lk_sf_decode_file_contract`! -/
theorem lk_sf_decode_file_body_sound {rt filePtr outDeclsPtr outNPtr : BitVec 64}
    {bs : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hbsLen : bs.length < 2 ^ 64) (hmBs : ∃ Rf, (bytes filePtr bs ⋆ Rf) m)
    (hspec : univDecodeFileSpec lkDecodeModel
      (rt, filePtr, BitVec.ofNat 64 bs.length, outDeclsPtr, outNPtr, ()) m Q
      (fun _ _ _ _ => False)) :
    Func.wp lkDecodeBridgeEnv lk_sf_decode_file.body
      (rt, filePtr, BitVec.ofNat 64 bs.length, outDeclsPtr, outNPtr, ()) m
      (fun (drc, ()) m' =>
        Q (drc, ()) m' ∧
        (drc = 0#32 →
          ∃ (ds : List LkDecl) (declsPtr : BitVec 64) (ptrs : List (BitVec 64))
            (H0 : LkHeapMap) (F0 : Mem 64 → Prop),
            sfDecodeFilePure bs = some ds ∧
            ds.length * 8 < 2 ^ 64 ∧
            (∃ Rd, (cell64 outDeclsPtr declsPtr ⋆
              cell64 outNPtr (BitVec.ofNat 64 ds.length) ⋆ Rd) m') ∧
            SfDeclsLiveIn ptrs ds H0 ∧
            (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m'))
      (fun _ _ _ _ => False) :=
  lk_sf_decode_file_live_wp _ _ _ _
    ((lk_sf_decode_file_contract rt filePtr outDeclsPtr outNPtr bs).dec_sound hbsLen hmBs hspec)

/-! ## 3. Master Zero-Mock Mode-V Blob Decoder & Formal `DecodeModeVSpecs` Obstruction -/

/-- **Master Compiled `lk_sf_decode_mode_v_blob` WP on `lkDecodeBridgeEnv` (`0` mocks):**
for EVERY `bs : List UInt8` (`8 ≤ bs.length < 2^64`), compiled `lk_sf_decode_mode_v_blob.body`
satisfies `univDecodeModeVBlobSpec lkDecodeModel` in our closed `175`-fn `lkDecodeBridgeEnv`! -/
theorem lk_sf_decode_mode_v_blob_live_wp :
    ∀ xs m Q X, univDecodeModeVBlobSpec lkDecodeModel xs m Q X →
      Func.wp lkDecodeBridgeEnv lk_sf_decode_mode_v_blob.body xs m Q X := by
  have ⟨_, hsatEx⟩ := sat_split_b lkDecodeBridgeEnv_sat
  exact lk_sf_decode_mode_v_blob_univ_wp lkDecodeModel lkDecodeBridgeEnv
    lkDecodeBaseSpecs.hMal lkDecodeBaseSpecs.hFree
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))

/-- **Formal Obstruction Theorem (1/2) for Upstream `DecodeModeVSpecs.hInductValFinish`:**
In ANY `M : DecodeModel` where `.inductVal` denotation is deterministic on `isRec` (required by
any byte-faithful heap denotation, since `isRec` is stored at byte `o + 56`), `lkIncObjSpec M` +
`lkInductValFinishObjSpec M` together make `.inductValPartial` uninhabitable (3-step adversary:
`lk_inc(o)` duplicates `o` into `rest`, then two `lk_induct_val_finish` calls with `fl := 0#32`
and `fl := 1#32` force `M.den st3 o (.inductVal iv0)` AND `M.den st3 o (.inductVal iv1)` with
`iv0.isRec = false ≠ true = iv1.isRec`). This certifies why our linear `DecodeModeVLiveSpecs`
(`LkInductValPartialLive` with `o.hdr.rc = 1#32`) is the mathematically exact zero-mock design! -/
theorem decodeModeVSpecs_inc_finish_obstruction (M : DecodeModel)
    (hDet : ∀ st o iv0 iv1, M.den st o (.inductVal iv0) → M.den st o (.inductVal iv1) →
      iv0.isRec = iv1.isRec)
    (hIncSound : ∀ o m Q, lkIncObjSpec M (o, ()) m Q (fun _ _ _ _ => False) → ∃ m', Q () m')
    (hFinSound : ∀ rt o nn fl m Q,
      lkInductValFinishObjSpec M (rt, o, nn, fl, ()) m Q (fun _ _ _ _ => False) →
      ∃ m', Q (o, ()) m')
    {rt o nn : BitVec 64} {st0 : M.St} {cv : LkConstantVal} {np ni nnM : Nat}
    {all cts : List LkName} {m0 : Mem 64}
    (hoNe : o ≠ 0#64)
    (hpart : M.den st0 o (.inductValPartial cv np ni all cts))
    (hnn : M.den st0 nn (.nat nnM))
    (hm0 : M.inv rt st0 (bagAdd (bagSingle o) (bagAdd (bagSingle nn) (bagSingle nn))) m0) :
    False := by
  -- Step 1: `lk_inc(o)` duplicates `o` into preserved `rest` bag while keeping `.inductValPartial`!
  have h1 : lkIncObjSpec M (o, ()) m0
      (fun () m1 => ∃ st1, M.PreservesRoots st0 st1
          (bagAdd (bagSingle o) (bagAdd (bagSingle nn) (bagSingle nn))) ∧
        (M.inv rt st1 (bagAdd (bagSingle o)
          (bagAdd (bagSingle o) (bagAdd (bagSingle nn) (bagSingle nn)))) ⋆ emp) m1)
      (fun _ _ _ _ => False) :=
    ⟨rt, st0, bagAdd (bagSingle o) (bagAdd (bagSingle nn) (bagSingle nn)), emp,
      bagAdd_pos_left (bagSingle_pos o), by rw [sep_emp]; exact hm0,
      fun st1 m1 hp1 hm1 => ⟨st1, hp1, hm1⟩⟩
  obtain ⟨m1, st1, hp1, hm1⟩ := hIncSound o m0 _ h1
  have hpart1 : M.den st1 o (.inductValPartial cv np ni all cts) :=
    hp1.1 o _ (bagAdd_pos_left (bagSingle_pos o)) hpart
  have hnn1 : M.den st1 nn (.nat nnM) :=
    hp1.1 nn _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos nn))) hnn
  have hbag1 : bagAdd (bagSingle o) (bagAdd (bagSingle o) (bagAdd (bagSingle nn) (bagSingle nn))) =
      bagAdd (bagSingle o) (bagAdd (bagSingle nn) (bagAdd (bagSingle o) (bagSingle nn))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbag1] at hm1
  -- Step 2: `lk_induct_val_finish(rt, o, nn, 0#32)` sets `isRec = false`, keeping `o ∈ rest`!
  let iv0 : LkInductiveVal :=
    { toConstantVal := cv, numParams := np, numIndices := ni, all := all, ctors := cts
    , numNested := nnM, isRec := false, isUnsafe := false, isImpredicative := false, isK := false
    , hasProjections := false, hasEta := false, hasLargeElim := false, isReflexive := false }
  have h2 : lkInductValFinishObjSpec M (rt, o, nn, 0#32, ()) m1
      (fun (r, ()) m2 => r = o ∧ ∃ st2,
        M.PreservesRoots st1 st2 (bagAdd (bagSingle o) (bagSingle nn)) ∧
        M.den st2 o (.inductVal iv0) ∧
        (M.inv rt st2 (bagAdd (bagSingle o) (bagAdd (bagSingle o) (bagSingle nn))) ⋆ emp) m2)
      (fun _ _ _ _ => False) := by
    dsimp only [lkInductValFinishObjSpec]; rw [ite_eq_right hoNe]
    exact ⟨st1, bagAdd (bagSingle o) (bagSingle nn), cv, np, ni, nnM, all, cts, emp,
      hpart1, hnn1, hm1, fun st2 m2 hp2 hd2 hm2 => ⟨rfl, st2, hp2, hd2, hm2⟩⟩
  obtain ⟨m2, _, st2, hp2, hdenIv0, hm2⟩ := hFinSound rt o nn 0#32 m1 _ h2
  have hpart2 : M.den st2 o (.inductValPartial cv np ni all cts) :=
    hp2.1 o _ (bagAdd_pos_left (bagSingle_pos o)) hpart1
  have hnn2 : M.den st2 nn (.nat nnM) :=
    hp2.1 nn _ (bagAdd_pos_right (bagSingle_pos nn)) hnn1
  have hbag2 : bagAdd (bagSingle o) (bagAdd (bagSingle o) (bagSingle nn)) =
      bagAdd (bagSingle o) (bagAdd (bagSingle nn) (bagSingle o)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbag2] at hm2
  -- Step 3: `lk_induct_val_finish(rt, o, nn, 1#32)` produces `isRec = true` while preserving `iv0`!
  let iv1 : LkInductiveVal := { iv0 with isRec := true }
  have h3 : lkInductValFinishObjSpec M (rt, o, nn, 1#32, ()) m2
      (fun (r, ()) m3 => r = o ∧ ∃ st3,
        M.PreservesRoots st2 st3 (bagSingle o) ∧ M.den st3 o (.inductVal iv1) ∧
        (M.inv rt st3 (bagAdd (bagSingle o) (bagSingle o)) ⋆ emp) m3)
      (fun _ _ _ _ => False) := by
    dsimp only [lkInductValFinishObjSpec]; rw [ite_eq_right hoNe]
    exact ⟨st2, bagSingle o, cv, np, ni, nnM, all, cts, emp, hpart2, hnn2, hm2,
      fun st3 m3 hp3 hd3 hm3 => ⟨rfl, st3, hp3, hd3, hm3⟩⟩
  obtain ⟨_, _, st3, hp3, hdenIv1, _⟩ := hFinSound rt o nn 1#32 m2 _ h3
  have hdenIv0' : M.den st3 o (.inductVal iv0) := hp3.1 o _ (bagSingle_pos o) hdenIv0
  have hcontra := hDet st3 o iv0 iv1 hdenIv0' hdenIv1
  cases hcontra

/-- **Formal Obstruction Theorem (2/2) for Upstream `DecodeModeVSpecs.hCtorValSetUnsafe`:**
Exact same 3-step contradiction for `lkCtorValSetUnsafeObjSpec M` (`iu := 0#32` vs `iu := 1#32`
forcing `isUnsafe = false = true`). -/
theorem decodeModeVSpecs_inc_setUnsafe_obstruction (M : DecodeModel)
    (hDet : ∀ st o cv0 cv1, M.den st o (.ctorVal cv0) → M.den st o (.ctorVal cv1) →
      cv0.isUnsafe = cv1.isUnsafe)
    (hIncSound : ∀ o m Q, lkIncObjSpec M (o, ()) m Q (fun _ _ _ _ => False) → ∃ m', Q () m')
    (hSetSound : ∀ o iu m Q,
      lkCtorValSetUnsafeObjSpec M (o, iu, ()) m Q (fun _ _ _ _ => False) → ∃ m', Q (o, ()) m')
    {rt o : BitVec 64} {st0 : M.St} {cv : LkConstantVal} {ind : LkName} {cidx np nf : Nat}
    {m0 : Mem 64} (hoNe : o ≠ 0#64)
    (hpart : M.den st0 o (.ctorValPartial cv ind cidx np nf))
    (hm0 : M.inv rt st0 (bagSingle o) m0) : False := by
  have h1 : lkIncObjSpec M (o, ()) m0
      (fun () m1 => ∃ st1, M.PreservesRoots st0 st1 (bagSingle o) ∧
        (M.inv rt st1 (bagAdd (bagSingle o) (bagSingle o)) ⋆ emp) m1)
      (fun _ _ _ _ => False) :=
    ⟨rt, st0, bagSingle o, emp, bagSingle_pos o, by rw [sep_emp]; exact hm0,
      fun st1 m1 hp1 hm1 => ⟨st1, hp1, hm1⟩⟩
  obtain ⟨m1, st1, hp1, hm1⟩ := hIncSound o m0 _ h1
  have hpart1 := hp1.1 o _ (bagSingle_pos o) hpart
  have h2 : lkCtorValSetUnsafeObjSpec M (o, 0#32, ()) m1
      (fun (r, ()) m2 => r = o ∧ ∃ st2, M.PreservesRoots st1 st2 (bagSingle o) ∧
        M.den st2 o (.ctorVal ⟨cv, ind, cidx, np, nf, false⟩) ∧
        (M.inv rt st2 (bagAdd (bagSingle o) (bagSingle o)) ⋆ emp) m2)
      (fun _ _ _ _ => False) := by
    dsimp only [lkCtorValSetUnsafeObjSpec]; rw [ite_eq_right hoNe]
    exact ⟨rt, st1, bagSingle o, cv, ind, cidx, np, nf, emp, hpart1, hm1,
      fun st2 m2 hp2 hd2 hm2 => ⟨rfl, st2, hp2, by simpa using hd2, hm2⟩⟩
  obtain ⟨m2, _, st2, hp2, hden0, hm2⟩ := hSetSound o 0#32 m1 _ h2
  have hpart2 := hp2.1 o _ (bagSingle_pos o) hpart1
  have h3 : lkCtorValSetUnsafeObjSpec M (o, 1#32, ()) m2
      (fun (r, ()) m3 => r = o ∧ ∃ st3, M.PreservesRoots st2 st3 (bagSingle o) ∧
        M.den st3 o (.ctorVal ⟨cv, ind, cidx, np, nf, true⟩) ∧
        (M.inv rt st3 (bagAdd (bagSingle o) (bagSingle o)) ⋆ emp) m3)
      (fun _ _ _ _ => False) := by
    dsimp only [lkCtorValSetUnsafeObjSpec]; rw [ite_eq_right hoNe]
    exact ⟨rt, st2, bagSingle o, cv, ind, cidx, np, nf, emp, hpart2, hm2,
      fun st3 m3 hp3 hd3 hm3 => ⟨rfl, st3, hp3, by simpa using hd3, hm3⟩⟩
  obtain ⟨_, _, st3, hp3, hden1, _⟩ := hSetSound o 1#32 m2 _ h3
  have hden0' := hp3.1 o _ (bagSingle_pos o) hden0
  have hcontra := hDet st3 o _ _ hden0' hden1
  cases hcontra

/-! ## 4. `SF-1a` (`UnivCanonAxiomsWp`) → `SF-3b` (`SfDeclPolicyOn` / `SfStreamPolicyOn`) Bridge -/

/-- Exact bridge from `lkDecodeInv` with empty `raw` (`AllocMap.empty`) to
`LkTwoZoneInv rt H LkPersistMap.empty` + `LkDecodeMpzWf H` (enabling direct invocation of
`UnivCanonAxiomsWp.lk_sf_check_canon_std3_axiom_heapOnly_wp`). -/
theorem lkDecodeInv_emptyRaw_to_twoZoneInv {rt : BitVec 64} {H : LkHeapMap} {roots : Bag}
    {m : Mem 64} (h : lkDecodeInv rt (H, AllocMap.empty) roots m) :
    LkTwoZoneInv rt H LkPersistMap.empty m ∧ LkDecodeMpzWf H := by
  rcases h with ⟨w, _, _, _, hwmem⟩
  dsimp only at w hwmem
  refine ⟨⟨fun _ => Or.inr rfl, ?_⟩, fun p o ma ms md ls lc ho hpay =>
    w.mpzWf p o ma ms md ls lc (Or.inl ho) hpay⟩
  have hPersEmp : LkPersistMem LkPersistMap.empty = emp := by
    funext m'; apply propext; constructor
    · rintro ⟨pAddrs, _, hnone, hm'⟩
      cases pAddrs with
      | nil => exact hm'.2
      | cons p _ =>
        obtain ⟨_, ho⟩ := (hnone p).mpr List.mem_cons_self
        simp [LkPersistMap.empty] at ho
    · intro h
      exact ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h0 => by simp [LkPersistMap.empty] at h0, h⟩
  rw [hPersEmp, sep_emp]
  refine ⟨w.regs, w.live, w.rm, w.addrs, w.dsRest, w.dsCapBytes,
    w.nd, w.qnd, w.disjHQ, w.domH, w.domQ, w.delLen, w.delLe,
    by have hlo := w.liveObjs; omega,
    w.cap0, w.capPos,
    fun p o hpo =>
      have hw := w.objWf p o hpo
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩,
    fun p => by
      rw [w.liveDom p]
      simp only [AllocMap.empty, reduceCtorEq, exists_false, false_or],
    by dsimp only [LkDecodeZoneData.mem] at hwmem; unfold lkDelStackMem at hwmem
       framecalc using hwmem⟩

/-- Canonical `<= std3` axioms (`LkAxiomIsCanonStd3 av`) directly inhabit
`SF-3b`'s `SfDeclPolicyOn LkAxiomIsCanonStd3 env lkenv (.axDecl av)` for EVERY `(env, lkenv)`! -/
theorem sfDeclPolicyOn_of_canonStd3_ax {av : LkAxiomVal} (hav : LkAxiomIsCanonStd3 av)
    (env : Spec.VEnv) (lkenv : LkEnv) :
    SfDeclPolicyOn LkAxiomIsCanonStd3 env lkenv (.axDecl av) where
  canon_ax_sound := fun av' h' => lkAxiomIsCanonStd3_implies_std3DeclPolicy h' env lkenv
  ax_ok := fun av' heq => by injection heq with h; subst h; exact hav
  non_ax_ok := fun h => absurd rfl (h av)

/-- Non-axiom declarations satisfying `SfPhase1DeclPolicy` directly inhabit
`SfDeclPolicyOn LkAxiomIsCanonStd3 env lkenv decl`! -/
theorem sfDeclPolicyOn_of_nonAx {env : Spec.VEnv} {lkenv : LkEnv} {decl : LkDecl}
    (hne : ∀ av, decl ≠ .axDecl av) (hp : SfPhase1DeclPolicy env lkenv decl) :
    SfDeclPolicyOn LkAxiomIsCanonStd3 env lkenv decl where
  canon_ax_sound := fun _ h => lkAxiomIsCanonStd3_implies_std3DeclPolicy h env lkenv
  ax_ok := fun av heq => absurd heq (hne av)
  non_ax_ok := fun _ => hp

/-- Stream-level `SF-1a` → `SF-3b` policy constructor (`SfStreamPolicyOn LkAxiomIsCanonStd3`). -/
theorem sfStreamPolicyOn_canonStd3_of_forall {ds : List LkDecl}
    (hall : ∀ d ∈ ds,
      (∃ av, d = .axDecl av ∧ LkAxiomIsCanonStd3 av) ∨
      ((∀ av, d ≠ .axDecl av) ∧ ∀ (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv),
        WFStd3B (fun k => k ≤ 8) bud env → WFStd3StdHooks env →
        TrEnvStd3 lkenv env → EnvFreshAligned lkenv env →
        SfPhase1DeclPolicy env lkenv d))
    (lkenv0 : LkEnv) (env0 : Spec.VEnv) :
    SfStreamPolicyOn LkAxiomIsCanonStd3 lkenv0 env0 ds :=
  sfStreamPolicyOn_of_forall (fun d hd bud lkenv env hwf hsh htr hal => by
    rcases hall d hd with ⟨av, rfl, hav⟩ | ⟨hne, hp⟩
    · exact sfDeclPolicyOn_of_canonStd3_ax hav env lkenv
    · exact sfDeclPolicyOn_of_nonAx hne (hp bud lkenv env hwf hsh htr hal)) lkenv0 env0

/-- **End-to-End `SF-1a` → `SF-3b` Compiled `lk_sf_check_canon_std3_axiom` Policy WP
(`LkTwoZoneInv` + `lkDecodeBridgeEnv` → `SfDeclPolicyOn LkAxiomIsCanonStd3`):**
whenever compiled `lk_sf_check_canon_std3_axiom(ciO)` returns `1#32`, `ci = .axInfo av` with
`LkAxiomIsCanonStd3 av` AND `SfDeclPolicyOn LkAxiomIsCanonStd3 env lkenv (.axDecl av)` for ALL
`(env, lkenv)`! -/
theorem lk_sf_check_canon_std3_axiom_heapOnly_policy_wp
    {rt ciO : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm : (LkTwoZoneInv rt H LkPersistMap.empty ⋆ F) m)
    (hmpz : ∀ p e mpAlloc mpSize mpD limbs lcap,
      H p = some e → e.pay = .mpz mpAlloc mpSize mpD limbs lcap →
      limbs.length < 2 ^ 31 ∧ mpAlloc.toNat < 2 ^ 31)
    (hci : ci.Realizes H LkPersistMap.empty ciO)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ av : LkAxiomVal, ci = .axInfo av ∧ LkAxiomIsCanonStd3 av ∧
        ∀ (env : Spec.VEnv) (lkenv : LkEnv),
          SfDeclPolicyOn LkAxiomIsCanonStd3 env lkenv (.axDecl av)) →
      (∀ av : LkAxiomVal, ci = .axInfo av → LkAxiomIsCanonStd3 av →
        (∀ u ∈ av.toConstantVal.levelParams, (lkNameToRo u).depth ≤ 64) → r = 1#32) →
      Q (r, ()) m) :
    Func.wp lkDecodeBridgeEnv lk_sf_check_canon_std3_axiom.body (ciO, ()) m Q X := by
  have ⟨_, hsatEx⟩ := sat_split_b lkDecodeBridgeEnv_sat
  exact lk_sf_check_canon_std3_axiom_heapOnly_wp lkDecodeBridgeEnv
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    (has_of_mem_b hsatEx (by mem_br2 lkDecodeBridgeExtraSpecs))
    hm hmpz hci fun r h01 hs hc => hQ r h01
      (fun hr => let ⟨av, hciEq, hav, _⟩ := hs hr
        ⟨av, hciEq, hav, sfDeclPolicyOn_of_canonStd3_ax hav⟩) hc

/-- **Direct `lkDecodeModel` → `SF-3b` `SfDeclPolicyOn` Compiled WP:**
runs `lk_sf_check_canon_std3_axiom.body` directly on `lkDecodeModel.inv rt (H, AllocMap.empty)`
and delivers `SfDeclPolicyOn LkAxiomIsCanonStd3`! -/
theorem lk_sf_check_canon_std3_axiom_decodeModel_policy_wp
    {rt ciO : BitVec 64} {H : LkHeapMap} {roots : Bag} {F : Mem 64 → Prop}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm : (lkDecodeModel.inv rt (H, AllocMap.empty) roots ⋆ F) m)
    (hci : lkDecodeModel.denCinfo (H, AllocMap.empty) ciO ci)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ av : LkAxiomVal, ci = .axInfo av ∧ LkAxiomIsCanonStd3 av ∧
        ∀ (env : Spec.VEnv) (lkenv : LkEnv),
          SfDeclPolicyOn LkAxiomIsCanonStd3 env lkenv (.axDecl av)) →
      (∀ av : LkAxiomVal, ci = .axInfo av → LkAxiomIsCanonStd3 av →
        (∀ u ∈ av.toConstantVal.levelParams, (lkNameToRo u).depth ≤ 64) → r = 1#32) →
      Q (r, ()) m) :
    Func.wp lkDecodeBridgeEnv lk_sf_check_canon_std3_axiom.body (ciO, ()) m Q X := by
  dsimp only [lkDecodeModel, DecodeModel.denCinfo] at hm hci
  obtain ⟨m1, m2, hu, hd, hinv, hF⟩ := sep_iff.mp hm
  obtain ⟨htz, hmpz⟩ := lkDecodeInv_emptyRaw_to_twoZoneInv hinv
  exact lk_sf_check_canon_std3_axiom_heapOnly_policy_wp
    (sep_iff.mpr ⟨m1, m2, hu, hd, htz, hF⟩)
    (fun p e ma ms md ls lc ho hp =>
      have h := hmpz p e ma ms md ls lc ho hp; ⟨h.1, h.2.1⟩)
    hci.2 hQ

/-! ## 5. Concrete Positive Finite-`Mem 64` Non-Vacuity Witnesses -/

private theorem bytes_replicate_zero_split (p : BitVec 64) {n1 n2 : Nat}
    (hfit : n1 + n2 ≤ 2 ^ 64) :
    bytes p (List.replicate (n1 + n2) 0) =
      (bytes p (List.replicate n1 0) ⋆ bytes (p + BitVec.ofNat 64 n1) (List.replicate n2 0)) := by
  have hsp := univ_bytes_split_at p (List.replicate (n1 + n2) 0) n1
    (by simp) (by simp; omega)
  have ht : (List.replicate (n1 + n2) (0 : UInt8)).take n1 = List.replicate n1 0 := by
    rw [List.take_replicate, Nat.min_eq_left (by omega)]
  have hd : (List.replicate (n1 + n2) (0 : UInt8)).drop n1 = List.replicate n2 0 := by
    rw [List.drop_replicate]; simp
  rw [ht, hd] at hsp; exact hsp

private theorem cell64_zero_eq_bytes8 (p : BitVec 64) :
    cell64 p 0#64 = bytes p (List.replicate 8 0) := by
  unfold cell64 bytes; rfl

private theorem array64_replicate_zero_eq_bytes (p : BitVec 64) :
    ∀ (n : Nat), n * 8 ≤ 2 ^ 64 →
      array64 p (List.replicate n 0#64) = bytes p (List.replicate (n * 8) 0)
  | 0, _ => by simp only [List.replicate_zero, array64, Nat.zero_mul, bytes_nil]
  | k + 1, hfit => by
    simp only [List.replicate_succ, array64, Nat.succ_mul]
    rw [cell64_zero_eq_bytes8, array64_replicate_zero_eq_bytes (p + 8) k (by omega)]
    have hsp := bytes_replicate_zero_split p (n1 := 8) (n2 := k * 8) (by omega)
    rw [show 8 + k * 8 = k * 8 + 8 by omega] at hsp
    exact hsp.symm

private theorem empty_lkDecodeInv_witness (rt : BitVec 64) :
    lkDecodeInv rt (LkHeapMap.empty, AllocMap.empty) bagEmpty ((List.replicate 1600 0).At rt) := by
  let stMh : MultiHeapState :=
    { active := 0, heaps := List.replicate 64 0#64, bases := List.replicate 64 0#64
    , ends := List.replicate 64 0#64, regs := [] }
  have hwfMh : stMh.Wf := by
    refine ⟨by decide, by decide, by decide, by decide, fun _ => rfl, fun h => by simp [stMh] at h,
      fun i j hi => by simp [stMh] at hi, fun i hi => by simp [stMh] at hi⟩
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }
  let w0 : LkDecodeZoneData rt LkHeapMap.empty LkHeapMap.empty [] AllocMap.empty 0 AllocMap.empty :=
    { regs := [], live := AllocMap.empty, rm := rm0, addrs := [], dsRest := [], dsCapBytes := 0
    , nd := List.nodup_nil, qnd := List.nodup_nil, disjHQ := fun _ => Or.inl rfl
    , domH := fun _ => by simp [LkHeapMap.empty], domQ := fun _ => by simp [LkHeapMap.empty]
    , delLen := rfl, delLe := Nat.le_refl 0, liveObjs := rfl
    , cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := fun h => absurd h (Nat.lt_irrefl 0)
    , rawInLive := fun _ _ h => by simp [AllocMap.empty] at h
    , popInLive := fun _ _ h => by simp [AllocMap.empty] at h
    , rawDisj := fun _ _ h => by simp [AllocMap.empty] at h
    , rawDisjPop := fun _ _ _ => rfl
    , objWf := fun _ _ h => by rcases h with h | h <;> simp [LkHeapMap.empty] at h
    , mpzWf := fun _ _ _ _ _ _ _ h => by rcases h with h | h <;> simp [LkHeapMap.empty] at h
    , liveDom := fun _ => by simp [AllocMap.empty, LkHeapMap.empty, rm0] }
  refine ⟨w0, fun _ h => by simp [bagEmpty] at h, fun _ _ h => by simp [LkHeapMap.empty] at h,
    fun _ _ h => by simp [LkHeapMap.empty] at h, ?_⟩
  have h1600 : bytes rt (List.replicate 1600 0) ((List.replicate 1600 0).At rt) := rfl
  have hsplit : bytes rt (List.replicate 1600 0) =
      (bytes rt (List.replicate 8 0) ⋆ bytes (rt + 8#64) (List.replicate 8 0) ⋆
       bytes (rt + 16#64) (List.replicate 512 0) ⋆ bytes (rt + 528#64) (List.replicate 512 0) ⋆
       bytes (rt + 1040#64) (List.replicate 512 0) ⋆ bytes (rt + 1552#64) (List.replicate 8 0) ⋆
       bytes (rt + 1560#64) (List.replicate 8 0) ⋆ bytes (rt + 1568#64) (List.replicate 8 0) ⋆
       bytes (rt + 1576#64) (List.replicate 8 0) ⋆ bytes (rt + 1584#64) (List.replicate 8 0) ⋆
       bytes (rt + 1592#64) (List.replicate 8 0)) := by
    have s0 := bytes_replicate_zero_split rt (n1 := 8) (n2 := 1592) (by decide)
    have s1 := bytes_replicate_zero_split (rt + 8#64) (n1 := 8) (n2 := 1584) (by decide)
    have s2 := bytes_replicate_zero_split (rt + 16#64) (n1 := 512) (n2 := 1072) (by decide)
    have s3 := bytes_replicate_zero_split (rt + 528#64) (n1 := 512) (n2 := 560) (by decide)
    have s4 := bytes_replicate_zero_split (rt + 1040#64) (n1 := 512) (n2 := 48) (by decide)
    have s5 := bytes_replicate_zero_split (rt + 1552#64) (n1 := 8) (n2 := 40) (by decide)
    have s6 := bytes_replicate_zero_split (rt + 1560#64) (n1 := 8) (n2 := 32) (by decide)
    have s7 := bytes_replicate_zero_split (rt + 1568#64) (n1 := 8) (n2 := 24) (by decide)
    have s8 := bytes_replicate_zero_split (rt + 1576#64) (n1 := 8) (n2 := 16) (by decide)
    have s9 := bytes_replicate_zero_split (rt + 1584#64) (n1 := 8) (n2 := 8) (by decide)
    rw [show rt + 8#64 + 8#64 = rt + 16#64 by rw [BitVec.add_assoc]; rfl] at s1
    rw [show rt + 16#64 + 512#64 = rt + 528#64 by rw [BitVec.add_assoc]; rfl] at s2
    rw [show rt + 528#64 + 512#64 = rt + 1040#64 by rw [BitVec.add_assoc]; rfl] at s3
    rw [show rt + 1040#64 + 512#64 = rt + 1552#64 by rw [BitVec.add_assoc]; rfl] at s4
    rw [show rt + 1552#64 + 8#64 = rt + 1560#64 by rw [BitVec.add_assoc]; rfl] at s5
    rw [show rt + 1560#64 + 8#64 = rt + 1568#64 by rw [BitVec.add_assoc]; rfl] at s6
    rw [show rt + 1568#64 + 8#64 = rt + 1576#64 by rw [BitVec.add_assoc]; rfl] at s7
    rw [show rt + 1576#64 + 8#64 = rt + 1584#64 by rw [BitVec.add_assoc]; rfl] at s8
    rw [show rt + 1584#64 + 8#64 = rt + 1592#64 by rw [BitVec.add_assoc]; rfl] at s9
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]; ac_rfl
  rw [hsplit] at h1600
  have hmh : (mheapMem rt stMh ⋆ lkRtMetaMem rt rm0) ((List.replicate 1600 0).At rt) := by
    unfold mheapMem lkRtMetaMem; dsimp only [stMh, rm0, regionsMem]
    simp only [List.length_nil, cell64_zero_eq_bytes8,
      array64_replicate_zero_eq_bytes _ 64 (by decide), sep_emp]
    framecalc using h1600
  dsimp only [LkDecodeZoneData.mem, w0, lkDelStackMem, lkHeapObjsMem]
  simp only [rm0, ↓reduceIte, sep_emp]
  exact sep_mono (fun _ h => ⟨stMh, hwfMh, rfl, rfl, h⟩) hmh

/-- **Positive Finite-`Mem 64` Non-Vacuity Witness (1/2) — Live `LKSF` Stream `sfStreamDefP0`:**
exhibits a concrete finite memory `m0 : Mem 64` inhabiting `lkDecodeModel.inv` + `bytes filePtr
sfStreamDefP0` + output slots `outDeclsPtr`/`outNPtr`, AND proves that compiled
`lk_sf_decode_file.body` executes non-vacuously under `lkDecodeBridgeEnv` delivering the exact
`SfDecodeFileContract` postcondition with `sfDecodeFilePure sfStreamDefP0 = some [defP0Decl]`! -/
theorem nv_lkDecodeModel_defP0_witness :
    ∃ (rt filePtr outDeclsPtr outNPtr : BitVec 64) (m0 : Mem 64),
      rt ≠ 0#64 ∧ filePtr ≠ 0#64 ∧ outDeclsPtr ≠ 0#64 ∧ outNPtr ≠ 0#64 ∧
      sfDecodeFilePure sfStreamDefP0 = some [defP0Decl] ∧
      univDecodeFilePure sfStreamDefP0 = some [defP0Decl] ∧
      (lkDecodeModel.inv rt (LkHeapMap.empty, AllocMap.empty) bagEmpty ⋆
        bytes filePtr sfStreamDefP0 ⋆ cell64 outDeclsPtr 0#64 ⋆ cell64 outNPtr 0#64) m0 ∧
      Func.wp lkDecodeBridgeEnv lk_sf_decode_file.body
        (rt, filePtr, BitVec.ofNat 64 sfStreamDefP0.length, outDeclsPtr, outNPtr, ()) m0
        (fun (drc, ()) m' =>
          drc = 0#32 →
            ∃ (ds : List LkDecl) (declsPtr : BitVec 64) (ptrs : List (BitVec 64))
              (H0 : LkHeapMap) (F0 : Mem 64 → Prop),
              ds = [defP0Decl] ∧
              sfDecodeFilePure sfStreamDefP0 = some ds ∧
              SfDeclsLiveIn ptrs ds H0 ∧
              (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m')
        (fun _ _ _ _ => False) := by
  let rt : BitVec 64 := 0x10000#64
  let filePtr : BitVec 64 := rt + 1600#64
  let outDeclsPtr : BitVec 64 := filePtr + BitVec.ofNat 64 sfStreamDefP0.length
  let outNPtr : BitVec 64 := outDeclsPtr + 8#64
  let allBs : List UInt8 := List.replicate 1600 0 ++ sfStreamDefP0 ++ List.replicate 16 0
  let m0 : Mem 64 := allBs.At rt
  have hall : bytes rt allBs m0 := rfl
  have hlenF : sfStreamDefP0.length < 1000 := by decide
  have hsp1 := univ_bytes_split_at rt allBs 1600
    (by simp only [allBs, List.length_append, List.length_replicate]; omega)
    (by simp only [allBs, List.length_append, List.length_replicate]; omega)
  have htk1 : allBs.take 1600 = List.replicate 1600 0 := by
    dsimp only [allBs]; rw [List.append_assoc, List.take_left' (List.length_replicate ..)]
  have hdr1 : allBs.drop 1600 = sfStreamDefP0 ++ List.replicate 16 0 := by
    dsimp only [allBs]; rw [List.append_assoc, List.drop_left' (List.length_replicate ..)]
  rw [htk1, hdr1] at hsp1
  have hsp2 := univ_bytes_split_at filePtr (sfStreamDefP0 ++ List.replicate 16 0)
    sfStreamDefP0.length
    (by simp only [List.length_append, List.length_replicate]; omega)
    (by simp only [List.length_append, List.length_replicate]; omega)
  rw [List.take_left' rfl, List.drop_left' rfl] at hsp2
  have hsp3 := bytes_replicate_zero_split outDeclsPtr (n1 := 8) (n2 := 8) (by decide)
  rw [← cell64_zero_eq_bytes8, ← cell64_zero_eq_bytes8] at hsp3
  rw [hsp1, hsp2, hsp3] at hall
  have hOutDNe : outDeclsPtr ≠ 0#64 := by
    intro h
    have htn := congrArg BitVec.toNat h
    simp only [outDeclsPtr, filePtr, rt, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x10000#64 : BitVec 64).toNat = 0x10000 from rfl,
      show (1600#64 : BitVec 64).toNat = 1600 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl] at htn
    omega
  have hOutNNe : outNPtr ≠ 0#64 := by
    intro h
    have htn := congrArg BitVec.toNat h
    simp only [outNPtr, outDeclsPtr, filePtr, rt, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x10000#64 : BitVec 64).toNat = 0x10000 from rfl,
      show (1600#64 : BitVec 64).toNat = 1600 from rfl,
      show (8#64 : BitVec 64).toNat = 8 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl] at htn
    omega
  have hm0 : (lkDecodeModel.inv rt (LkHeapMap.empty, AllocMap.empty) bagEmpty ⋆
      bytes filePtr sfStreamDefP0 ⋆ cell64 outDeclsPtr 0#64 ⋆ cell64 outNPtr 0#64) m0 := by
    have hinv : (lkDecodeModel.inv rt (LkHeapMap.empty, AllocMap.empty) bagEmpty ⋆
        (bytes filePtr sfStreamDefP0 ⋆
          (cell64 outDeclsPtr 0#64 ⋆ cell64 outNPtr 0#64))) m0 :=
      sep_mono (fun _ h => h ▸ empty_lkDecodeInv_witness rt) hall
    framecalc using hinv
  have hwp := lk_sf_decode_file_body_sound (rt := rt) (filePtr := filePtr)
    (outDeclsPtr := outDeclsPtr) (outNPtr := outNPtr) (bs := sfStreamDefP0) (m := m0)
    (Q := fun _ _ => True) (by omega) ⟨_, by framecalc using hm0⟩
    ⟨by decide, by decide, hOutDNe, hOutNNe,
     sfStreamDefP0, (LkHeapMap.empty, AllocMap.empty), bagEmpty, 0#64, 0#64, emp,
     by omega, rfl, by rw [sep_emp]; exact hm0,
     fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
  refine ⟨rt, filePtr, outDeclsPtr, outNPtr, m0,
    by decide, by decide, hOutDNe, hOutNNe,
    sfDecodeFilePure_defP0,
    (univDecodeFilePure_eq_sfDecodeFilePure sfStreamDefP0).trans sfDecodeFilePure_defP0, hm0,
    wp_conseq (fun _ _ _ _ _ _ _ h => h) (fun ⟨drc, ⟨⟩⟩ m' h => ?_) (fun _ _ _ _ h => h) _ _ hwp⟩
  intro hdrc
  obtain ⟨ds, dp, ptrs, H0, F0, hsf, _, _, hlive, hmem⟩ := h.2 hdrc
  rw [sfDecodeFilePure_defP0, Option.some.injEq] at hsf
  exact ⟨ds, dp, ptrs, H0, F0, hsf.symm, hsf ▸ sfDecodeFilePure_defP0, hlive, hmem⟩

/-- **Positive Non-Vacuity Witness (2/2) — Canonical `propext` Axiom → `SfDeclPolicyOn`:**
exhibits the exact canonical `propext` `LkAxiomVal` inhabiting `LkAxiomIsCanonStd3`,
`SfDeclPolicyOn LkAxiomIsCanonStd3`, and `SfStreamPolicyOn LkAxiomIsCanonStd3`! -/
theorem nv_canonStd3_propext_policy_witness :
    ∃ av : LkAxiomVal,
      LkAxiomIsCanonStd3 av ∧
      (∀ (env : Spec.VEnv) (lkenv : LkEnv),
        SfDeclPolicyOn LkAxiomIsCanonStd3 env lkenv (.axDecl av)) ∧
      (∀ (lkenv0 : LkEnv) (env0 : Spec.VEnv),
        SfStreamPolicyOn LkAxiomIsCanonStd3 lkenv0 env0 [.axDecl av]) := by
  let pNm : LkName := .str .anonymous "propext".toUTF8.toList
  let iffNm : LkName := .str .anonymous "Iff".toUTF8.toList
  let eqNm : LkName := .str .anonymous "Eq".toUTF8.toList
  let aNm : LkName := .str .anonymous "a".toUTF8.toList
  let bNm : LkName := .str .anonymous "b".toUTF8.toList
  let propE : LkExpr := .sort .zero
  let ty : LkExpr :=
    .forallE aNm propE
      (.forallE bNm propE
        (.forallE .anonymous (.app (.app (.const iffNm []) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const eqNm [.succ .zero]) propE) (.bvar 2)) (.bvar 1))
          .default)
        .implicit)
      .implicit
  let av : LkAxiomVal := ⟨⟨pNm, [], ty⟩, false⟩
  have hav : LkAxiomIsCanonStd3 av :=
    ⟨rfl, Or.inl ⟨rfl, rfl, ⟨aNm, bNm, .anonymous, .implicit, .implicit, .default, rfl⟩⟩⟩
  refine ⟨av, hav, sfDeclPolicyOn_of_canonStd3_ax hav,
    sfStreamPolicyOn_canonStd3_of_forall fun d hd => by
      simp only [List.mem_singleton] at hd; subst hd; exact Or.inl ⟨av, rfl, hav⟩⟩

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lk_sf_decode_file_live_wp
#assert_std3 lk_sf_decode_file_contract
#assert_std3 lk_sf_decode_file_body_sound
#assert_std3 lk_sf_decode_mode_v_blob_live_wp
#assert_std3 decodeModeVSpecs_inc_finish_obstruction
#assert_std3 decodeModeVSpecs_inc_setUnsafe_obstruction
#assert_std3 lkDecodeInv_emptyRaw_to_twoZoneInv
#assert_std3 sfDeclPolicyOn_of_canonStd3_ax
#assert_std3 sfDeclPolicyOn_of_nonAx
#assert_std3 sfStreamPolicyOn_canonStd3_of_forall
#assert_std3 lk_sf_check_canon_std3_axiom_heapOnly_policy_wp
#assert_std3 lk_sf_check_canon_std3_axiom_decodeModel_policy_wp
#assert_std3 nv_lkDecodeModel_defP0_witness
#assert_std3 nv_canonStd3_propext_policy_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
