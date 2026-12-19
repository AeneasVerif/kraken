/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total-Safety Discharge of `lk_env_add_decl` Across All 7 Declaration Kinds
(`SingleFile/UnivDeclStepTotalSafeAddDeclHelpers`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` discharge of `SfAddDeclStepTotalSafe` for real compiled `lk_env_add_decl`
(`lkEnvAddDeclExtSpec`) over `lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv`:
1. `SfAddDeclLeafTotalSafe`: minimal 3-leaf Layer-1 total-safety contract for
   `lk_expr_check_structural`, `lk_env_update_clean_single`, and `lk_env_add_quot` (explicitly
   handling BOTH `quotInit = false` and `quotInit = true` and arbitrary `rm.delCap ≥ 0`, with ZERO
   `ExtraLivePinSafe` on raw buffers and ZERO universal `Frame` stealing `lkDelStackMem`).
2. Complete read-only `LkTwoZoneCtor` / `Live*In` discharge helpers (`lkObjTagSpec`,
   `lkFieldGetSpec`, `lkCtorGetSpec`, `lkScalarU8GetSpec`, `lkList{Head,Tail}Spec`,
   `lkCheckDupUnivParamsSpec`, `lkNameListEqSpec`, `lkCheckNoMVarNoFVarSpec`,
   `lkCheckNoLooseBVarsSpec`).
3. Uniform `SfAdRunMem` step transitions for ALL 5 TC callbacks (`check`, `ensure_sort`, `is_prop`,
   `is_def_eq`, `add_inductive`), `lean__env_store_const`, `lean__check_constant_val`,
   `lean__check_val_has_type`, `lk_env_rollback_mutual`, and ALL 7 declaration handlers
   (`.axDecl`, `.defnDecl` [safe + unsafe rollback], `.thmDecl`, `.opaqueDecl`, `.quotDecl`
   [`decl = 9#64`], `.mutualDefnDecl` [hdr + add + body + rollback], `.inductDecl`), proving
   `sfAddDeclStepTotalSafe_of_core_leaf`! -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclHelpers

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec.Slab LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.ExprMap Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.QuotProofs Env.ProofsDecl Env.ProofsUpstreamBase
open Env.ProofsEnv hiding lkCinfoKindSpec_mono
open Env.AddDecl Env.AddDeclProofs
open Kernel Wp Wp2 FullWpCanon FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeTcAd
open UnivDeclStepTotalSafeAddDeclBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeAddDeclHelpers leaked arch imports: {arch.toList}"

public section

private theorem mem_of_sep_l_ad {A B : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (h : (A ⋆ B) m) (hq : ∀ mA, A mA → q ∈ mA) : q ∈ m :=
  sep_mem_of_left h hq

theorem mem_of_sep_r_ad {A B : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (h : (A ⋆ B) m) (hq : ∀ mB, B mB → q ∈ mB) : q ∈ m :=
  sep_mem_of_left (sep_cast h (sep_comm _ _)) hq

private theorem cell64_mem_base_ad {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) : a ∈ m :=
  region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem lkDecodeInv_obj_sep_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {o : LkHeapObj}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (ho : st.1 p = some o) :
    ∃ F : Mem 64 → Prop, (o.atPtr p ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp hm
  have hmem : p ∈ w.addrs := (w.domH p).mp ⟨o, ho⟩
  have hcomb : (lkHeapObjsMem st.1 w.addrs ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
    have t : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    unfold LkDecodeZoneData.mem at t; fperm t
  have go : ∀ {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop},
      p ∈ addrs → (lkHeapObjsMem st.1 addrs ⋆ F0) m → ∃ F, (o.atPtr p ⋆ F) m := by
    intro addrs; induction addrs with
    | nil => intro _ hp; cases hp
    | cons a as ih =>
      intro F0 hp h0; dsimp only [lkHeapObjsMem] at h0
      rcases List.mem_cons.mp hp with rfl | htl
      · rw [ho] at h0; exact ⟨lkHeapObjsMem st.1 as ⋆ F0, by fperm h0⟩
      · cases hma : st.1 a with
        | none =>
          rw [hma] at h0
          obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h0
          obtain ⟨_, _, _, _, hFalse, _⟩ := sep_iff.mp hF
          exact False.elim hFalse
        | some oa =>
          rw [hma] at h0
          exact ih htl (by fperm h0 : (lkHeapObjsMem st.1 as ⋆ (oa.atPtr a ⋆ F0)) m)
  exact go hmem hcomb

private theorem array64_getElem_sep_ad :
    ∀ {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {R : Mem 64 → Prop} {m : Mem 64},
      (hi : i < xs.length) → xs.length * 8 < 2 ^ 64 →
      (array64 base xs ⋆ R) m →
      ∃ F, (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ F) m
  | _, [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | base, x :: xs, 0, R, m, _, _, hm => by
    simp only [array64, Nat.zero_mul, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
      List.getElem_cons_zero] at hm ⊢
    exact ⟨array64 (base + 8#64) xs ⋆ R, by fperm hm⟩
  | base, x :: xs, i + 1, R, m, hi, hfit, hm => by
    simp only [array64] at hm
    have hi' : i < xs.length := by simp at hi; omega
    have hfit' : xs.length * 8 < 2 ^ 64 := by simp at hfit; omega
    obtain ⟨F, hF⟩ := array64_getElem_sep_ad hi' hfit' (by fperm hm :
      (array64 (base + 8#64) xs ⋆ (cell64 base x ⋆ R)) m)
    have haddr : base + 8#64 + BitVec.ofNat 64 (i * 8) = base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (8#64 : BitVec 64).toNat = 8 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : i * 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 + i * 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (i + 1) * 8 < 2 ^ 64)]
      omega
    rw [haddr] at hF; exact ⟨F, hF⟩

private theorem bytes_u64_prefix_sep_ad (p v : BitVec 64) (tail : List UInt8)
    (hlen : 8 + tail.length < 2 ^ 64) :
    bytes p (scalarToBytes i64 v ++ tail) =
      (cell64 p v ⋆ bytes (p + 8#64) tail) := by
  have hlenS : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hsp := Mem.At_append_sep (scalarToBytes i64 v) tail p (by omega)
  rw [hlenS] at hsp; exact hsp

private theorem lkDecodeInv_ctor_sep_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hc : LkTwoZoneCtor st.1 LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ o : LkHeapObj,
      st.1 p = some o ∧ o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc ∧ 8 + objs.length * 8 + sc.length ≤ o.hdr.csSz.toNat ∧
      objs.length < 256 ∧ 8 + objs.length * 8 + sc.length < 2 ^ 64 ∧
      ∃ F : Mem 64 → Prop,
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
         bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ F) m := by
  rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp0, _⟩⟩
  · obtain ⟨F0, hF0⟩ := lkDecodeInv_obj_sep_ad hm ho
    obtain ⟨_, _, _, _, ⟨w, _, _, _, _⟩, _⟩ := sep_iff.mp hm
    have hcs := (w.objWf p o (Or.inl ho)).2.2.2.2.2.2.1 objs sc hpay
    have hothLt : objs.length < 256 := hoth ▸ o.hdr.other.isLt
    have hcsLt : o.hdr.csSz.toNat < 65536 := o.hdr.csSz.isLt
    dsimp only [LkHeapObj.atPtr] at hF0; rw [hpay] at hF0; dsimp only [LkObjPayload.atPtr] at hF0
    exact ⟨hpNe, hpNs, o, ho, htag, hoth, hpay, hcs.1, hothLt, by omega, _, by fperm hF0⟩
  · cases hp0

private theorem liveExprIn_ctor_data_ad {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) :
    ∃ (tag : Nat) (objs : List (BitVec 64)) (tail : List UInt8),
      tag ≤ 11 ∧ objs.length ≤ 4 ∧ tail.length ≤ 1 ∧
      LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 e.data ++ tail) := by
  cases e with
  | bvar _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨0, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | fvar _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨1, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | mvar _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨2, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | sort _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨3, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | const _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact ⟨4, [a, b], [], by decide, by simp, by decide, by simpa using hc⟩
  | app _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact ⟨5, [a, b], [], by decide, by simp, by decide, by simpa using hc⟩
  | lam _ _ _ bi =>
    rcases h with ⟨a, b, c, hc, _⟩
    exact ⟨6, [a, b, c], [bi.toU8.toNat.toUInt8], by decide, by simp, by simp, hc⟩
  | forallE _ _ _ bi =>
    rcases h with ⟨a, b, c, hc, _⟩
    exact ⟨7, [a, b, c], [bi.toU8.toNat.toUInt8], by decide, by simp, by simp, hc⟩
  | letE _ _ _ _ nd =>
    rcases h with ⟨a, b, c, d, hc, _⟩
    exact ⟨8, [a, b, c, d], [if nd then 1 else 0], by decide, by simp, by simp, hc⟩
  | lit _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨9, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | mdata _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact ⟨10, [a, b], [], by decide, by simp, by decide, by simpa using hc⟩
  | proj _ _ _ =>
    rcases h with ⟨a, b, c, hc, _⟩
    exact ⟨11, [a, b, c], [], by decide, by simp, by decide, by simpa using hc⟩

theorem lkDecodeInv_liveLps_to_upNameListAt_ad {rt : BitVec 64} {st : DecodeSt}
    {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    ∀ {xs : List LkName} {p : BitVec 64}, LiveLpsIn st.1 p xs → lkUpNameListAt m xs p
  | [], p, h => by rw [h]; dsimp only [lkUpNameListAt]; decide
  | x :: xs, p, ⟨hp, tp, hc, hx, htl⟩ => by
    obtain ⟨hpNe, hpNs, o, _, htag, hoth, _, _, _, _, F, hF⟩ := lkDecodeInv_ctor_sep_ad hm hc
    obtain ⟨F0, hF0⟩ := array64_getElem_sep_ad (xs := [hp, tp]) (i := 0) (by simp) (by simp)
      (by fperm hF)
    obtain ⟨F1, hF1⟩ := array64_getElem_sep_ad (xs := [hp, tp]) (i := 1) (by simp) (by simp)
      (by fperm hF)
    simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero] at hF0
    simp only [Nat.one_mul, List.getElem_cons_succ, List.getElem_cons_zero] at hF1
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hF1
    exact ⟨hpNs, hp, tp, F0, F1, hF0, hF1,
      lkDecodeInv_liveName_to_upNameAt hm hx,
      lkDecodeInv_liveLps_to_upNameListAt_ad hm htl⟩

theorem liveLpsIn_ne_zero_ad {H : LkHeapMap} {p : BitVec 64} {xs : List LkName}
    (h : LiveLpsIn H p xs) : p ≠ 0#64 := by
  cases xs with
  | nil => rw [h]; decide
  | cons _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

theorem lkDecode_objTag_ctor_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    {Q : Post [i32]} (htagLt : tag < 256)
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hc : LkTwoZoneCtor st.1 LkPersistMap.empty p tag objs sc)
    (hQ : Q (BitVec.ofNat 32 tag, ()) m) :
    lkObjTagSpec (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨_, hpNs, o, _, htag, _, _, _, _, _, F, hF⟩ := lkDecodeInv_ctor_sep_ad hm hc
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hpNs]; decide)]
  have hteq : o.hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨o.hdr, _, by fperm hF, by rwa [hteq]⟩

theorem lkDecode_fieldGet_ctor_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {tag idx : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    {Q : Post [i64]} (hi : idx < objs.length)
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hc : LkTwoZoneCtor st.1 LkPersistMap.empty p tag objs sc)
    (hQ : Q (objs[idx]'hi, ()) m) :
    lkFieldGetSpec idx (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, hlenLt, _, F, hF⟩ := lkDecodeInv_ctor_sep_ad hm hc
  obtain ⟨Fi, hFi⟩ := array64_getElem_sep_ad hi (by omega) (by fperm hF)
  have haddr : p + 8#64 + BitVec.ofNat 64 (idx * 8) = p + BitVec.ofNat 64 (8 + idx * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (8#64 : BitVec 64).toNat = 8 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : idx * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 + idx * 8 < 2 ^ 64)]
  rw [haddr] at hFi
  exact ⟨objs[idx]'hi, Fi, hFi, hQ⟩

theorem lkDecode_fieldGet0_ctor_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {tag : Nat} {v0 : BitVec 64} {vs : List (BitVec 64)}
    {sc : List UInt8} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hc : LkTwoZoneCtor st.1 LkPersistMap.empty p tag (v0 :: vs) sc)
    (hQ : Q (v0, ()) m) :
    lkFieldGetSpec 0 (p, ()) m Q (fun _ _ _ _ => False) :=
  lkDecode_fieldGet_ctor_ad (idx := 0) (by simp) hm hc hQ

theorem lkDecode_fieldGet1_ctor_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {tag : Nat} {v0 v1 : BitVec 64} {vs : List (BitVec 64)}
    {sc : List UInt8} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hc : LkTwoZoneCtor st.1 LkPersistMap.empty p tag (v0 :: v1 :: vs) sc)
    (hQ : Q (v1, ()) m) :
    lkFieldGetSpec 1 (p, ()) m Q (fun _ _ _ _ => False) :=
  lkDecode_fieldGet_ctor_ad (idx := 1) (by simp) hm hc hQ

theorem lkDecode_fieldGet2_ctor_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {tag : Nat} {v0 v1 v2 : BitVec 64} {vs : List (BitVec 64)}
    {sc : List UInt8} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hc : LkTwoZoneCtor st.1 LkPersistMap.empty p tag (v0 :: v1 :: v2 :: vs) sc)
    (hQ : Q (v2, ()) m) :
    lkFieldGetSpec 2 (p, ()) m Q (fun _ _ _ _ => False) :=
  lkDecode_fieldGet_ctor_ad (idx := 2) (by simp) hm hc hQ

theorem lkDecode_ctorGet0_ctor_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {tag : Nat} {v0 : BitVec 64} {vs : List (BitVec 64)}
    {sc : List UInt8} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hc : LkTwoZoneCtor st.1 LkPersistMap.empty p tag (v0 :: vs) sc)
    (hQ : Q (v0, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, F, hF⟩ := lkDecodeInv_ctor_sep_ad hm hc
  simp only [array64] at hF
  dsimp only [lkCtorGetSpec]
  rw [show (BitVec.setWidth 64 (0#32) <<< 3) = 0#64 by decide, BitVec.add_zero]
  exact ⟨v0, _, by fperm hF, hQ⟩

theorem lkDecode_scalarU8_ctor_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {tag : Nat} {objs : List (BitVec 64)} {b : UInt8}
    {Q : Post [i32]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hc : LkTwoZoneCtor st.1 LkPersistMap.empty p tag objs [b])
    (hQ : Q (b.toBitVec.setWidth 32, ()) m) :
    lkScalarU8GetSpec (objs.length * 8) (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, F, hF⟩ := lkDecodeInv_ctor_sep_ad hm hc
  rw [univ_bytes_singleton_eq_cell] at hF
  exact ⟨b.toBitVec, _, by fperm hF, hQ⟩

private theorem lkDecode_checkNoMVarNoFVar_ad {rt e : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {eV : LkExpr} {Q : Post [i32]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (he : LiveExprIn st.1 e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoMVarNoFVarSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨tag, objs, tail, htagLe, hlenLe, htailLe, hc⟩ := liveExprIn_ctor_data_ad he
  obtain ⟨heNe, heNs, o, _, htag, hoth, _, hcs, _, _, F, hF⟩ := lkDecodeInv_ctor_sep_ad hm hc
  dsimp only [lkCheckNoMVarNoFVarSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨o.hdr, _, by fperm hF, ?_⟩
  by_cases ht2 : o.hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2]; exact hQ _
  rw [ite_eq_right ht2]
  have hng : (11#32 : BitVec 32).ult (o.hdr.tag.setWidth 32) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth,
      show (11#32 : BitVec 32).toNat = 11 from rfl]
    have hlt8 : o.hdr.tag.toNat < 256 := o.hdr.tag.isLt
    rw [Nat.mod_eq_of_lt (by omega), htag]; omega
  rw [hng]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hge16 : ¬ (o.hdr.csSz.toNat < 16 + o.hdr.other.toNat * 8) := by
    simp only [List.length_append, scalarToBytes_length, show i64.bytes = 8 from rfl] at hcs; omega
  rw [ite_eq_right hge16]
  rw [bytes_u64_prefix_sep_ad _ _ _ (by omega)] at hF
  have haddr : e + BitVec.ofNat 64 (8 + objs.length * 8) =
      e + 8#64 + (o.hdr.other.setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, show (8#64 : BitVec 64).toNat = 8 from rfl]
    have hlt8 : o.hdr.other.toNat < 256 := o.hdr.other.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hoth]
    simp only [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : objs.length < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega : objs.length * 2 ^ 3 < 2 ^ 64)]
  rw [haddr] at hF
  exact ⟨eV.data, _, by fperm hF, hQ _⟩

private theorem lkDecode_checkNoLooseBVars_ad {rt e : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {eV : LkExpr} {Q : Post [i32]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (he : LiveExprIn st.1 e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨tag, objs, tail, htagLe, hlenLe, htailLe, hc⟩ := liveExprIn_ctor_data_ad he
  obtain ⟨heNe, heNs, o, _, htag, hoth, _, hcs, _, _, F, hF⟩ := lkDecodeInv_ctor_sep_ad hm hc
  dsimp only [lkCheckNoLooseBVarsSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨o.hdr, _, by fperm hF, ?_⟩
  by_cases ht0 :
      o.hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (o.hdr.tag.setWidth 32) = true
  · rw [ite_eq_left ht0]; exact hQ _
  rw [ite_eq_right ht0]
  have hge16 : ¬ (o.hdr.csSz.toNat < 16 + o.hdr.other.toNat * 8) := by
    simp only [List.length_append, scalarToBytes_length, show i64.bytes = 8 from rfl] at hcs; omega
  rw [ite_eq_right hge16]
  rw [bytes_u64_prefix_sep_ad _ _ _ (by omega)] at hF
  have haddr : e + BitVec.ofNat 64 (8 + objs.length * 8) =
      e + 8#64 + (o.hdr.other.setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, show (8#64 : BitVec 64).toNat = 8 from rfl]
    have hlt8 : o.hdr.other.toNat < 256 := o.hdr.other.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hoth]
    simp only [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : objs.length < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega : objs.length * 2 ^ 3 < 2 ^ 64)]
  rw [haddr] at hF
  exact ⟨eV.data, _, by fperm hF, hQ _⟩

theorem ops_add48_ne_zero_ad {st : DecodeSt} {opsRaw : BitVec 64} {oCap : Nat}
    (hl : lkDecodeModel.rawLive st opsRaw 56 oCap) : opsRaw + 48#64 ≠ 0#64 := fun hz => by
  have hge := hl.2.2.1; have hfit := hl.2.2.2.2
  have h := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem reach_ctor_child_ad {H : LkHeapMap} {R : BitVec 64 → Prop} {p q : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hR : HeapReach H R p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hq : q ∈ objs) :
    HeapReach H R q :=
  TwoZoneReach.step hR (Or.inl ⟨tag, objs, sc, hc, hq⟩)

theorem liveDefnVal_mono_on_ad {S : BitVec 64 → Prop} {H1 H2 : LkHeapMap}
    (hle : LkHeapLeOn S H1 H2) (hcl : HeapClosed H1 S) {p : BitVec 64} (hS : S p)
    {dv : LkDefinitionVal} (hd : dv.Realizes H1 LkPersistMap.empty p) :
    dv.Realizes H2 LkPersistMap.empty p := by
  have hpNe : p ≠ 0#64 := by
    rcases dv with ⟨cv, val, hints, saf, all⟩
    rcases hd with ⟨_, _, _, _, hc, _⟩; exact hc.1
  exact (lkDecodeDenNz_mono_on (st := (H1, (fun _ => none : RawMap)))
    (st' := (H2, (fun _ => none : RawMap)))
    hle hcl hS (v := .defnVal dv) ⟨hpNe, hd⟩).2

theorem liveDefnList_mono_on_ad {S : BitVec 64 → Prop} {H1 H2 : LkHeapMap}
    (hle : LkHeapLeOn S H1 H2) (hcl : HeapClosed H1 S) :
    ∀ {vs : List LkDefinitionVal} {p : BitVec 64}, S p →
      LkListRealizes H1 LkPersistMap.empty (LkDefinitionVal.Realizes H1 LkPersistMap.empty) vs p →
      LkListRealizes H2 LkPersistMap.empty (LkDefinitionVal.Realizes H2 LkPersistMap.empty) vs p
  | [], _, _, h => h
  | _ :: _, _, hS, ⟨hp, tp, hc, hdv, htl⟩ =>
    ⟨hp, tp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hS hc,
     liveDefnVal_mono_on_ad hle hcl (hcl _ _ hS (Or.inl ⟨_, _, _, hc, List.mem_cons_self⟩)) hdv,
     liveDefnList_mono_on_ad hle hcl
       (hcl _ _ hS (Or.inl ⟨_, _, _, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)) htl⟩

private theorem sf3bAdCode_of_adCb {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState)
    {f : Fn} (hf : f ∈ lkSfAdCbSrc_fns) {p : BitVec 64}
    (haddr : ro.codeAddr f.name = some p) {S : Spec f.as f.rs}
    (hhas : (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has f.name S)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost} (hs : S xs m Q X) :
    sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro p f.as f.rs xs m Q X :=
  Or.inl ⟨f, hf, rfl, rfl, haddr, hhas xs m Q X hs⟩


attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain lkSfAllocTcSpec lkSfFreeTcSpec lkSfSyncCtxEnvSpec
  lkTcStateClearCachesExtSpec lkTcDestroyExtSpec lkSfAdAddInductiveSpec lkSfAdAddInductiveRunSpec

private theorem envMem_base_in_ad {st : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    {m : Mem 64} (hEnv : sfSafeEnvInv st envRaw d) (hm : d.mem st envRaw m) : envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact mem_of_sep_l_ad hm.2.2 fun _ hE => mem_of_sep_l_ad hE fun _ hE =>
      mem_of_sep_l_ad hE fun _ hE => mem_of_sep_l_ad hE fun _ hE =>
      mem_of_sep_l_ad hE fun _ hE => mem_of_sep_l_ad hE fun _ hE =>
      mem_of_sep_l_ad hE fun _ hE => mem_of_sep_l_ad hE fun _ hc => cell64_mem_base_ad hc
  · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hm
    unfold lkEnvFullMem lkEnvStructMem at hm
    exact mem_of_sep_l_ad hm.2.2 fun _ hE => mem_of_sep_l_ad hE fun _ hE =>
      mem_of_sep_l_ad hE fun _ hE => mem_of_sep_l_ad hE fun _ hE =>
      mem_of_sep_l_ad hE fun _ hE => mem_of_sep_l_ad hE fun _ hE =>
      mem_of_sep_l_ad hE fun _ hE => mem_of_sep_l_ad hE fun _ hE =>
      mem_of_sep_l_ad hE fun _ hE => mem_of_sep_l_ad hE fun _ hc => cell64_mem_base_ad hc

private theorem liveNameIn_ne_zero_ad {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem liveCInfoIn_ne_zero_ad {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : p ≠ 0#64 := by
  cases ci with
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _
  | inductInfo _ | ctorInfo _ | recInfo _ =>
    rcases h with ⟨_, hc, _⟩; exact hc.1

theorem lkSfCtxMem_eq_sfCtxMem_ad (p st hooks mrd fuel : BitVec 64) (lastErr pad : BitVec 32) :
    lkSfCtxMem p st hooks mrd fuel lastErr pad = sfCtxMem p st hooks mrd fuel lastErr pad := rfl

/-! ## 1. Minimal 3-Leaf Layer-1 Total-Safety Contract (`SfAddDeclLeafTotalSafe`) -/

/-- Minimal Layer-1 total-safety contract for the 3 deep DAG helpers called by `lkAddDecl_fns`
(`lk_expr_check_structural`, `lk_env_update_clean_single`, `lk_env_add_quot`), parameterized over
arbitrary `lkDecodeModel.inv` + `sfSafeEnvInv` (arbitrary `rm.delCap ≥ 0`, both `quotInit = false`
and `quotInit = true`, ZERO `ExtraLivePinSafe` on raw buffers, ZERO universal `Frame`). -/
structure SfAddDeclLeafTotalSafe (Γ1 : Env) (rt : BitVec 64) where
  S_st   : Spec [i64, i64] [i32]
  S_upd  : Spec [i64, i64, i64, i64] [i32]
  S_quot : Spec [i64, i64, i64] [i32]
  hStM   : SpecMono S_st
  hUpdM  : SpecMono S_upd
  hQM    : SpecMono S_quot
  hStHas   : Γ1.Has "lk_expr_check_structural" S_st
  hUpdHas  : Γ1.Has "lk_env_update_clean_single" S_upd
  hQuotHas : Γ1.Has "lk_env_add_quot" S_quot
  hStSafe : ∀ {e : BitVec 64} {eV : LkExpr} {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop}
      {m : Mem 64} {Q : Post [i32]},
    LiveExprIn st.1 e eV →
    (lkDecodeModel.inv rt st rest ⋆ F) m →
    (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => ∀ mF, F mF → q ∈ mF) →
      (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ F) m' → Q (rc, ()) m') →
    S_st (rt, e, ()) m Q (fun _ _ _ _ => False)
  hUpdSafe : ∀ {pool envRaw ci : BitVec 64} {ciV : LkConstInfo} {envData : LkDecodeEnvData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
    sfSafeEnvInv st envRaw envData → LiveCInfoIn st.1 ci ciV →
    (lkDecodeModel.inv rt st (bagAdd envData.bag rest) ⋆ envData.mem st envRaw ⋆ F) m →
    (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag rest)) ⋆
       envData'.mem st' envRaw ⋆ F) m' → Q (rc, ()) m') →
    S_upd (rt, pool, envRaw, ci, ()) m Q (fun _ _ _ _ => False)
  hQuotSafe : ∀ {pool envRaw : BitVec 64} {envData : LkDecodeEnvData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
    sfSafeEnvInv st envRaw envData →
    (lkDecodeModel.inv rt st (bagAdd envData.bag rest) ⋆ envData.mem st envRaw ⋆ F) m →
    (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag rest)) ⋆
       envData'.mem st' envRaw ⋆ F) m' → Q (rc, ()) m') →
    S_quot (rt, pool, envRaw, ()) m Q (fun _ _ _ _ => False)

/-! ## 2. Uniform `SfAdRunMem` Context & All Callback / Helper Total-Safety Steps -/

/-- Uniform spatial & invariant state carried through every step of `lk_env_add_decl`. -/
@[expose] def SfAdRunMem {ro : RoState} (rt envRaw stRaw ctxRaw opsRaw : BitVec 64)
    (addrs : SfAdCbAddrs ro) (rest : Bag) (F_out : Mem 64 → Prop)
    (st : DecodeSt) (ex : Bag) (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
    (le errSlot : BitVec 32) (m : Mem 64) : Prop :=
  sfSafeEnvInv st envRaw envData ∧ sfSafeTcInv st stRaw envRaw tcData ∧
  (lkDecodeModel.inv rt st (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) ⋆
   envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
   lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
   lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
     errSlot 0#32 ⋆ F_out) m

/-- Raw-pointer preservation predicate carried across `SfAdRunMem` steps. -/
@[expose] def SfAdKeep (envRaw stRaw ctxRaw opsRaw : BitVec 64) (F_out : Mem 64 → Prop) :
    BitVec 64 → Prop :=
  fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨ ∀ mF, F_out mF → q ∈ mF

theorem sfAdKeep_of_ctx_ops_F {envRaw stRaw ctxRaw opsRaw : BitVec 64}
    {ro : RoState} {addrs : SfAdCbAddrs ro} {F_out : Mem 64 → Prop}
    (q : BitVec 64) (hq : SfAdKeep envRaw stRaw ctxRaw opsRaw F_out q) :
    q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨
      ∀ mF, (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
        cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
        cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) mF → q ∈ mF := by
  rcases hq with rfl | rfl | rfl | rfl | hF
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
      mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
      mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
      mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hc => cell64_mem_base_ad hc))
  · exact Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_r_ad hM hF))

theorem sfAdKeep_of_env_F {envRaw stRaw ctxRaw opsRaw : BitVec 64}
    {ro : RoState} {addrs : SfAdCbAddrs ro} {st : DecodeSt} {tcData : LkDecodeTcStateData}
    {rt : BitVec 64} {le errSlot : BitVec 32} {F_out : Mem 64 → Prop}
    (q : BitVec 64) (hq : SfAdKeep envRaw stRaw ctxRaw opsRaw F_out q) :
    q = envRaw ∨ ∀ mF, (tcData.mem st stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
        errSlot 0#32 ⋆ F_out) mF → q ∈ mF := by
  rcases hq with rfl | rfl | rfl | rfl | hF
  · exact Or.inl rfl
  · exact Or.inr fun _ hM => mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
      mem_of_sep_l_ad hM fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hc => cell64_mem_base_ad hc
  · exact Or.inr fun _ hM => mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
      mem_of_sep_r_ad hM fun _ hC => by
      unfold lkSfCtxMem at hC
      exact mem_of_sep_l_ad hC fun _ hC => mem_of_sep_l_ad hC fun _ hC =>
        mem_of_sep_l_ad hC fun _ hC => mem_of_sep_l_ad hC fun _ hC =>
        mem_of_sep_l_ad hC fun _ hc => cell64_mem_base_ad hc
  · exact Or.inr fun _ hM => mem_of_sep_l_ad hM fun _ hM => mem_of_sep_r_ad hM fun _ hO => by
      unfold lkAddDeclTcOpsMem at hO
      exact mem_of_sep_l_ad hO fun _ hO => mem_of_sep_l_ad hO fun _ hO =>
        mem_of_sep_l_ad hO fun _ hO => mem_of_sep_l_ad hO fun _ hO =>
        mem_of_sep_l_ad hO fun _ hO => mem_of_sep_l_ad hO fun _ hO =>
        mem_of_sep_l_ad hO fun _ hc => cell64_mem_base_ad hc
  · exact Or.inr fun _ hM => mem_of_sep_r_ad hM hF

theorem sfAd_lift_td_mem_ad {st st' : DecodeSt} {rt envRaw stRaw ctxRaw opsRaw : BitVec 64}
    {ro : RoState} {addrs : SfAdCbAddrs ro} {tcData : LkDecodeTcStateData}
    {le errSlot : BitVec 32} {F_out : Mem 64 → Prop} {roots : Bag}
    (hp : LkDecodePreservesOn st st' roots
      (fun q => q = envRaw ∨ ∀ mF, (tcData.mem st stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
          errSlot 0#32 ⋆ F_out) mF → q ∈ mF)) :
    ∀ mx, tcData.mem st stRaw rt 0#64 envRaw mx → tcData.mem st' stRaw rt 0#64 envRaw mx := by
  have hMapIn : ∀ {d0 : LkDecodeExprMapData} {a : BitVec 64}, d0.es ≠ 0#64 →
      ∀ m0, d0.mem st a m0 → d0.es ∈ m0 := fun {d0 a} hne _ hm0 => by
    unfold LkDecodeExprMapData.mem at hm0; rw [ite_eq_right hne] at hm0
    cases htk : d0.tokEs with
    | none => rw [htk] at hm0; exact False.elim hm0
    | some sz =>
      rw [htk] at hm0; rcases hm0 with ⟨hsl, hfit, hlv, hms⟩
      refine sep_mem_of_left (by fperm hms :
        ((lkExprMapSlotsMem d0.es d0.slots ⋆
          lkDecodeModel.rawSlack d0.es (d0.cap.toNat * 24) sz) ⋆
          TypeChecker.EngineWpState.lkExprMapMem a d0.es d0.cap d0.len) _) fun _ hS => ?_
      exact lkDecodeRawLive_region_mem_base hlv (sep_mono (fun _ hs => by
        have hr := lkExprMapSlotsMem_to_region_tc d0.slots (by omega) hs; rwa [hsl] at hr) hS)
  have hPsetIn : ∀ {d0 : LkDecodeExprPsetData} {a : BitVec 64}, d0.es ≠ 0#64 →
      ∀ m0, d0.mem st a m0 → d0.es ∈ m0 := fun {d0 a} hne _ hm0 => by
    unfold LkDecodeExprPsetData.mem at hm0; rw [ite_eq_right hne] at hm0
    cases htk : d0.tokEs with
    | none => rw [htk] at hm0; exact False.elim hm0
    | some sz =>
      rw [htk] at hm0; rcases hm0 with ⟨hsl, hfit, hlv, hms⟩
      refine sep_mem_of_left (by fperm hms :
        ((lkExprPsetSlotsMem d0.es d0.slots ⋆
          lkDecodeModel.rawSlack d0.es (d0.cap.toNat * 32) sz) ⋆
          TypeChecker.EngineWpState.lkExprPsetMem a d0.es d0.cap d0.len) _) fun _ hS => ?_
      exact lkDecodeRawLive_region_mem_base hlv (sep_mono (fun _ hs => by
        have hr := lkExprPsetSlotsMem_to_region_tc d0.slots (by omega) hs; rwa [hsl] at hr) hS)
  have hTofF : ∀ {q : BitVec 64}, (∀ mT, tcData.mem st stRaw rt 0#64 envRaw mT → q ∈ mT) →
      q = envRaw ∨ ∀ mF, (tcData.mem st stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
          errSlot 0#32 ⋆ F_out) mF → q ∈ mF := fun hq =>
    Or.inr fun _ hM => mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
      mem_of_sep_l_ad hM hq
  refine (lkDecode_td_env_mono_of_raw (st := st) (st' := st') (rt := rt) (pool := 0#64)
    (envRaw := envRaw) (stRaw := stRaw) (envData := LkDecodeEnvData.empty) (td := tcData)
    hp.2 ⟨
      fun h => hTofF fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_r_ad hT (hMapIn h),
      fun h => hTofF fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_r_ad hT (hMapIn h),
      fun h => hTofF fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_r_ad hT (hMapIn h),
      fun h => hTofF fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_r_ad hT (hMapIn h),
      fun h => hTofF fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_l_ad hT fun _ hT => mem_of_sep_r_ad hT (hMapIn h),
      fun h => hTofF fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
          mem_of_sep_r_ad hT (hPsetIn h),
      fun h => hTofF fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact mem_of_sep_l_ad hT fun _ hT => mem_of_sep_r_ad hT (hPsetIn h),
      fun h => absurd rfl h⟩).1

private theorem exprMapMem_mono_ad {st st' : DecodeSt} {d : LkDecodeExprMapData} {a : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st a m) : d.mem st' a m := by
  unfold LkDecodeExprMapData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some sz => rw [htk] at hm; exact ⟨hm.1, hm.2.1, hRaw _ _ _ hm.2.2.1, hm.2.2.2⟩

private theorem exprPsetMem_mono_ad {st st' : DecodeSt} {d : LkDecodeExprPsetData} {a : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st a m) : d.mem st' a m := by
  unfold LkDecodeExprPsetData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some sz => rw [htk] at hm; exact ⟨hm.1, hm.2.1, hRaw _ _ _ hm.2.2.1, hm.2.2.2⟩

theorem envMem_mono_ad {st st' : DecodeSt} {d : LkDecodeEnvData} {envRaw : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st envRaw m) : d.mem st' envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some sz => rw [htk] at hm; exact ⟨hm.1, hRaw _ _ _ hm.2.1, hm.2.2⟩

theorem tcMem_mono_ad {st st' : DecodeSt} {d : LkDecodeTcStateData}
    {stRaw rt pool envRaw : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st stRaw rt pool envRaw m) : d.mem st' stRaw rt pool envRaw m := by
  unfold LkDecodeTcStateData.mem at hm ⊢
  have h1 := sep_mono (fun _ => exprMapMem_mono_ad (d := d.c0) (a := stRaw + 40#64) hRaw)
    (by fperm hm)
  have h2 := sep_mono (fun _ => exprMapMem_mono_ad (d := d.c1) (a := stRaw + 64#64) hRaw)
    (by fperm h1)
  have h3 := sep_mono (fun _ => exprMapMem_mono_ad (d := d.c2) (a := stRaw + 88#64) hRaw)
    (by fperm h2)
  have h4 := sep_mono (fun _ => exprMapMem_mono_ad (d := d.c3) (a := stRaw + 112#64) hRaw)
    (by fperm h3)
  have h5 := sep_mono (fun _ => exprMapMem_mono_ad (d := d.c4) (a := stRaw + 136#64) hRaw)
    (by fperm h4)
  have h6 := sep_mono (fun _ => exprPsetMem_mono_ad (d := d.s0) (a := stRaw + 160#64) hRaw)
    (by fperm h5)
  have h7 := sep_mono (fun _ => exprPsetMem_mono_ad (d := d.s1) (a := stRaw + 184#64) hRaw)
    (by fperm h6)
  fperm h7

private theorem sfAd_lift_env_mem_ad {st st' : DecodeSt} {envRaw : BitVec 64}
    {envData : LkDecodeEnvData} {Keep : BitVec 64 → Prop}
    (hEnv : sfSafeEnvInv st envRaw envData)
    (hRaw : ∀ p sz tk, Keep p →
      lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    (hK : envData.es ≠ 0#64 → Keep envData.es) :
    ∀ mx, envData.mem st envRaw mx → envData.mem st' envRaw mx := fun _ hE => by
  unfold LkDecodeEnvData.mem at hE ⊢
  by_cases hes : envData.es = 0#64
  · rw [ite_eq_left hes] at hE ⊢; exact hE
  · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hE ⊢
    exact ⟨hE.1, hRaw _ _ _ (hK hes) hE.2.1, hE.2.2⟩

private theorem sfAd_tcCheck_step {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw e lps : BitVec 64}
    {safety le errSlot : BitVec 32} {eV : LkExpr} {lpsV : List LkName}
    {addrs : SfAdCbAddrs ro} {rest ex : Bag} {F_out : Mem 64 → Prop}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData} {st : DecodeSt} {m : Mem 64}
    {Q : Post [.bool, i64, i32]}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : opsRaw + 48#64 ≠ 0#64)
    (hE : LiveExprIn st.1 e eV) (hER : HeapReach st.1 (fun q => 0 < rest q) e)
    (hLps : LiveLpsIn st.1 lps lpsV) (hLR : HeapReach st.1 (fun q => 0 < rest q) lps)
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st ex envData tcData
      le errSlot m)
    (hErr : ∀ (err : BitVec 32) (st' : DecodeSt) (ex' : Bag) (tcData' : LkDecodeTcStateData)
        (errSlot' : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st' ex' envData tcData'
        le errSlot' m' → Q (false, 0#64, err, ()) m')
    (hOk : ∀ (res : BitVec 64) (eOut : LkExpr) (st' : DecodeSt) (ex' : Bag)
        (tcData' : LkDecodeTcStateData) (errSlot' : BitVec 32) (m' : Mem 64),
      res ≠ 0#64 → LiveExprIn st'.1 res eOut →
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs (bagAdd (bagSingle res) rest) F_out
        st' ex' envData tcData' le errSlot' m' → Q (true, res, 0#32, ()) m') :
    lkTcExprCallExtSpec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) 0#64 13#32
      (rt, opsRaw, envRaw, safety, e, lps, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩
  have hHas := sfCanonΓ3bPre_has_ad_check_ext deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    core.hChkM core.hChkHas
  let Rops := cell64 (opsRaw + 8#64) addrs.pES ⋆ cell64 (opsRaw + 16#64) addrs.pIP ⋆
    cell64 (opsRaw + 24#64) addrs.pDE ⋆ cell64 (opsRaw + 32#64) addrs.pAI ⋆
    cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  let R1 := lkDecodeModel.inv rt st (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) ⋆
    envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
    lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆ Rops
  refine ⟨addrs.pChk, ctxRaw, errSlot, R1,
    by rw [BitVec.add_zero]; unfold lkAddDeclTcOpsMem at hm; dsimp only [R1, Rops]; fperm hm,
    fun mw hmw => ?_⟩
  have hmw' : (lkDecodeModel.inv rt st (bagAdd tcData.bag (bagAdd envData.bag (bagAdd ex rest))) ⋆
      sfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
      tcData.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
      cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
      (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
       cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
       cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
       cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) mw := by
    have hb : bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest)) =
        bagAdd tcData.bag (bagAdd envData.bag (bagAdd ex rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [BitVec.add_zero] at hmw; dsimp only [R1, Rops] at hmw; rw [hb] at hmw
    rw [lkSfCtxMem_eq_sfCtxMem_ad] at hmw; fperm hmw
  let Q0 : Post [i64] := fun (raw, ()) m1 =>
    ∃ (err : BitVec 32) (st1 : DecodeSt) (ex1 : Bag) (td1 : LkDecodeTcStateData),
      LkDecodePreservesReach st st1 (bagAdd envData.bag (bagAdd ex rest))
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨
          ∀ mF, (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
            cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
            cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
            cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) mF → q ∈ mF) ∧
      sfSafeEnvInv st1 envRaw envData ∧ sfSafeTcInv st1 stRaw envRaw td1 ∧
      (err = 0#32 ∧ raw ≠ 0#64 → ∃ eOut, LiveExprIn st1.1 raw eOut) ∧
      (lkDecodeModel.inv rt st1
          (bagAdd ex1 (bagAdd (bagOfOptPtr raw) (bagAdd td1.bag
            (bagAdd envData.bag (bagAdd ex rest))))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
       td1.mem st1 stRaw rt 0#64 envRaw ⋆ envData.mem st1 envRaw ⋆
       cell (t := i32) (opsRaw + 48#64) err ⋆
       (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
        cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
        cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1
  refine ⟨Q0, sf3bAdCode_of_adCb modeV ro (f := lk_sf_ad_check) (by simp [lkSfAdCbSrc_fns])
      addrs.hChk hHas ?_, fun raw m1 ⟨err, st1, ex1, td1, hp1, hEnv1, hTc1, hOut1, hm1⟩ => ?_⟩
  · exact sfSafeTc_adCheck_step core hrtNe hCtxNe hOutNe hEnv hTc
      (fun st' hle => liveExprIn_mono_on hle (heapClosed_reach st.1 _)
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hER) hE)
      (fun st' hle => (lkDecodeDenNz_mono_on (st := st) (st' := st') hle (heapClosed_reach st.1 _)
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hLR)
        (v := .nameList lpsV) ⟨liveLpsIn_ne_zero_ad hLps, hLps⟩).2)
      (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hER)
      (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hLR)
      hmw' fun r err st1 ex1 td1 m1 hp1 hEnv1 hTc1 hOut1 hm1 =>
        ⟨err, st1, ex1, td1, hp1, hEnv1, hTc1, hOut1, hm1⟩
  · have hp1R : LkDecodePreservesReach st st1 rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
      hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
        (fun q hq => sfAdKeep_of_ctx_ops_F q hq)
    refine ⟨err, _, by fperm hm1, ?_⟩
    by_cases hfail : err ≠ 0#32 ∨ raw = 0#64
    · rw [ite_eq_left hfail]
      by_cases hraw : raw ≠ 0#64
      · rw [ite_eq_left hraw]
        have hb : bagAdd ex1 (bagAdd (bagOfOptPtr raw) (bagAdd td1.bag
              (bagAdd envData.bag (bagAdd ex rest)))) =
            bagAdd (bagSingle raw) (bagAdd (bagAdd ex1 ex)
              (bagAdd envData.bag (bagAdd td1.bag rest))) := by
          unfold bagOfOptPtr; rw [ite_eq_right hraw]; funext q; dsimp only [bagAdd]; omega
        rw [hb] at hm1
        refine ⟨st1, bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd td1.bag rest)), _,
          by fperm hm1, fun _ st2 ex2 m2 hp2 hle2 hm2 => ?_⟩
        have hwf2 : LkHeapWf st2.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm2)).2.2.1
        have hEnv2 : sfSafeEnvInv st2 envRaw envData :=
          sfSafeEnvInv_preserve hEnv1
            (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
              (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))) hwf2
        have hTc2 : sfSafeTcInv st2 stRaw envRaw td1 :=
          sfSafeTcInv_preserve hTc1
            (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
              (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))
        have h1 := sep_mono (fun _ => tcMem_mono_ad (d := td1) (stRaw := stRaw) (rt := rt)
          (pool := 0#64) (envRaw := envRaw) hp2.2) (by fperm hm2)
        have h2 := sep_mono (fun _ => envMem_mono_ad (d := envData) (envRaw := envRaw) hp2.2)
          (by fperm h1)
        have hb2 : bagAdd ex2 (bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd td1.bag rest))) =
            bagAdd (bagAdd ex2 (bagAdd ex1 ex)) (bagAdd envData.bag (bagAdd td1.bag rest)) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hb2] at h2
        have hp12 : LkDecodePreservesReach st1 st2 rest
            (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
          ⟨LkDecodePreservesOn.of_preservesRoots
            (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))),
           fun p o hp ho => hle2 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho⟩
        exact hErr _ st2 (bagAdd ex2 (bagAdd ex1 ex)) td1 err m2 (hp1R.trans hp12)
          ⟨hEnv2, hTc2, by
            rw [← lkSfCtxMem_eq_sfCtxMem_ad] at h2; unfold lkAddDeclTcOpsMem; fperm h2⟩
      · rw [ite_eq_right hraw]
        have hraw0 : raw = 0#64 := Classical.not_not.mp hraw
        have hb : bagAdd ex1 (bagAdd (bagOfOptPtr raw) (bagAdd td1.bag
              (bagAdd envData.bag (bagAdd ex rest)))) =
            bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd td1.bag rest)) := by
          rw [hraw0]; unfold bagOfOptPtr; simp only [↓reduceIte]
          funext q; dsimp only [bagAdd, bagEmpty]; omega
        rw [hb] at hm1
        exact hErr _ st1 (bagAdd ex1 ex) td1 err m1 hp1R
          ⟨hEnv1, hTc1, by
          rw [← lkSfCtxMem_eq_sfCtxMem_ad] at hm1; unfold lkAddDeclTcOpsMem; fperm hm1⟩
    · rw [ite_eq_right hfail]
      have herr0 : err = 0#32 := Classical.not_not.mp fun h => hfail (Or.inl h)
      have hrawNe : raw ≠ 0#64 := fun h => hfail (Or.inr h)
      obtain ⟨eOut, hEout⟩ := hOut1 ⟨herr0, hrawNe⟩
      have hb : bagAdd ex1 (bagAdd (bagOfOptPtr raw) (bagAdd td1.bag
            (bagAdd envData.bag (bagAdd ex rest)))) =
          bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd td1.bag
            (bagAdd (bagSingle raw) rest))) := by
        unfold bagOfOptPtr; rw [ite_eq_right hrawNe]; funext q; dsimp only [bagAdd]; omega
      rw [hb] at hm1
      exact hOk raw eOut st1 (bagAdd ex1 ex) td1 err m1 hrawNe hEout hp1R
        ⟨hEnv1, hTc1, by
          rw [← lkSfCtxMem_eq_sfCtxMem_ad] at hm1; unfold lkAddDeclTcOpsMem; fperm hm1⟩

private theorem sfAd_tcEnsureSort_step {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw se oe : BitVec 64}
    {safety le errSlot : BitVec 32} {seV oeV : LkExpr}
    {addrs : SfAdCbAddrs ro} {rest ex : Bag} {F_out : Mem 64 → Prop}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData} {st : DecodeSt} {m : Mem 64}
    {Q : Post [.bool, i64, i32]}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : opsRaw + 48#64 ≠ 0#64)
    (hSe : LiveExprIn st.1 se seV) (hSeR : HeapReach st.1 (fun q => 0 < rest q) se)
    (hOe : LiveExprIn st.1 oe oeV) (hOeR : HeapReach st.1 (fun q => 0 < rest q) oe)
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st ex envData tcData
      le errSlot m)
    (hErr : ∀ (err : BitVec 32) (st' : DecodeSt) (ex' : Bag) (tcData' : LkDecodeTcStateData)
        (errSlot' : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st' ex' envData tcData'
        le errSlot' m' → Q (false, 0#64, err, ()) m')
    (hOk : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (tcData' : LkDecodeTcStateData)
        (errSlot' : BitVec 32) (m' : Mem 64),
      res ≠ 0#64 →
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs (bagAdd (bagSingle res) rest) F_out
        st' ex' envData tcData' le errSlot' m' → Q (true, res, 0#32, ()) m') :
    lkTcExprCallExtSpec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) 8#64 7#32
      (rt, opsRaw, envRaw, safety, se, oe, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩
  have hHas := sfCanonΓ3bPre_has_ad_ensure_sort_ext deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    core.hEsM core.hEsHas
  let Rops := cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 16#64) addrs.pIP ⋆
    cell64 (opsRaw + 24#64) addrs.pDE ⋆ cell64 (opsRaw + 32#64) addrs.pAI ⋆
    cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  let R1 := lkDecodeModel.inv rt st (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) ⋆
    envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
    lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆ Rops
  refine ⟨addrs.pES, ctxRaw, errSlot, R1,
    by unfold lkAddDeclTcOpsMem at hm; dsimp only [R1, Rops]; fperm hm, fun mw hmw => ?_⟩
  have hmw' : (lkDecodeModel.inv rt st (bagAdd tcData.bag (bagAdd envData.bag (bagAdd ex rest))) ⋆
      sfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
      tcData.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
      cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
      (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
       cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
       cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
       cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) mw := by
    have hb : bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest)) =
        bagAdd tcData.bag (bagAdd envData.bag (bagAdd ex rest)) := by
      funext q; dsimp only [bagAdd]; omega
    dsimp only [R1, Rops] at hmw; rw [hb] at hmw; rw [lkSfCtxMem_eq_sfCtxMem_ad] at hmw; fperm hmw
  let Q0 : Post [i64] := fun (raw, ()) m1 =>
    ∃ (err : BitVec 32) (st1 : DecodeSt) (ex1 : Bag) (td1 : LkDecodeTcStateData),
      LkDecodePreservesReach st st1 (bagAdd envData.bag (bagAdd ex rest))
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨
          ∀ mF, (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
            cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
            cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
            cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) mF → q ∈ mF) ∧
      sfSafeEnvInv st1 envRaw envData ∧ sfSafeTcInv st1 stRaw envRaw td1 ∧
      (lkDecodeModel.inv rt st1
          (bagAdd ex1 (bagAdd (bagOfOptPtr raw) (bagAdd td1.bag
            (bagAdd envData.bag (bagAdd ex rest))))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
       td1.mem st1 stRaw rt 0#64 envRaw ⋆ envData.mem st1 envRaw ⋆
       cell (t := i32) (opsRaw + 48#64) err ⋆
       (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
        cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
        cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1
  refine ⟨Q0, sf3bAdCode_of_adCb modeV ro (f := lk_sf_ad_ensure_sort) (by simp [lkSfAdCbSrc_fns])
      addrs.hES hHas ?_, fun raw m1 ⟨err, st1, ex1, td1, hp1, hEnv1, hTc1, hm1⟩ => ?_⟩
  · exact sfSafeTc_adEnsureSort_step core hrtNe hCtxNe hOutNe hEnv hTc
      (fun st' hle => liveExprIn_mono_on hle (heapClosed_reach st.1 _)
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hSeR) hSe)
      (fun st' hle => liveExprIn_mono_on hle (heapClosed_reach st.1 _)
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hOeR) hOe)
      (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hSeR)
      (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hOeR)
      hmw' fun r err st1 ex1 td1 m1 hp1 hEnv1 hTc1 _ hm1 =>
        ⟨err, st1, ex1, td1, hp1, hEnv1, hTc1, hm1⟩
  · have hp1R : LkDecodePreservesReach st st1 rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
      hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
        (fun q hq => sfAdKeep_of_ctx_ops_F q hq)
    refine ⟨err, _, by fperm hm1, ?_⟩
    by_cases hfail : err ≠ 0#32 ∨ raw = 0#64
    · rw [ite_eq_left hfail]
      by_cases hraw : raw ≠ 0#64
      · rw [ite_eq_left hraw]
        have hb : bagAdd ex1 (bagAdd (bagOfOptPtr raw) (bagAdd td1.bag
              (bagAdd envData.bag (bagAdd ex rest)))) =
            bagAdd (bagSingle raw) (bagAdd (bagAdd ex1 ex)
              (bagAdd envData.bag (bagAdd td1.bag rest))) := by
          unfold bagOfOptPtr; rw [ite_eq_right hraw]; funext q; dsimp only [bagAdd]; omega
        rw [hb] at hm1
        refine ⟨st1, bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd td1.bag rest)), _,
          by fperm hm1, fun _ st2 ex2 m2 hp2 hle2 hm2 => ?_⟩
        have hwf2 : LkHeapWf st2.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm2)).2.2.1
        have hEnv2 : sfSafeEnvInv st2 envRaw envData :=
          sfSafeEnvInv_preserve hEnv1
            (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
              (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))) hwf2
        have hTc2 : sfSafeTcInv st2 stRaw envRaw td1 :=
          sfSafeTcInv_preserve hTc1
            (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
              (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))
        have h1 := sep_mono (fun _ => tcMem_mono_ad (d := td1) (stRaw := stRaw) (rt := rt)
          (pool := 0#64) (envRaw := envRaw) hp2.2) (by fperm hm2)
        have h2 := sep_mono (fun _ => envMem_mono_ad (d := envData) (envRaw := envRaw) hp2.2)
          (by fperm h1)
        have hb2 : bagAdd ex2 (bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd td1.bag rest))) =
            bagAdd (bagAdd ex2 (bagAdd ex1 ex)) (bagAdd envData.bag (bagAdd td1.bag rest)) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hb2] at h2
        have hp12 : LkDecodePreservesReach st1 st2 rest
            (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
          ⟨LkDecodePreservesOn.of_preservesRoots
            (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))),
           fun p o hp ho => hle2 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho⟩
        exact hErr _ st2 (bagAdd ex2 (bagAdd ex1 ex)) td1 err m2 (hp1R.trans hp12)
          ⟨hEnv2, hTc2, by
            rw [← lkSfCtxMem_eq_sfCtxMem_ad] at h2; unfold lkAddDeclTcOpsMem; fperm h2⟩
      · rw [ite_eq_right hraw]
        have hraw0 : raw = 0#64 := Classical.not_not.mp hraw
        have hb : bagAdd ex1 (bagAdd (bagOfOptPtr raw) (bagAdd td1.bag
              (bagAdd envData.bag (bagAdd ex rest)))) =
            bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd td1.bag rest)) := by
          rw [hraw0]; unfold bagOfOptPtr; simp only [↓reduceIte]
          funext q; dsimp only [bagAdd, bagEmpty]; omega
        rw [hb] at hm1
        exact hErr _ st1 (bagAdd ex1 ex) td1 err m1 hp1R
          ⟨hEnv1, hTc1, by
          rw [← lkSfCtxMem_eq_sfCtxMem_ad] at hm1; unfold lkAddDeclTcOpsMem; fperm hm1⟩
    · rw [ite_eq_right hfail]
      have hrawNe : raw ≠ 0#64 := fun h => hfail (Or.inr h)
      have hb : bagAdd ex1 (bagAdd (bagOfOptPtr raw) (bagAdd td1.bag
            (bagAdd envData.bag (bagAdd ex rest)))) =
          bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd td1.bag
            (bagAdd (bagSingle raw) rest))) := by
        unfold bagOfOptPtr; rw [ite_eq_right hrawNe]; funext q; dsimp only [bagAdd]; omega
      rw [hb] at hm1
      exact hOk raw st1 (bagAdd ex1 ex) td1 err m1 hrawNe hp1R
        ⟨hEnv1, hTc1, by
          rw [← lkSfCtxMem_eq_sfCtxMem_ad] at hm1; unfold lkAddDeclTcOpsMem; fperm hm1⟩

theorem sfAd_tcIsProp_step {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw ty : BitVec 64}
    {safety le errSlot : BitVec 32} {tyV : LkExpr}
    {addrs : SfAdCbAddrs ro} {rest ex : Bag} {F_out : Mem 64 → Prop}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData} {st : DecodeSt} {m : Mem 64}
    {Q : Post [.bool, .bool, i32]}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : opsRaw + 48#64 ≠ 0#64)
    (hTy : LiveExprIn st.1 ty tyV) (hTyR : HeapReach st.1 (fun q => 0 < rest q) ty)
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st ex envData tcData
      le errSlot m)
    (hCont : ∀ (ok b : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (tcData' : LkDecodeTcStateData) (errSlot' : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st' ex' envData tcData'
        le errSlot' m' → Q (ok, b, err, ()) m') :
    lkTcIsPropExtSpec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (rt, opsRaw, envRaw, safety, ty, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩
  have hHas := sfCanonΓ3bPre_has_ad_is_prop_ext deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    core.hIpM core.hIpHas
  let Rops := cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
    cell64 (opsRaw + 24#64) addrs.pDE ⋆ cell64 (opsRaw + 32#64) addrs.pAI ⋆
    cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  let R1 := lkDecodeModel.inv rt st (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) ⋆
    envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
    lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆ Rops
  refine ⟨addrs.pIP, ctxRaw, errSlot, R1,
    by unfold lkAddDeclTcOpsMem at hm; dsimp only [R1, Rops]; fperm hm, fun mw hmw => ?_⟩
  have hmw' : (lkDecodeModel.inv rt st (bagAdd tcData.bag (bagAdd envData.bag (bagAdd ex rest))) ⋆
      sfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
      tcData.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
      cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
      (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
       cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
       cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
       cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) mw := by
    have hb : bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest)) =
        bagAdd tcData.bag (bagAdd envData.bag (bagAdd ex rest)) := by
      funext q; dsimp only [bagAdd]; omega
    dsimp only [R1, Rops] at hmw; rw [hb] at hmw; rw [lkSfCtxMem_eq_sfCtxMem_ad] at hmw; fperm hmw
  let Q0 : Post [i32] := fun (r, ()) m1 =>
    ∃ (err : BitVec 32) (st1 : DecodeSt) (ex1 : Bag) (td1 : LkDecodeTcStateData),
      LkDecodePreservesReach st st1 (bagAdd envData.bag (bagAdd ex rest))
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨
          ∀ mF, (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
            cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
            cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
            cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) mF → q ∈ mF) ∧
      sfSafeEnvInv st1 envRaw envData ∧ sfSafeTcInv st1 stRaw envRaw td1 ∧
      (lkDecodeModel.inv rt st1
          (bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd ex rest)))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
       td1.mem st1 stRaw rt 0#64 envRaw ⋆ envData.mem st1 envRaw ⋆
       cell (t := i32) (opsRaw + 48#64) err ⋆
       (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
        cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
        cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1
  refine ⟨Q0, sf3bAdCode_of_adCb modeV ro (f := lk_sf_ad_is_prop) (by simp [lkSfAdCbSrc_fns])
      addrs.hIP hHas ?_, fun r m1 ⟨err, st1, ex1, td1, hp1, hEnv1, hTc1, hm1⟩ => ?_⟩
  · exact sfSafeTc_adIsProp_step core hrtNe hCtxNe hOutNe hEnv hTc
      (fun st' hle => liveExprIn_mono_on hle (heapClosed_reach st.1 _)
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hTyR) hTy)
      (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hTyR)
      hmw' fun res err st1 ex1 td1 m1 hp1 hEnv1 hTc1 hm1 =>
        ⟨err, st1, ex1, td1, hp1, hEnv1, hTc1, hm1⟩
  · have hp1R : LkDecodePreservesReach st st1 rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
      hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
        (fun q hq => sfAdKeep_of_ctx_ops_F q hq)
    have hb : bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd ex rest))) =
        bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd td1.bag rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm1
    have hRun1 : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st1 (bagAdd ex1 ex)
        envData td1 le err m1 :=
      ⟨hEnv1, hTc1, by rw [← lkSfCtxMem_eq_sfCtxMem_ad] at hm1; unfold lkAddDeclTcOpsMem; fperm hm1⟩
    refine ⟨err, _, by fperm hm1, ?_⟩
    by_cases he : err ≠ 0#32
    · rw [ite_eq_left he]; exact hCont false false err st1 (bagAdd ex1 ex) td1 err m1 hp1R hRun1
    · rw [ite_eq_right he]
      exact hCont true (decide (r ≠ 0#32)) 0#32 st1 (bagAdd ex1 ex) td1 err m1 hp1R hRun1

private theorem sfAd_tcIsDefEq_step {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw t s : BitVec 64}
    {safety le errSlot : BitVec 32} {tV sV : LkExpr}
    {addrs : SfAdCbAddrs ro} {rest ex : Bag} {F_out : Mem 64 → Prop}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData} {st : DecodeSt} {m : Mem 64}
    {Q : Post [.bool, .bool, i32]}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : opsRaw + 48#64 ≠ 0#64)
    (hT : LiveExprIn st.1 t tV) (hTR : HeapReach st.1 (fun q => 0 < rest q) t)
    (hS : LiveExprIn st.1 s sV) (hSR : HeapReach st.1 (fun q => 0 < rest q) s)
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st ex envData tcData
      le errSlot m)
    (hCont : ∀ (ok b : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (tcData' : LkDecodeTcStateData) (errSlot' : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st' ex' envData tcData'
        le errSlot' m' → Q (ok, b, err, ()) m') :
    lkTcIsDefEqExtSpec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (rt, opsRaw, envRaw, safety, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩
  have hHas := sfCanonΓ3bPre_has_ad_is_def_eq_ext deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    core.hDeqM core.hDeqHas
  let Rops := cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
    cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 32#64) addrs.pAI ⋆
    cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  let R1 := lkDecodeModel.inv rt st (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) ⋆
    envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
    lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆ Rops
  refine ⟨addrs.pDE, ctxRaw, errSlot, R1,
    by unfold lkAddDeclTcOpsMem at hm; dsimp only [R1, Rops]; fperm hm, fun mw hmw => ?_⟩
  have hmw' : (lkDecodeModel.inv rt st (bagAdd tcData.bag (bagAdd envData.bag (bagAdd ex rest))) ⋆
      sfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
      tcData.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
      cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
      (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
       cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
       cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
       cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) mw := by
    have hb : bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest)) =
        bagAdd tcData.bag (bagAdd envData.bag (bagAdd ex rest)) := by
      funext q; dsimp only [bagAdd]; omega
    dsimp only [R1, Rops] at hmw; rw [hb] at hmw; rw [lkSfCtxMem_eq_sfCtxMem_ad] at hmw; fperm hmw
  let Q0 : Post [i32] := fun (r, ()) m1 =>
    ∃ (err : BitVec 32) (st1 : DecodeSt) (ex1 : Bag) (td1 : LkDecodeTcStateData),
      LkDecodePreservesReach st st1 (bagAdd envData.bag (bagAdd ex rest))
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨
          ∀ mF, (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
            cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
            cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
            cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) mF → q ∈ mF) ∧
      sfSafeEnvInv st1 envRaw envData ∧ sfSafeTcInv st1 stRaw envRaw td1 ∧
      (lkDecodeModel.inv rt st1
          (bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd ex rest)))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
       td1.mem st1 stRaw rt 0#64 envRaw ⋆ envData.mem st1 envRaw ⋆
       cell (t := i32) (opsRaw + 48#64) err ⋆
       (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
        cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
        cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1
  refine ⟨Q0, sf3bAdCode_of_adCb modeV ro (f := lk_sf_ad_is_def_eq) (by simp [lkSfAdCbSrc_fns])
      addrs.hDE hHas ?_, fun r m1 ⟨err, st1, ex1, td1, hp1, hEnv1, hTc1, hm1⟩ => ?_⟩
  · exact sfSafeTc_adIsDefEq_step core hrtNe hCtxNe hOutNe hEnv hTc
      (fun st' hle => liveExprIn_mono_on hle (heapClosed_reach st.1 _)
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hTR) hT)
      (fun st' hle => liveExprIn_mono_on hle (heapClosed_reach st.1 _)
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hSR) hS)
      (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hTR)
      (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hSR)
      hmw' fun res err st1 ex1 td1 m1 hp1 hEnv1 hTc1 hm1 =>
        ⟨err, st1, ex1, td1, hp1, hEnv1, hTc1, hm1⟩
  · have hp1R : LkDecodePreservesReach st st1 rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
      hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
        (fun q hq => sfAdKeep_of_ctx_ops_F q hq)
    have hb : bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd ex rest))) =
        bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd td1.bag rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm1
    have hRun1 : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st1 (bagAdd ex1 ex)
        envData td1 le err m1 :=
      ⟨hEnv1, hTc1, by rw [← lkSfCtxMem_eq_sfCtxMem_ad] at hm1; unfold lkAddDeclTcOpsMem; fperm hm1⟩
    refine ⟨err, _, by fperm hm1, ?_⟩
    by_cases he : err ≠ 0#32
    · rw [ite_eq_left he]; exact hCont false false err st1 (bagAdd ex1 ex) td1 err m1 hp1R hRun1
    · rw [ite_eq_right he]
      exact hCont true (decide (r ≠ 0#32)) 0#32 st1 (bagAdd ex1 ex) td1 err m1 hp1R hRun1

theorem sfAd_decPtr_step {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw p : BitVec 64}
    {le errSlot : BitVec 32} {addrs : SfAdCbAddrs ro} {rest ex : Bag} {F_out : Mem 64 → Prop}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData} {st : DecodeSt} {m : Mem 64}
    {Q : Post [i32]}
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs (bagAdd (bagSingle p) rest) F_out
      st ex envData tcData le errSlot m)
    (hCont : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st' ex' envData tcData
        le errSlot m' → Q (rc, ()) m') :
    lkDecReachSpec (rt, p, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩
  have hb : bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag (bagAdd (bagSingle p) rest))) =
      bagAdd (bagSingle p) (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb] at hm
  refine ⟨st, bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest)), _, by fperm hm,
    fun rc st1 ex1 m1 hp1 hle1 hm1 => ?_⟩
  have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
  have hEnv1 : sfSafeEnvInv st1 envRaw envData :=
    sfSafeEnvInv_preserve hEnv
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
        (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))) hwf1
  have hTc1 : sfSafeTcInv st1 stRaw envRaw tcData :=
    sfSafeTcInv_preserve hTc
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
        (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))
  have h1 := sep_mono (fun _ => tcMem_mono_ad (d := tcData) (stRaw := stRaw) (rt := rt)
    (pool := 0#64) (envRaw := envRaw) hp1.2) (by fperm hm1)
  have h2 := sep_mono (fun _ => envMem_mono_ad (d := envData) (envRaw := envRaw) hp1.2)
    (by fperm h1)
  have hb2 : bagAdd ex1 (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) =
      bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd tcData.bag rest)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb2] at h2
  exact hCont rc st1 (bagAdd ex1 ex) m1
    ⟨LkDecodePreservesOn.of_preservesRoots
      (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))),
     fun p o hp ho => hle1 p o (heapReach_mono_roots
      (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho⟩
    ⟨hEnv1, hTc1, by fperm h2⟩

theorem sfAd_envStoreConst_step {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw ci : BitVec 64}
    {le errSlot : BitVec 32} {ciV : LkConstInfo} {addrs : SfAdCbAddrs ro} {rest ex : Bag}
    {F_out : Mem 64 → Prop} {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData}
    {st : DecodeSt} {m : Mem 64} {Q : Post [.bool, i32]}
    {Γ1 : Env} (leaf : SfAddDeclLeafTotalSafe Γ1 rt) (hrtNe : rt ≠ 0#64)
    (hCi : LiveCInfoIn st.1 ci ciV) (hCiR : HeapReach st.1 (fun q => 0 < rest q) ci)
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st ex envData tcData
      le errSlot m)
    (hCont : ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st' ex' envData' tcData
        le errSlot m' → Q (ok, err, ()) m') :
    lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) leaf.S_upd
      (rt, 0#64, envRaw, ci, 1#32, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩
  dsimp only [lkEnvStoreConstSpec]
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  have hb0 : bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest)) =
      bagAdd envData.bag (bagAdd ex (bagAdd tcData.bag rest)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb0] at hm
  refine sfSafeEnv_addConst_step hrtNe hEnv hCi (by fperm hm :
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd ex (bagAdd tcData.bag rest))) ⋆
       envData.mem st envRaw ⋆
       (tcData.mem st stRaw rt 0#64 envRaw ⋆ lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
          errSlot 0#32 ⋆ F_out)) m)
    fun rc st1 envData1 m1 hp1 hEnv1 hm1 => ?_
  have hTc1 : sfSafeTcInv st1 stRaw envRaw tcData :=
    sfSafeTcInv_preserve hTc (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
      (fun _ h => False.elim h))
  have hTdM1 := sfAd_lift_td_mem_ad (ro := ro) (addrs := addrs) (tcData := tcData)
    (le := le) (errSlot := errSlot) (F_out := F_out) hp1.1
  have hm1a : (lkDecodeModel.inv rt st1 (bagAdd envData1.bag (bagAdd ex (bagAdd tcData.bag rest))) ⋆
      envData1.mem st1 envRaw ⋆
      (tcData.mem st1 stRaw rt 0#64 envRaw ⋆ lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
         errSlot 0#32 ⋆ F_out)) m1 := by
    have h0 := sep_mono hTdM1 (by fperm hm1)
    fperm h0
  have hp1R : LkDecodePreservesReach st st1 rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
    hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      (fun q hq => sfAdKeep_of_env_F q hq)
  dsimp only; by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]
    have hb1 : bagAdd envData1.bag (bagAdd ex (bagAdd tcData.bag rest)) =
        bagAdd ex (bagAdd envData1.bag (bagAdd tcData.bag rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb1] at hm1a
    exact hCont false (lkQuotErrOfEnvRc rc) st1 ex envData1 m1 hp1R ⟨hEnv1, hTc1, by fperm hm1a⟩
  · rw [ite_eq_right hrc, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hCi1 : LiveCInfoIn st1.1 ci ciV :=
      (lkDecodeDenNz_mono_on (st := st) (st' := st1) hp1R.2 (heapClosed_reach st.1 _) hCiR
        (v := .cinfo ciV) ⟨liveCInfoIn_ne_zero_ad hCi, hCi⟩).2
    refine leaf.hUpdSafe hEnv1 hCi1 hm1a fun _ st2 ex2 envData2 m2 hp2 hEnv2 hm2 => ?_
    have hTc2 : sfSafeTcInv st2 stRaw envRaw tcData :=
      sfSafeTcInv_preserve hTc1 (hp2.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
        (fun _ h => False.elim h))
    have hTdM2 := sfAd_lift_td_mem_ad (ro := ro) (addrs := addrs) (tcData := tcData)
      (le := le) (errSlot := errSlot) (F_out := F_out) hp2.1
    have h2 := sep_mono hTdM2 (by fperm hm2)
    have hb2 : bagAdd ex2 (bagAdd envData2.bag (bagAdd ex (bagAdd tcData.bag rest))) =
        bagAdd (bagAdd ex2 ex) (bagAdd envData2.bag (bagAdd tcData.bag rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb2] at h2
    have hp2R : LkDecodePreservesReach st1 st2 rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
      hp2.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
        (fun q hq => sfAdKeep_of_env_F q hq)
    exact hCont true 0#32 st2 (bagAdd ex2 ex) envData2 m2 (hp1R.trans hp2R)
      ⟨hEnv2, hTc2, by fperm h2⟩

theorem sfAd_envErase_step {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw nmPtr : BitVec 64}
    {le errSlot : BitVec 32} {nm : LkName} {addrs : SfAdCbAddrs ro} {rest ex : Bag}
    {F_out : Mem 64 → Prop} {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData}
    {st : DecodeSt} {m : Mem 64} {Q : Post [i32]}
    (hNm : LiveNameIn st.1 nmPtr nm)
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st ex envData tcData
      le errSlot m)
    (hCont : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData)
        (m' : Mem 64),
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st' ex' envData' tcData
        le errSlot m' → Q (rc, ()) m') :
    lkEnvEraseExtSpec (rt, 0#64, envRaw, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩
  have hb0 : bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest)) =
      bagAdd envData.bag (bagAdd ex (bagAdd tcData.bag rest)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb0] at hm
  refine sfSafeEnv_erase_step hEnv hNm (by fperm hm :
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd ex (bagAdd tcData.bag rest))) ⋆
       envData.mem st envRaw ⋆
       (tcData.mem st stRaw rt 0#64 envRaw ⋆ lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
          errSlot 0#32 ⋆ F_out)) m) fun rc st1 ex1 envData1 m1 hp1 hEnv1 hm1 => ?_
  have hTc1 : sfSafeTcInv st1 stRaw envRaw tcData :=
    sfSafeTcInv_preserve hTc (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
      (fun _ h => False.elim h))
  have hTdM1 := sfAd_lift_td_mem_ad (ro := ro) (addrs := addrs) (tcData := tcData)
    (le := le) (errSlot := errSlot) (F_out := F_out) hp1.1
  have h1 := sep_mono hTdM1 (by fperm hm1)
  have hb1 : bagAdd ex1 (bagAdd envData1.bag (bagAdd ex (bagAdd tcData.bag rest))) =
      bagAdd (bagAdd ex1 ex) (bagAdd envData1.bag (bagAdd tcData.bag rest)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb1] at h1
  exact hCont rc st1 (bagAdd ex1 ex) envData1 m1
    (hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      (fun q hq => sfAdKeep_of_env_F q hq))
    ⟨hEnv1, hTc1, by fperm h1⟩

theorem sfAd_checkConstantVal_step {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw cval : BitVec 64}
    {safety le errSlot : BitVec 32} {cv : LkConstantVal}
    {addrs : SfAdCbAddrs ro} {rest ex : Bag} {F_out : Mem 64 → Prop}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData} {st : DecodeSt} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    {Γ1 : Env} (leaf : SfAddDeclLeafTotalSafe Γ1 rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hOutNe : opsRaw + 48#64 ≠ 0#64)
    (hCv : cv.Realizes st.1 LkPersistMap.empty cval)
    (hCvR : HeapReach st.1 (fun q => 0 < rest q) cval)
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st ex envData tcData
      le errSlot m)
    (hCont : ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (tcData' : LkDecodeTcStateData) (errSlot' : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st' ex' envData tcData'
        le errSlot' m' → Q (ok, err, ()) m') :
    lkLeanCheckConstantValExtSpec
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) leaf.S_st
      (rt, 0#64, envRaw, cval, safety, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩
  rcases hCv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
  have hnpR : HeapReach st.1 (fun q => 0 < rest q) np :=
    reach_ctor_child_ad hCvR hcvC List.mem_cons_self
  have hlpR : HeapReach st.1 (fun q => 0 < rest q) lp :=
    reach_ctor_child_ad hCvR hcvC (List.mem_cons_of_mem _ List.mem_cons_self)
  have htpR : HeapReach st.1 (fun q => 0 < rest q) tp :=
    reach_ctor_child_ad hCvR hcvC
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  dsimp only [lkLeanCheckConstantValExtSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hRun.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩)]
  rw [ite_eq_right hOpsNe]
  refine ⟨addrs.pChk, addrs.pES, _,
    by have hm := hRun.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hcb : addrs.pChk = 0#64 ∨ addrs.pES = 0#64
  · rw [ite_eq_left hcb]
    exact hCont false 13#32 st ex tcData errSlot m (LkDecodePreservesReach.refl _ _ _) hRun
  rw [ite_eq_right hcb]
  refine lkDecode_fieldGet0_ctor_ad (by fperm hRun.2.2) hcvC ?_
  refine lkDecode_fieldGet1_ctor_ad (by fperm hRun.2.2) hcvC ?_
  refine lkDecode_fieldGet2_ctor_ad (by fperm hRun.2.2) hcvC ?_
  -- 1. `lk_check_name`
  dsimp only [lkCps, lkCheckNameLocalSpec]
  have hnpNe : np ≠ 0#64 := liveNameIn_ne_zero_ad hnm
  rw [ite_eq_right (not_or.mpr ⟨hRun.1.1, hnpNe⟩)]
  have hb0 : bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest)) =
      bagAdd envData.bag (bagAdd ex (bagAdd tcData.bag rest)) := by
    funext q; dsimp only [bagAdd]; omega
  refine sfSafeEnv_contains_step hRun.1 hnm (by have hm := hRun.2.2; rw [hb0] at hm; fperm hm)
    fun rc _ => ?_
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hrc : (if rc ≠ 0#32 then 2#32 else 0#32) ≠ 0#32
  · rw [ite_eq_left hrc]; simp only [↓reduceIte]
    exact hCont false _ st ex tcData errSlot m (LkDecodePreservesReach.refl _ _ _) hRun
  rw [ite_eq_right hrc]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- 2. `lk_check_dup_univ_params`
  dsimp only [lkCps, lkCheckDupUnivParamsSpec]
  rw [ite_eq_right (liveLpsIn_ne_zero_ad hlps)]
  refine ⟨lps, lkDecodeInv_liveLps_to_upNameListAt_ad (by fperm hRun.2.2) hlps, ?_⟩
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hndL : (if lps.Nodup then (0#32 : BitVec 32) else 13#32) ≠ 0#32
  · rw [ite_eq_left hndL]; simp only [↓reduceIte]
    exact hCont false _ st ex tcData errSlot m (LkDecodePreservesReach.refl _ _ _) hRun
  rw [ite_eq_right hndL]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- 3. `lk_expr_check_structural`
  let Fst : Mem 64 → Prop := envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
    lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
      errSlot 0#32 ⋆ F_out
  refine leaf.hStSafe hty (by
      have hm := hRun.2.2
      exact (by fperm hm :
        (lkDecodeModel.inv rt st
          (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) ⋆ Fst) m))
    fun rcS st1 ex1 m1 hp1 hm1 => ?_
  have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
  have hEnv1 : sfSafeEnvInv st1 envRaw envData :=
    sfSafeEnvInv_preserve hRun.1
      (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
        (fun _ h => False.elim h)) hwf1
  have hTc1 : sfSafeTcInv st1 stRaw envRaw tcData :=
    sfSafeTcInv_preserve hRun.2.1
      (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
        (fun _ h => False.elim h))
  have hKeepSt : ∀ q, SfAdKeep envRaw stRaw ctxRaw opsRaw F_out q → ∀ mF, Fst mF → q ∈ mF := by
    intro q hq _ hM; rcases hq with rfl | rfl | rfl | rfl | hF
    · exact mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
        mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hE => envMem_base_in_ad hRun.1 hE
    · exact mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
        mem_of_sep_l_ad hM fun _ hM => mem_of_sep_r_ad hM fun _ hT => by
          unfold LkDecodeTcStateData.mem at hT
          exact mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
            mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
            mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
            mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
            mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
            mem_of_sep_l_ad hT fun _ hc => cell64_mem_base_ad hc
    · exact mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
        mem_of_sep_r_ad hM fun _ hC => by
          unfold lkSfCtxMem at hC
          exact mem_of_sep_l_ad hC fun _ hC => mem_of_sep_l_ad hC fun _ hC =>
            mem_of_sep_l_ad hC fun _ hC => mem_of_sep_l_ad hC fun _ hC =>
            mem_of_sep_l_ad hC fun _ hc => cell64_mem_base_ad hc
    · exact mem_of_sep_l_ad hM fun _ hM => mem_of_sep_r_ad hM fun _ hO => by
        unfold lkAddDeclTcOpsMem at hO
        exact mem_of_sep_l_ad hO fun _ hO => mem_of_sep_l_ad hO fun _ hO =>
          mem_of_sep_l_ad hO fun _ hO => mem_of_sep_l_ad hO fun _ hO =>
          mem_of_sep_l_ad hO fun _ hO => mem_of_sep_l_ad hO fun _ hO =>
          mem_of_sep_l_ad hO fun _ hc => cell64_mem_base_ad hc
    · exact mem_of_sep_r_ad hM hF
  have hp1R : LkDecodePreservesReach st st1 rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
    hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hKeepSt
  have hTdM1 : ∀ mx, tcData.mem st stRaw rt 0#64 envRaw mx →
      tcData.mem st1 stRaw rt 0#64 envRaw mx :=
    sfAd_lift_td_mem_ad (ro := ro) (addrs := addrs) (tcData := tcData) (le := le)
      (errSlot := errSlot) (F_out := F_out)
      (hp1.1.mono (fun _ hq => hq) fun q hq => by
        rcases hq with rfl | hqF
        · exact hKeepSt _ (Or.inl rfl)
        · exact fun _ hM => mem_of_sep_r_ad (by dsimp only [Fst] at hM; fperm hM :
            (envData.mem st envRaw ⋆ _) _) hqF)
  have hEnvM1 : ∀ mx, envData.mem st envRaw mx → envData.mem st1 envRaw mx :=
    sfAd_lift_env_mem_ad hRun.1 hp1.1.2 fun hne _ hM =>
      mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
      mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hm0 => by
        unfold LkDecodeEnvData.mem at hm0
        obtain ⟨_, _, hclt, _, _, htok, hsl, _, _, _, _, _, _⟩ := hRun.1.2.2 hne
        rw [ite_eq_right hne, htok] at hm0
        refine sep_mem_of_left (by fperm hm0.2.2 :
          ((lkEnvSlots envData.es envData.slots ⋆
            lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
              (allocCap (envData.cap.toNat * 32))) ⋆
            lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs
              envData.qi envData.tl envData.ver 0#64 envData.upGen) _) fun _ hS => ?_
        exact lkDecodeRawLive_region_mem_base hm0.2.1 (sep_mono (fun _ hs => by
          have hr := lkEnvSlots_to_region envData.es envData.slots (by omega) hs
          rwa [hsl] at hr) hS)
  have hRun1 : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st1 (bagAdd ex1 ex)
      envData tcData le errSlot m1 := by
    have hb1 : bagAdd ex1 (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) =
        bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd tcData.bag rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb1] at hm1
    have h1 := sep_mono hTdM1 (by dsimp only [Fst] at hm1; fperm hm1)
    have h2 := sep_mono hEnvM1 (by fperm h1)
    exact ⟨hEnv1, hTc1, by fperm h2⟩
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hrcS : rcS ≠ 0#32
  · rw [ite_eq_left hrcS]; simp only [↓reduceIte]
    exact hCont false rcS st1 (bagAdd ex1 ex) tcData errSlot m1 hp1R hRun1
  rw [ite_eq_right hrcS]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- 4 & 5. `lk_check_no_mvar_no_fvar` & `lk_check_no_loose_bvars`
  have hty1 : LiveExprIn st1.1 tp ty := liveExprIn_mono_on hp1R.2 (heapClosed_reach st.1 _) htpR hty
  have hlps1 : LiveLpsIn st1.1 lp lps :=
    (lkDecodeDenNz_mono_on (st := st) (st' := st1) hp1R.2 (heapClosed_reach st.1 _) hlpR
      (v := .nameList lps) ⟨liveLpsIn_ne_zero_ad hlps, hlps⟩).2
  have htpR1 : HeapReach st1.1 (fun q => 0 < rest q) tp := lkHeapLeOn_reach_mono hp1R.2 htpR
  have hlpR1 : HeapReach st1.1 (fun q => 0 < rest q) lp := lkHeapLeOn_reach_mono hp1R.2 hlpR
  refine lkDecode_checkNoMVarNoFVar_ad (by fperm hRun1.2.2) hty1 fun rcMv => ?_
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hmv : rcMv ≠ 0#32
  · rw [ite_eq_left hmv]; simp only [↓reduceIte]
    exact hCont false rcMv st1 (bagAdd ex1 ex) tcData errSlot m1 hp1R hRun1
  rw [ite_eq_right hmv]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine lkDecode_checkNoLooseBVars_ad (by fperm hRun1.2.2) hty1 fun rcLb => ?_
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hlb : rcLb ≠ 0#32
  · rw [ite_eq_left hlb]; simp only [↓reduceIte]
    exact hCont false rcLb st1 (bagAdd ex1 ex) tcData errSlot m1 hp1R hRun1
  rw [ite_eq_right hlb]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- 6. `lean__add_decl_tc_check(ty, lps)`
  dsimp only [lkCps, lkExpValCps]
  refine sfAd_tcCheck_step deps api hL2Sub hL1Le hndRt hfl hsc core hrtNe hCtxNe hOutNe
    hty1 htpR1 hlps1 hlpR1 hRun1
    (fun err st2 ex2 td2 es2 m2 hp2 hRun2 => by
      simp only [↓reduceIte]; exact hCont false err st2 ex2 td2 es2 m2 (hp1R.trans hp2) hRun2)
    fun sortE sortV st2 ex2 td2 es2 m2 hseNe hSe2 hp2 hRun2 => ?_
  simp only [Bool.true_eq_false, ↓reduceIte]
  have htpR2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle sortE) rest q) tp :=
    heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) (lkHeapLeOn_reach_mono hp2.2 htpR1)
  have hseR2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle sortE) rest q) sortE :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp; omega)
  have hty2 : LiveExprIn st2.1 tp ty :=
    liveExprIn_mono_on hp2.2 (heapClosed_reach st1.1 _) htpR1 hty1
  -- 7. `lean__add_decl_tc_ensure_sort(sortE, ty)` + `lk_dec` cleanup!
  refine sfAd_tcEnsureSort_step deps api hL2Sub hL1Le hndRt hfl hsc core hrtNe hCtxNe hOutNe
    hSe2 hseR2 hty2 htpR2 hRun2
    (fun err st3 ex3 td3 es3 m3 hp3 hRun3 => by
      simp only [↓reduceIte]
      refine sfAd_decPtr_step hRun3 fun _ st4 ex4 m4 hp4 hRun4 => ?_
      exact hCont false err st4 ex4 td3 es3 m4
        ((hp1R.trans hp2).trans
        ((hp3.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h)).trans hp4))
        hRun4)
    fun ens st3 ex3 td3 es3 m3 _ hp3 hRun3 => ?_
  simp only [Bool.true_eq_false, ↓reduceIte]
  refine sfAd_decPtr_step hRun3 fun _ st4 ex4 m4 hp4 hRun4 => ?_
  refine sfAd_decPtr_step hRun4 fun _ st5 ex5 m5 hp5 hRun5 => ?_
  exact hCont true 0#32 st5 ex5 td3 es3 m5
    ((hp1R.trans hp2).trans
      ((hp3.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h)).trans
        ((hp4.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h)).trans hp5)))
    hRun5

theorem sfAd_checkValHasType_step {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw cval val : BitVec 64}
    {safety le errSlot : BitVec 32} {cv : LkConstantVal} {valV : LkExpr}
    {addrs : SfAdCbAddrs ro} {rest ex : Bag} {F_out : Mem 64 → Prop}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData} {st : DecodeSt} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    {Γ1 : Env} (leaf : SfAddDeclLeafTotalSafe Γ1 rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hOutNe : opsRaw + 48#64 ≠ 0#64)
    (hCv : cv.Realizes st.1 LkPersistMap.empty cval)
    (hCvR : HeapReach st.1 (fun q => 0 < rest q) cval)
    (hVal : LiveExprIn st.1 val valV) (hValR : HeapReach st.1 (fun q => 0 < rest q) val)
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st ex envData tcData
      le errSlot m)
    (hCont : ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (tcData' : LkDecodeTcStateData) (errSlot' : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st' ex' envData tcData'
        le errSlot' m' → Q (ok, err, ()) m') :
    lkLeanCheckValHasTypeExtSpec
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) leaf.S_st
      (rt, envRaw, cval, val, safety, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩
  rcases hCv with ⟨np, lp, tp, hcvC, _, hlps, hty⟩
  have hlpR : HeapReach st.1 (fun q => 0 < rest q) lp :=
    reach_ctor_child_ad hCvR hcvC (List.mem_cons_of_mem _ List.mem_cons_self)
  have htpR : HeapReach st.1 (fun q => 0 < rest q) tp :=
    reach_ctor_child_ad hCvR hcvC
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  dsimp only [lkLeanCheckValHasTypeExtSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hRun.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩)]
  rw [ite_eq_right hOpsNe]
  refine ⟨addrs.pChk, addrs.pDE, _,
    by have hm := hRun.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hcb : addrs.pChk = 0#64 ∨ addrs.pDE = 0#64
  · rw [ite_eq_left hcb]
    exact hCont false 13#32 st ex tcData errSlot m (LkDecodePreservesReach.refl _ _ _) hRun
  rw [ite_eq_right hcb]
  -- 1. `lk_expr_check_structural(val)`
  let Fst : Mem 64 → Prop := envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
    lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
      errSlot 0#32 ⋆ F_out
  refine leaf.hStSafe hVal (by
      have hm := hRun.2.2
      exact (by fperm hm :
        (lkDecodeModel.inv rt st
          (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) ⋆ Fst) m))
    fun rcS st1 ex1 m1 hp1 hm1 => ?_
  have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
  have hEnv1 : sfSafeEnvInv st1 envRaw envData :=
    sfSafeEnvInv_preserve hRun.1
      (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
        (fun _ h => False.elim h)) hwf1
  have hTc1 : sfSafeTcInv st1 stRaw envRaw tcData :=
    sfSafeTcInv_preserve hRun.2.1
      (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
        (fun _ h => False.elim h))
  have hKeepSt : ∀ q, SfAdKeep envRaw stRaw ctxRaw opsRaw F_out q → ∀ mF, Fst mF → q ∈ mF := by
    intro q hq _ hM; rcases hq with rfl | rfl | rfl | rfl | hF
    · exact mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
        mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hE => envMem_base_in_ad hRun.1 hE
    · exact mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
        mem_of_sep_l_ad hM fun _ hM => mem_of_sep_r_ad hM fun _ hT => by
          unfold LkDecodeTcStateData.mem at hT
          exact mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
            mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
            mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
            mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
            mem_of_sep_l_ad hT fun _ hT => mem_of_sep_l_ad hT fun _ hT =>
            mem_of_sep_l_ad hT fun _ hc => cell64_mem_base_ad hc
    · exact mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
        mem_of_sep_r_ad hM fun _ hC => by
          unfold lkSfCtxMem at hC
          exact mem_of_sep_l_ad hC fun _ hC => mem_of_sep_l_ad hC fun _ hC =>
            mem_of_sep_l_ad hC fun _ hC => mem_of_sep_l_ad hC fun _ hC =>
            mem_of_sep_l_ad hC fun _ hc => cell64_mem_base_ad hc
    · exact mem_of_sep_l_ad hM fun _ hM => mem_of_sep_r_ad hM fun _ hO => by
        unfold lkAddDeclTcOpsMem at hO
        exact mem_of_sep_l_ad hO fun _ hO => mem_of_sep_l_ad hO fun _ hO =>
          mem_of_sep_l_ad hO fun _ hO => mem_of_sep_l_ad hO fun _ hO =>
          mem_of_sep_l_ad hO fun _ hO => mem_of_sep_l_ad hO fun _ hO =>
          mem_of_sep_l_ad hO fun _ hc => cell64_mem_base_ad hc
    · exact mem_of_sep_r_ad hM hF
  have hp1R : LkDecodePreservesReach st st1 rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
    hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hKeepSt
  have hTdM1 : ∀ mx, tcData.mem st stRaw rt 0#64 envRaw mx →
      tcData.mem st1 stRaw rt 0#64 envRaw mx :=
    sfAd_lift_td_mem_ad (ro := ro) (addrs := addrs) (tcData := tcData) (le := le)
      (errSlot := errSlot) (F_out := F_out)
      (hp1.1.mono (fun _ hq => hq) fun q hq => by
        rcases hq with rfl | hqF
        · exact hKeepSt _ (Or.inl rfl)
        · exact fun _ hM => mem_of_sep_r_ad (by dsimp only [Fst] at hM; fperm hM :
            (envData.mem st envRaw ⋆ _) _) hqF)
  have hEnvM1 : ∀ mx, envData.mem st envRaw mx → envData.mem st1 envRaw mx :=
    sfAd_lift_env_mem_ad hRun.1 hp1.1.2 fun hne _ hM =>
      mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hM =>
      mem_of_sep_l_ad hM fun _ hM => mem_of_sep_l_ad hM fun _ hm0 => by
        unfold LkDecodeEnvData.mem at hm0
        obtain ⟨_, _, hclt, _, _, htok, hsl, _, _, _, _, _, _⟩ := hRun.1.2.2 hne
        rw [ite_eq_right hne, htok] at hm0
        refine sep_mem_of_left (by fperm hm0.2.2 :
          ((lkEnvSlots envData.es envData.slots ⋆
            lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
              (allocCap (envData.cap.toNat * 32))) ⋆
            lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs
              envData.qi envData.tl envData.ver 0#64 envData.upGen) _) fun _ hS => ?_
        exact lkDecodeRawLive_region_mem_base hm0.2.1 (sep_mono (fun _ hs => by
          have hr := lkEnvSlots_to_region envData.es envData.slots (by omega) hs
          rwa [hsl] at hr) hS)
  have hRun1 : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st1 (bagAdd ex1 ex)
      envData tcData le errSlot m1 := by
    have hb1 : bagAdd ex1 (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) =
        bagAdd (bagAdd ex1 ex) (bagAdd envData.bag (bagAdd tcData.bag rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb1] at hm1
    have h1 := sep_mono hTdM1 (by dsimp only [Fst] at hm1; fperm hm1)
    have h2 := sep_mono hEnvM1 (by fperm h1)
    exact ⟨hEnv1, hTc1, by fperm h2⟩
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hrcS : rcS ≠ 0#32
  · rw [ite_eq_left hrcS]; simp only [↓reduceIte]
    exact hCont false rcS st1 (bagAdd ex1 ex) tcData errSlot m1 hp1R hRun1
  rw [ite_eq_right hrcS]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- 2 & 3. `lk_check_no_mvar_no_fvar(val)` & `lk_check_no_loose_bvars(val)`
  have hval1 : LiveExprIn st1.1 val valV :=
    liveExprIn_mono_on hp1R.2 (heapClosed_reach st.1 _) hValR hVal
  have hcvC1 : LkTwoZoneCtor st1.1 LkPersistMap.empty cval 0 [np, lp, tp] [] :=
    lkTwoZoneCtor_monoOn hp1R.2.to_lkHeapMonoOn hCvR hcvC
  have hlps1 : LiveLpsIn st1.1 lp lps :=
    (lkDecodeDenNz_mono_on (st := st) (st' := st1) hp1R.2 (heapClosed_reach st.1 _) hlpR
      (v := .nameList lps) ⟨liveLpsIn_ne_zero_ad hlps, hlps⟩).2
  have hty1 : LiveExprIn st1.1 tp ty := liveExprIn_mono_on hp1R.2 (heapClosed_reach st.1 _) htpR hty
  have hvalR1 : HeapReach st1.1 (fun q => 0 < rest q) val := lkHeapLeOn_reach_mono hp1R.2 hValR
  have hlpR1 : HeapReach st1.1 (fun q => 0 < rest q) lp := lkHeapLeOn_reach_mono hp1R.2 hlpR
  have htpR1 : HeapReach st1.1 (fun q => 0 < rest q) tp := lkHeapLeOn_reach_mono hp1R.2 htpR
  refine lkDecode_checkNoMVarNoFVar_ad (by fperm hRun1.2.2) hval1 fun rcMv => ?_
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hmv : rcMv ≠ 0#32
  · rw [ite_eq_left hmv]; simp only [↓reduceIte]
    exact hCont false rcMv st1 (bagAdd ex1 ex) tcData errSlot m1 hp1R hRun1
  rw [ite_eq_right hmv]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine lkDecode_checkNoLooseBVars_ad (by fperm hRun1.2.2) hval1 fun rcLb => ?_
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hlb : rcLb ≠ 0#32
  · rw [ite_eq_left hlb]; simp only [↓reduceIte]
    exact hCont false rcLb st1 (bagAdd ex1 ex) tcData errSlot m1 hp1R hRun1
  rw [ite_eq_right hlb]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- 4 & 5. Load `lps`, `ty` from `cval`, `tc_check(val, lps)`, `tc_is_def_eq(valTy, ty)`, `lk_dec`
  refine lkDecode_fieldGet1_ctor_ad (by fperm hRun1.2.2) hcvC1 ?_
  refine lkDecode_fieldGet2_ctor_ad (by fperm hRun1.2.2) hcvC1 ?_
  dsimp only [lkCps, lkExpValCps]
  refine sfAd_tcCheck_step deps api hL2Sub hL1Le hndRt hfl hsc core hrtNe hCtxNe hOutNe
    hval1 hvalR1 hlps1 hlpR1 hRun1
    (fun err st2 ex2 td2 es2 m2 hp2 hRun2 => by
      simp only [↓reduceIte]; exact hCont false err st2 ex2 td2 es2 m2 (hp1R.trans hp2) hRun2)
    fun valTy valTyV st2 ex2 td2 es2 m2 _ hValTy2 hp2 hRun2 => ?_
  simp only [Bool.true_eq_false, ↓reduceIte]
  dsimp only [lkCps, lkExpBoolCps]
  have hvtR2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp; omega)
  have htpR2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) (lkHeapLeOn_reach_mono hp2.2 htpR1)
  have hty2 : LiveExprIn st2.1 tp ty :=
    liveExprIn_mono_on hp2.2 (heapClosed_reach st1.1 _) htpR1 hty1
  refine sfAd_tcIsDefEq_step deps api hL2Sub hL1Le hndRt hfl hsc core hrtNe hCtxNe hOutNe
    hValTy2 hvtR2 hty2 htpR2 hRun2 fun ok b err st3 ex3 td3 es3 m3 hp3 hRun3 => ?_
  dsimp only; cases ok
  · simp only [↓reduceIte]
    refine sfAd_decPtr_step hRun3 fun _ st4 ex4 m4 hp4 hRun4 => ?_
    exact hCont false err st4 ex4 td3 es3 m4
      ((hp1R.trans hp2).trans
        ((hp3.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h)).trans hp4))
      hRun4
  · simp only [Bool.true_eq_false, ↓reduceIte]
    refine sfAd_decPtr_step hRun3 fun _ st4 ex4 m4 hp4 hRun4 => ?_
    have hpAll : LkDecodePreservesReach st st4 rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
      (hp1R.trans hp2).trans ((hp3.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h)).trans hp4)
    cases b
    · simp only [↓reduceIte]; exact hCont false 3#32 st4 ex4 td3 es3 m4 hpAll hRun4
    · simp only [Bool.true_eq_false, ↓reduceIte]
      exact hCont true 0#32 st4 ex4 td3 es3 m4 hpAll hRun4


end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 mem_of_sep_r_ad
#assert_std3 lkDecodeInv_liveLps_to_upNameListAt_ad
#assert_std3 liveLpsIn_ne_zero_ad
#assert_std3 lkDecode_objTag_ctor_ad
#assert_std3 lkDecode_fieldGet_ctor_ad
#assert_std3 lkDecode_fieldGet0_ctor_ad
#assert_std3 lkDecode_fieldGet1_ctor_ad
#assert_std3 lkDecode_fieldGet2_ctor_ad
#assert_std3 lkDecode_ctorGet0_ctor_ad
#assert_std3 lkDecode_scalarU8_ctor_ad
#assert_std3 ops_add48_ne_zero_ad
#assert_std3 reach_ctor_child_ad
#assert_std3 liveDefnVal_mono_on_ad
#assert_std3 liveDefnList_mono_on_ad
#assert_std3 sfAdKeep_of_ctx_ops_F
#assert_std3 sfAdKeep_of_env_F
#assert_std3 envMem_mono_ad
#assert_std3 tcMem_mono_ad
#assert_std3 sfAd_lift_td_mem_ad
#assert_std3 sfAd_tcIsProp_step
#assert_std3 sfAd_decPtr_step
#assert_std3 sfAd_envStoreConst_step
#assert_std3 sfAd_envErase_step
#assert_std3 sfAd_checkConstantVal_step
#assert_std3 sfAd_checkValHasType_step
#assert_std3 lkSfCtxMem_eq_sfCtxMem_ad
#assert_std3 SfAddDeclLeafTotalSafe
#assert_std3 SfAdRunMem
#assert_std3 SfAdKeep

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclHelpers
