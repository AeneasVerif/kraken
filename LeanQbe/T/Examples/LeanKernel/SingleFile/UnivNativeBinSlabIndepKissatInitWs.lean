/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitExec
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Det.BoundaryKit
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Det.Frame
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Kissat `init_state_impl` & `init_workspace` End-to-End Relocation
(`SingleFile/UnivNativeBinSlabIndepKissatInitWs`)

100% arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
- `kissat_init_workspace_zs_reloc_canon`: cross-placement (`ρ₁ → ρ₂` with `hgap2`) relocation of
  `kissat_init_workspace` from ANY two `zsKissatWorkScalEq` workspaces (standalone `zeroByteArray`,
  Bitblast's `[0..128)` `BVHdr` overlay, and CEC's Kitten-reused `sat_buf`), returning identical
  failure `0#64` OR `hp_i = ρ_i.base 1 + 2304#64` with full `ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂'`.
- `kissat_init_workspace_zs_reloc_self`: same-placement (`ρ → ρ`) equivalence of
  `kissat_init_workspace` from ANY two `zsKissatWorkScalEq` workspaces, yielding literal equality
  `m₁' = m₂'` on success and `0#64 = 0#64` on failure.
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepKissatInitWs leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitWs

open _root_.Std _root_.Std.ExtHashMap
open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Det
open LeanQbe.T.Native
open LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck01
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck12
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitExec

public section

/-! ## 1. `parse_header` Step & `kissat_init_state_impl` Lock-Step Relocation -/

private theorem zs_fnParseHeader_mem_lit :
    (⟨"kissat_parse_header", [i64, i64, i64], [.bool],
      Src.Dimacs.kissat_parse_header_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_parse_header", [i64, i64, i64], [.bool],
      Src.Dimacs.kissat_parse_header_body⟩ : Fn) ∈ Dimacs.fns :=
    List.mem_of_getElem? (i := 5) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_fnInitStateImpl_mem_lit :
    (⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
      Src.Internal.kissat_init_state_impl_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
      Src.Internal.kissat_init_state_impl_body⟩ : Fn) ∈ Internal.fns :=
    List.mem_of_getElem? (i := 9) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_fnInitState_mem_lit :
    (⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool],
      Src.Internal.kissat_init_state_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool],
      Src.Internal.kissat_init_state_body⟩ : Fn) ∈ Internal.fns :=
    List.mem_of_getElem? (i := 10) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_fnInitWorkspace_mem_lit :
    (⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩ : Fn) ∈ Internal.fns :=
    List.mem_of_getElem? (i := 11) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_fnTiersInit_mem_lit :
    (⟨"kissat_tiers_init", [i64], [], Src.Tiers.kissat_tiers_init_body⟩ : Fn) ∈
      kissatModule.fns := by
  have h : (⟨"kissat_tiers_init", [i64], [], Src.Tiers.kissat_tiers_init_body⟩ : Fn) ∈
      Tiers.fns := List.mem_of_getElem? (i := 0) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_fullHdr_split_d {ρ : Placement} (hV : ZSValidPlacement kissatZSCfg ρ)
    {cnfBytes : List UInt8} (hsz0 : cnfBytes.length = ρ.size 0)
    {hd : FullHdr} {r_h m : Mem 64}
    (hhd : (Eq (hd.At (ρ.base 1 + 2304#64)) ⋆ Eq r_h) m)
    (hsub_in : ZSSubMem (cnfBytes.At (ρ.base 0)) m) :
    ∃ r_rem : Mem 64,
      (bytes (ρ.base 0) cnfBytes ⋆ Eq (hd.d.At (ρ.base 1 + 2304#64)) ⋆ Eq r_rem) m ∧
      ∀ (d' : KissatDimacs) (m' : Mem 64),
        (bytes (ρ.base 0) cnfBytes ⋆ Eq (d'.At (ρ.base 1 + 2304#64)) ⋆ Eq r_rem) m' →
        (Eq (({ hd with d := d' }).At (ρ.base 1 + 2304#64)) ⋆ Eq r_h) m' := by
  have hlen_d : ∀ d' : KissatDimacs, d'.toBytes.length = 32 := fun d' => by
    simp [KissatDimacs.toBytes, Int.toBytes_length]
  have hlen_rest : (hd.toBytes.drop 32).length = 1120 := by
    rw [List.length_drop, zs_fullHdr_toBytes_len hd]
  have hd_app' : ∀ d' : KissatDimacs,
      ({ hd with d := d' }).toBytes = d'.toBytes ++ hd.toBytes.drop 32 := by
    intro d'
    have hdrop4 : (zsFullHdrWords { hd with d := d' }).drop 4 = (zsFullHdrWords hd).drop 4 := rfl
    have htake4 : ∀ x : FullHdr, (zsFullHdrWords x).take 4 = [x.d.mv, x.d.nc, x.d.cur, x.d.val] :=
      fun _ => rfl
    have hwb : ∀ x : FullHdr, x.toBytes =
        x.d.toBytes ++ zsWordsToBytes ((zsFullHdrWords x).drop 4) := by
      intro x
      conv =>
        lhs
        rw [zsFullHdrToBytes_eq_wordsToBytes, ← List.take_append_drop 4 (zsFullHdrWords x),
          htake4 x, zsWordsToBytes, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, KissatDimacs.toBytes,
        List.append_assoc, zsWordsToBytes]
    have hdrop32 : hd.toBytes.drop 32 = zsWordsToBytes ((zsFullHdrWords hd).drop 4) := by
      rw [hwb hd, List.drop_append, List.drop_of_length_le (by rw [hlen_d]; exact Nat.le_refl _),
        List.nil_append, hlen_d, Nat.sub_self, List.drop_zero]
    rw [hwb { hd with d := d' }, hdrop4, ← hdrop32]
  have hAt_split : ∀ d' : KissatDimacs,
      Eq (({ hd with d := d' }).At (ρ.base 1 + 2304#64)) =
        (Eq (d'.At (ρ.base 1 + 2304#64)) ⋆
          Eq ((hd.toBytes.drop 32).At (ρ.base 1 + 2336#64))) := by
    intro d'
    change Eq (({ hd with d := d' }).toBytes.At (ρ.base 1 + 2304#64)) = _
    rw [hd_app' d', Mem.At_append_sep _ _ _ (by rw [hlen_d, hlen_rest]; decide), hlen_d]
    have ha : ρ.base 1 + 2304#64 + BitVec.ofNat 64 32 = ρ.base 1 + 2336#64 := by
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    rw [ha]
  have hsub_in_rh : ZSSubMem (cnfBytes.At (ρ.base 0)) r_h := by
    rcases sep_iff.mp hhd with ⟨_, _, hu, _, rfl, rfl⟩
    intro p b hpb
    have hp_in : p ∈ cnfBytes.At (ρ.base 0) :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
    have hp_nh : p ∉ hd.At (ρ.base 1 + 2304#64) := by
      intro hph
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp_in
      have hph' : ρ.base 0 + BitVec.ofNat 64 i ∈ hd.toBytes.At (ρ.base 1 + 2304#64) := hph
      obtain ⟨j, hj, heq⟩ := (mem_At_iff _ _ _).mp hph'
      rw [zs_fullHdr_toBytes_len hd] at hj
      have hsz1 : 3456 ≤ ρ.size 1 := hV.structSize 1 (by decide) fullM6HdrDesc rfl
      exact hV.disjoint 0 (by decide) 1 (by decide) (by decide) _ ⟨i, hsz0 ▸ hi, rfl⟩
        ⟨2304 + j, by omega, by
          rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
            ← BitVec.ofNat_add] at heq; exact heq⟩
    have h1 := hsub_in p b hpb
    rw [← hu, union_eq, getElem?_union] at h1
    cases hrb : r_h[p]? with
    | some br => rw [hrb, Option.some_or] at h1; cases h1; rfl
    | none => rw [hrb, Option.none_or, Std.ExtHashMap.getElem?_eq_none hp_nh] at h1; cases h1
  obtain ⟨r_in, hr_in⟩ := zs_subMem_exists_frame hsub_in_rh
  have hhd_ex : (Eq (hd.At (ρ.base 1 + 2304#64)) ⋆ (bytes (ρ.base 0) cnfBytes ⋆ Eq r_in)) m :=
    sep_mono_r (fun _ h => h ▸ hr_in) hhd
  have hsplit0 := hAt_split hd.d
  have hhd_eq : ({ hd with d := hd.d } : FullHdr) = hd := by cases hd; rfl
  rw [hhd_eq] at hsplit0; rw [hsplit0] at hhd_ex
  have hperm : (bytes (ρ.base 0) cnfBytes ⋆ Eq (hd.d.At (ρ.base 1 + 2304#64)) ⋆
      (Eq ((hd.toBytes.drop 32).At (ρ.base 1 + 2336#64)) ⋆ Eq r_in)) m := by
    have h1 : (Eq (hd.d.At (ρ.base 1 + 2304#64)) ⋆
        (Eq ((hd.toBytes.drop 32).At (ρ.base 1 + 2336#64)) ⋆
          (bytes (ρ.base 0) cnfBytes ⋆ Eq r_in))) m := by
      rwa [sep_assoc] at hhd_ex
    have h2 : (Eq (hd.d.At (ρ.base 1 + 2304#64)) ⋆
        (bytes (ρ.base 0) cnfBytes ⋆
          (Eq ((hd.toBytes.drop 32).At (ρ.base 1 + 2336#64)) ⋆ Eq r_in))) m :=
      sep_mono_r (fun x hx => by
        rw [← sep_assoc] at hx
        have hx' := sep_mono (fun y hy => by rwa [sep_comm] at hy) hx
        rwa [sep_assoc] at hx') h1
    rw [← sep_assoc] at h2
    exact sep_mono (fun y hy => by rwa [sep_comm] at hy) h2
  rcases sep_iff.mp hperm with ⟨m_a, m_rem, hu_m, hdj_m, hma, hm_rem⟩
  refine ⟨m_rem, sep_iff.mpr ⟨m_a, m_rem, hu_m, hdj_m, hma, rfl⟩, fun d' m' hm' => ?_⟩
  have hm'_re : (bytes (ρ.base 0) cnfBytes ⋆ Eq (d'.At (ρ.base 1 + 2304#64)) ⋆
      (Eq ((hd.toBytes.drop 32).At (ρ.base 1 + 2336#64)) ⋆ Eq r_in)) m' :=
    sep_mono_r (fun _ h => h ▸ hm_rem) hm'
  have hm'_p : ((Eq (d'.At (ρ.base 1 + 2304#64)) ⋆
      Eq ((hd.toBytes.drop 32).At (ρ.base 1 + 2336#64))) ⋆
      (bytes (ρ.base 0) cnfBytes ⋆ Eq r_in)) m' := by
    have h1 := sep_mono (fun y hy => by rwa [sep_comm] at hy) hm'_re
    rw [sep_assoc] at h1
    have h2 : (Eq (d'.At (ρ.base 1 + 2304#64)) ⋆
        (Eq ((hd.toBytes.drop 32).At (ρ.base 1 + 2336#64)) ⋆
          (bytes (ρ.base 0) cnfBytes ⋆ Eq r_in))) m' :=
      sep_mono_r (fun x hx => by
        rw [← sep_assoc] at hx
        have hx' := sep_mono (fun y hy => by rwa [sep_comm] at hy) hx
        rwa [sep_assoc] at hx') h1
    rwa [← sep_assoc] at h2
  rw [← hAt_split d'] at hm'_p
  rcases sep_iff.mp hr_in with ⟨_, _, hu_in, _, rfl, rfl⟩
  refine sep_mono_r (fun x hx => ?_) hm'_p
  rcases sep_iff.mp hx with ⟨_, _, hu_x, _, rfl, rfl⟩
  rw [← hu_x, hu_in]

private theorem zs_preInit_parse_header_step
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    {cnfBytes rest : List UInt8} {mv nc : Nat}
    (hparse : parseHeader cnfBytes = some (mv, nc, rest))
    (hlen0 : cnfBytes.length = ρ₁.size 0)
    {m₁ m₂ : Mem 64} (hm : ZSKissatPreInitRel ρ₁ ρ₂ false m₁ m₂)
    (hin1 : ∀ i (hi : i < cnfBytes.length),
      m₁.get? (ρ₁.base 0 + BitVec.ofNat 64 i) = some (cnfBytes[i]'hi))
    (hfull1 : ∀ o, 2304 ≤ o → o < 3456 →
      (m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true)
    {Q₁ : Post [.bool]}
    (hΓ : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool]
      (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64, ()) m₁ Q₁
      (fun _ _ _ _ => False)) :
    let fnPh : Fn := ⟨"kissat_parse_header", [i64, i64, i64], [.bool],
      Src.Dimacs.kissat_parse_header_body⟩
    ∃ f₁ f₂ m₁' m₂',
      interpFn kissatModule f₁ fnPh
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64, ()) m₁ =
          .ok (true, ()) m₁' ∧
      interpFn kissatModule f₂ fnPh
        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64, ()) m₂ =
          .ok (true, ()) m₂' ∧
      Q₁ (true, ()) m₁' ∧
      ZSKissatPreInitRel ρ₁ ρ₂ true m₁' m₂' := by
  intro fnPh
  have hfn : fnPh ∈ kissatModule.fns := zs_fnParseHeader_mem_lit
  have hfit1 : (ρ₁.base 0).toNat + cnfBytes.length < 2 ^ 64 := by
    have := hvp.valid₁.fits 0 (by decide); omega
  have hfit2 : (ρ₂.base 0).toNat + cnfBytes.length < 2 ^ 64 := by
    have := hvp.valid₂.fits 0 (by decide); have := hvp.sameSize 0 (by decide); omega
  obtain ⟨hd₁, r₁_h, hhd1⟩ := zs_mem_extract_fullHdr hfull1
  have hfull2 : ∀ o, 2304 ≤ o → o < 3456 →
      (m₂.get? (ρ₂.base 1 + BitVec.ofNat 64 o)).isSome = true := by
    intro o ho1 ho2
    have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
    rw [← hm.mappedEq 1 (by decide) o (by omega)]; exact hfull1 o ho1 ho2
  obtain ⟨hd₂, r₂_h, hhd2⟩ := zs_mem_extract_fullHdr hfull2
  have hsub_in1 : ZSSubMem (cnfBytes.At (ρ₁.base 0)) m₁ := by
    intro p b hpb
    have hpm : p ∈ cnfBytes.At (ρ₁.base 0) :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hpm
    rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx cnfBytes _ i (by omega) (by omega),
      List.getElem?_eq_getElem hi] at hpb
    cases hpb; rw [← ExtHashMap.get?_eq_getElem?, hin1 i hi]
  have hsub_in2 : ZSSubMem (cnfBytes.At (ρ₂.base 0)) m₂ := by
    intro p b hpb
    have hpm : p ∈ cnfBytes.At (ρ₂.base 0) :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hpm
    rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx cnfBytes _ i (by omega) (by omega),
      List.getElem?_eq_getElem hi] at hpb
    cases hpb
    rw [← ExtHashMap.get?_eq_getElem?, ← hm.scalarBytes 0 (by decide) i (by omega) rfl, hin1 i hi]
  obtain ⟨r_rem1, hm1_d, hre1⟩ := zs_fullHdr_split_d hvp.valid₁ hlen0 hhd1 hsub_in1
  obtain ⟨r_rem2, hm2_d, hre2⟩ :=
    zs_fullHdr_split_d hvp.valid₂ (hlen0.trans (hvp.sameSize 0 (by decide))) hhd2 hsub_in2
  let j0 := cnfBytes.length - rest.length
  let d₁' : KissatDimacs :=
    ⟨BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, ρ₁.base 0 + BitVec.ofNat 64 j0, BitVec.ofNat 64 nc⟩
  let d₂' : KissatDimacs :=
    ⟨BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, ρ₂.base 0 + BitVec.ofNat 64 j0, BitVec.ofNat 64 nc⟩
  have hwp1 : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool]
      (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64, ()) m₁
      (fun r m' => r = (true, ()) ∧
        (Eq (({ hd₁ with d := d₁' }).At (ρ₁.base 1 + 2304#64)) ⋆ Eq r₁_h) m')
      (fun _ _ _ _ => False) := by
    refine zs_fullEnv_has_parse_header _ _ _ _ ⟨hd₁.d, cnfBytes, Eq r_rem1, rfl, hfit1, hm1_d, ?_⟩
    rw [hparse]; intro j m' _ _ hj hdrop hm'
    have hjeq : j = j0 := by
      have hl := congrArg List.length hdrop; rw [List.length_drop] at hl; omega
    subst hjeq; exact ⟨rfl, hre1 _ m' hm'⟩
  have hwp2 : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool]
      (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64, ()) m₂
      (fun r m' => r = (true, ()) ∧
        (Eq (({ hd₂ with d := d₂' }).At (ρ₂.base 1 + 2304#64)) ⋆ Eq r₂_h) m')
      (fun _ _ _ _ => False) := by
    refine zs_fullEnv_has_parse_header _ _ _ _ ⟨hd₂.d, cnfBytes, Eq r_rem2, rfl, hfit2, hm2_d, ?_⟩
    rw [hparse]; intro j m' _ _ hj hdrop hm'
    have hjeq : j = j0 := by
      have hl := congrArg List.length hdrop; rw [List.length_drop] at hl; omega
    subst hjeq; exact ⟨rfl, hre2 _ m' hm'⟩
  have hwp1_m :=
      full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hwp1⟩
  have hwp1_q :=
      full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hΓ⟩
  have hwp2_m :=
      full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hwp2⟩
  obtain ⟨f₁, r1, m₁', hrun1, hr1, hm1'_hd⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl hfn hwp1_m
  obtain ⟨f₁q, r1q, m₁q, hrun1q, hq1⟩ := interpFn_terminates_of_wp full_moduleOk rfl hfn hwp1_q
  obtain ⟨f₂, r2, m₂', hrun2, hr2, hm2'_hd⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl hfn hwp2_m
  subst hr1; subst hr2
  have heq_q : ((true, ()), m₁') = (r1q, m₁q) := by
    rw [← detOutcome_eq_of_interpFn hrun1, detOutcome_eq_of_interpFn hrun1q]
  rcases Prod.mk.inj heq_q with ⟨rfl, rfl⟩
  refine ⟨f₁, f₂, m₁', m₂', hrun1, hrun2, hq1, ?_⟩
  have hscal_pre : ∀ (j : Nat) (hj : j < 144), fullM6HdrDesc.slotKind (288 + j) = .scal →
      (zsFullHdrWords hd₁)[j]'(by rw [zsFullHdrWords_length]; exact hj) =
      (zsFullHdrWords hd₂)[j]'(by rw [zsFullHdrWords_length]; exact hj) := by
    intro j hj hsk
    have hl1 := zs_fullHdr_loadVal_slot_sep hhd1 hj
    have hl2 := zs_fullHdr_loadVal_slot_sep hhd2 hj
    have hsc_slot : zsIsHdrScalarLoad i64 (.hdr 1 (2304 + 8 * j) (2304 + 8 * j) 0) = true := by
      unfold zsIsHdrScalarLoad zsCheckScalarSpan
      have hbd1 : 2304 + 8 * j + i64.bytes ≤ fullM6HdrDesc.size := by
        change 2304 + 8 * j + 8 ≤ 3456; omega
      have hq0 : (2304 + 8 * j) / 8 = 288 + j := by omega
      have hcnt0 : (2304 + 8 * j + i64.bytes - 1) / 8 - (288 + j) = 0 := by
        change (2304 + 8 * j + 8 - 1) / 8 - (288 + j) = 0; omega
      simp only [decide_eq_true (Nat.le_refl _), decide_eq_true (show 0 < i64.bytes by decide),
        decide_eq_true hbd1, Bool.true_and, ↓reduceIte, hq0, zsAllScalarSlotsAux, hsk,
        beq_self_eq_true, hcnt0]
    have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
    have ha1 : ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (8 * j) =
        ρ₁.base 1 + BitVec.ofNat 64 (2304 + 8 * j) := by
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    have ha2 : ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 (8 * j) =
        ρ₂.base 1 + BitVec.ofNat 64 (2304 + 8 * j) := by
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    rw [ha1] at hl1; rw [ha2] at hl2
    have hrel := zs_preInit_load_scalar hvp hm hsc_slot
      ⟨by decide, 2304 + 8 * j, Nat.le_refl _, Nat.le_refl _,
        by rw [Nat.sub_self]; exact Nat.dvd_zero 0, by omega, rfl, rfl⟩
      hl1
    rw [hrel] at hl2; exact Option.some.inj hl2
  refine zs_fullHdr_replace_preInit hvp hm hhd1 hhd2 hm1'_hd hm2'_hd ?_ ?_
  · intro j hj hsk
    by_cases hj4 : j < 4
    · have hj_or : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj_or with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · exfalso; exact (by decide : fullM6HdrDesc.slotKind (288 + 2) ≠ .scal) hsk
      · rfl
    · have hdrop4 : ∀ (hd : FullHdr) (d' : KissatDimacs),
          (zsFullHdrWords { hd with d := d' }).drop 4 = (zsFullHdrWords hd).drop 4 := fun _ _ => rfl
      have hw : ∀ (hd : FullHdr) (d' : KissatDimacs),
          (zsFullHdrWords { hd with d := d' })[j]'(by rw [zsFullHdrWords_length]; exact hj) =
          (zsFullHdrWords hd)[j]'(by rw [zsFullHdrWords_length]; exact hj) := by
        intro hd d'
        have h := congrArg (·[j - 4]?) (hdrop4 hd d')
        rw [List.getElem?_drop, List.getElem?_drop, show 4 + (j - 4) = j by omega,
          List.getElem?_eq_getElem (by rw [zsFullHdrWords_length]; exact hj),
          List.getElem?_eq_getElem (by rw [zsFullHdrWords_length]; exact hj)] at h
        exact Option.some.inj h
      rw [hw hd₁ d₁', hw hd₂ d₂']; exact hscal_pre j hj hsk
  · intro _
    have hcur_w : ∀ hd : FullHdr,
        (zsFullHdrWords hd)[2]'(by rw [zsFullHdrWords_length]; decide) = hd.d.cur := fun _ => rfl
    have ha1_2 : ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (8 * 2) = ρ₁.base 1 + 2320#64 := by
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    have ha2_2 : ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 (8 * 2) = ρ₂.base 1 + 2320#64 := by
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    refine ⟨j0, by omega, ?_, ?_⟩
    · have hl1 := zs_fullHdr_loadVal_slot_sep hm1'_hd (j := 2) (by decide)
      rw [hcur_w, ha1_2] at hl1; exact hl1
    · have hl2 := zs_fullHdr_loadVal_slot_sep hm2'_hd (j := 2) (by decide)
      rw [hcur_w, ha2_2] at hl2; exact hl2

private def zsInitStateImplTail : TFlat [.bool] :=
  match reifyFunc Src.Internal.kissat_init_state_impl_body with
  | .call (as := [.bits 64, .bits 64, .bits 64]) "kissat_parse_header" [.bool]
      (.var 4, .var 3, .var 2, ()) (.jnz (.var 0) k_true (.ret (.imm false, ()))) _ => k_true
  | _ => .hlt

private def zsInitStateImplHint : InlineHint :=
  match reifyFunc Src.Internal.kissat_init_state_impl_body with
  | .call (as := [.bits 64, .bits 64, .bits 64]) "kissat_parse_header" [.bool]
      (.var 4, .var 3, .var 2, ()) (.jnz (.var 0) _ (.ret (.imm false, ()))) hint => hint
  | _ => .auto

private theorem zs_fnInitStateImpl_reify_eq :
    reifyFunc Src.Internal.kissat_init_state_impl_body =
      .call (as := [i64, i64, i64]) "kissat_parse_header" [.bool]
        (.var 4, .var 3, .var 2, ())
        (.jnz (.var 0) zsInitStateImplTail (.ret (.imm false, ()))) zsInitStateImplHint := by
  t_kernel_rfl

private theorem zs_fnInitStateImpl_tail_noPh : zsNoParseHdr zsInitStateImplTail = true := by
  t_kernel_rfl

private theorem zs_fnInitStateImpl_tail_check :
    zsCheckPreArenas true [] 6
      (zsInsertRKinds (zsInsertRKinds Trie.empty 0
        [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal]) 5 [zsKScal])
      zsInitStateImplTail = true := by
  t_kernel_rfl

private theorem kissat_init_state_impl_zs_reloc_gen
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {cnfBytes : List UInt8} (hlen0 : cnfBytes.length = ρ₁.size 0)
    {fuel : BitVec 64} {m₁ m₂ : Mem 64}
    (hm : ZSKissatPreInitRel ρ₁ ρ₂ false m₁ m₂)
    (hin1 : ∀ i (hi : i < cnfBytes.length),
      m₁.get? (ρ₁.base 0 + BitVec.ofNat 64 i) = some (cnfBytes[i]'hi))
    (hfull1 : ∀ o, 2304 ≤ o → o < 3456 →
      (m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true)
    (hsep1 : (bytes (ρ₁.base 0) cnfBytes ⋆ region (ρ₁.base 1 + 2304#64) (1152 + ρ₁.size 2)) m₁)
    (hsep2 : (bytes (ρ₂.base 0) cnfBytes ⋆ region (ρ₂.base 1 + 2304#64) (1152 + ρ₂.size 2)) m₂)
    {PostRel : Mem 64 → Mem 64 → Prop}
    (hpost_run : ∀ {Q_top : Post [.bool]} {tf : TFlat [.bool]} {nv : Nat} {env : Trie ZSVarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {ls₁ ls₂ : List (GroupFrame [.bool])}
      {ls_d : List ((ts : List Ty) × Cont ts)} {m₁a m₂a : Mem 64},
      ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁a m₂a →
      (∀ o, 2304 ≤ o → o < 3456 → (m₁a.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true) →
      zsCheckPostArenas nv env tf = true →
      wp (Env.ofModule kissatModule fullEnv) Q_top (fun _ _ _ _ => False)
        (denote Val Cont tf vs₁ ls_d) m₁a →
      ∃ f₁ f₂ m₁' m₂',
        interpFlat kissatModule f₁ ls₁ vs₁ tf m₁a = .ok (true, ()) m₁' ∧
        interpFlat kissatModule f₂ ls₂ vs₂ tf m₂a = .ok (true, ()) m₂' ∧
        Q_top (true, ()) m₁' ∧
        PostRel m₁' m₂') :
    let fnIsi : Fn := ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
      Src.Internal.kissat_init_state_impl_body⟩
    let avail : BitVec 64 := BitVec.ofNat 64 (1152 + ρ₁.size 2)
    ∃ f₁ f₂, ∃ r : Bool, ∃ m₁' m₂',
      interpFn kissatModule f₁ fnIsi
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
          avail, fuel, ()) m₁ = .ok (r, ()) m₁' ∧
      interpFn kissatModule f₂ fnIsi
        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
          avail, fuel, ()) m₂ = .ok (r, ()) m₂' ∧
      (r = true →
        PostRel m₁' m₂' ∧
        ∃ hd₁ : FullHdr, (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ fun _ => True) m₁') := by
  intro fnIsi avail
  have hfn : fnIsi ∈ kissatModule.fns := zs_fnInitStateImpl_mem_lit
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have hsz2_eq : ρ₁.size 2 = ρ₂.size 2 := hvp.sameSize 2 (by decide)
  have hmax2 : ρ₁.size 2 ≤ qbe3MaxBytes := hvp.valid₁.size_le_max (by decide)
  have hav_toNat : avail.toNat = 1152 + ρ₁.size 2 := by
    dsimp only [avail]; rw [BitVec.toNat_ofNat]
    have : qbe3MaxBytes = 2 ^ 36 := rfl; exact Nat.mod_eq_of_lt (by omega)
  have hfit0_1 : (ρ₁.base 0).toNat + cnfBytes.length < 2 ^ 64 := by
    have := hvp.valid₁.fits 0 (by decide); omega
  have hfit0_2 : (ρ₂.base 0).toNat + cnfBytes.length < 2 ^ 64 := by
    have := hvp.valid₂.fits 0 (by decide); have := hvp.sameSize 0 (by decide); omega
  have hfit_h1 : (ρ₁.base 1 + 2304#64).toNat + avail.toNat < 2 ^ 64 := by
    have hf1 := hvp.valid₁.fits 1 (by decide); have hf2 := hvp.valid₁.fits 2 (by decide)
    have hhp1 : (ρ₁.base 1 + 2304#64).toNat = (ρ₁.base 1).toNat + 2304 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb2 : (ρ₁.base 2).toNat = (ρ₁.base 1).toNat + 3456 := by
      rw [hcarve₁, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  have hfit_h2 : (ρ₂.base 1 + 2304#64).toNat + avail.toNat < 2 ^ 64 := by
    have hf1 := hvp.valid₂.fits 1 (by decide); have hf2 := hvp.valid₂.fits 2 (by decide)
    have hsz1_2 : 3456 ≤ ρ₂.size 1 := hvp.valid₂.structSize 1 (by decide) fullM6HdrDesc rfl
    have hhp2 : (ρ₂.base 1 + 2304#64).toNat = (ρ₂.base 1).toNat + 2304 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb2 : (ρ₂.base 2).toNat = (ρ₂.base 1).toNat + 3456 := by
      rw [hcarve₂, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  cases hph : parseHeader cnfBytes with
  | none =>
    have hwp1 : fullEnv "kissat_init_state_impl" [i64, i64, i64, i64, i64] [.bool]
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
          avail, fuel, ()) m₁
        (fun r _ => r = (false, ())) (fun _ _ _ _ => False) := by
      refine zs_fullEnv_has_init_state_impl _ _ _ _
        ⟨cnfBytes, emp, rfl, hfit0_1, hfit_h1, by omega, by rw [sep_emp, hav_toNat]; exact hsep1,
         fun _ _ _ => rfl, fun hd _ j rest _ hok _ => by
           have hp := hok.parse_ok
           rw [hph] at hp; cases hp⟩
    have hwp2 : fullEnv "kissat_init_state_impl" [i64, i64, i64, i64, i64] [.bool]
        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
          avail, fuel, ()) m₂
        (fun r _ => r = (false, ())) (fun _ _ _ _ => False) := by
      refine zs_fullEnv_has_init_state_impl _ _ _ _
        ⟨cnfBytes, emp, rfl, hfit0_2, hfit_h2, by omega,
         by rw [sep_emp, hav_toNat, hsz2_eq]; exact hsep2,
         fun _ _ _ => rfl, fun hd _ j rest _ hok _ => by
           have hp := hok.parse_ok
           rw [hph] at hp; cases hp⟩
    have hm1 :=
        full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hwp1⟩
    have hm2 :=
        full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hwp2⟩
    obtain ⟨f₁, r1, m₁', hr1, hrf1⟩ := interpFn_terminates_of_wp full_moduleOk rfl hfn hm1
    obtain ⟨f₂, r2, m₂', hr2, hrf2⟩ := interpFn_terminates_of_wp full_moduleOk rfl hfn hm2
    subst hrf1; subst hrf2
    exact ⟨f₁, f₂, false, m₁', m₂', hr1, hr2, fun h => by cases h⟩
  | some p =>
    rcases p with ⟨mv, nc, rest⟩
    let Q_top : Post [.bool] := fun r m' =>
      r = (true, ()) →
        ∃ (hd₁ : FullHdr) (j : Nat) (rest' : List UInt8),
          InitStateHdrOk hd₁ (ρ₁.base 1 + 2304#64) (1152 + ρ₁.size 2) (ρ₁.base 0) cnfBytes
            j rest' fuel ∧
          (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ fun _ => True) m'
    have hQ_ptrs : ∀ m', Q_top (true, ()) m' → ∀ a : ArrayFieldTag, ∃ off ≤ ρ₁.size 2,
        loadVal m' i64 (ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (8 * zsArrayFieldSlot a)) =
          some (ρ₁.base 2 + BitVec.ofNat 64 off) := by
      intro m' hq a
      obtain ⟨hd₁, j, rest', hok, hhd⟩ := hq rfl
      obtain ⟨off, hoff, hp⟩ := zs_initStateHdrOk_ptrs_bounded hcarve₁ hok a
      refine ⟨off, hoff, ?_⟩
      rw [zs_fullHdr_loadVal_arrSlot hhd a, hp]
    have hwp_top : fullEnv "kissat_init_state_impl" [i64, i64, i64, i64, i64] [.bool]
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
          avail, fuel, ()) m₁ Q_top (fun _ _ _ _ => False) := by
      refine zs_fullEnv_has_init_state_impl _ _ _ _
        ⟨cnfBytes, emp, rfl, hfit0_1, hfit_h1, by omega, by rw [sep_emp, hav_toNat]; exact hsep1,
         (fun _ _ _ h => by cases h),
         fun hd _ j rest' m' hok hm' _ => by
           rw [hav_toNat] at hok
           refine ⟨hd, j, rest', hok, ?_⟩
           rw [sep_assoc, sep_comm (bytes _ _), ← sep_assoc] at hm'
           rw [sep_assoc, sep_assoc] at hm'
           exact sep_mono_r (fun _ _ => trivial) hm'⟩
    have hwp_fn : Func.wp (Env.ofModule kissatModule fullEnv) fnIsi.body
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
          avail, fuel, ()) m₁ Q_top (fun _ _ _ _ => False) :=
      full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hwp_top⟩
    have hren := Func.renorm_spec (full_moduleOk.wf_mem hfn) hwp_fn
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
    have hrf : reifyFunc fnIsi.body =
        .call (as := [i64, i64, i64]) "kissat_parse_header" [.bool]
          (.var 4, .var 3, .var 2, ())
          (.jnz (.var 0) zsInitStateImplTail (.ret (.imm false, ()))) zsInitStateImplHint :=
      zs_fnInitStateImpl_reify_eq
    let k_true := zsInitStateImplTail
    have hno_kt : zsNoParseHdr k_true = true := zs_fnInitStateImpl_tail_noPh
    have hchk_kt : zsCheckPreArenas true [] 6
        (zsInsertRKinds (zsInsertRKinds Trie.empty 0
          [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal]) 5 [zsKScal]) k_true = true :=
      zs_fnInitStateImpl_tail_check
    rw [hrf] at hren
    dsimp only [denote, denoteArgs, denoteArg, pushTup, listGet?, Option.bind_some,
      Option.pure_def, wp] at hren
    obtain ⟨P_ph, E_ph, hΓ_ph, hP_ph, hE_ph⟩ := hren
    have hΓ0_ph := zs_env_ofModule_zero_exit_i hΓ_ph hE_ph
    obtain ⟨fp1, fp2, m₁p, m₂p, hph1, hph2, hp_ph, hpre_p⟩ :=
      zs_preInit_parse_header_step hvp hph hlen0 hm hin1 hfull1 hΓ0_ph.2
    have hwp_jnz := hP_ph (true, ()) m₁p hp_ph
    dsimp only [denote, denoteArg, pushTup, listGet?, Option.bind_some, wp] at hwp_jnz
    have hwp_kt := hwp_jnz.1 rfl
    have hargs0_rel : ZSTupValRel kissatZSCfg ρ₁ ρ₂
        [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal] [i64, i64, i64, i64, i64]
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
          avail, fuel, ())
        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
          avail, fuel, ()) :=
      ⟨⟨by decide, 0, Nat.zero_le _, Nat.zero_le _, by simp, by simp⟩,
       ⟨by decide, cnfBytes.length, Nat.zero_le _, by omega, rfl, rfl⟩,
       ⟨by decide, 2304, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩,
       ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩
    have henv1 : ZSEnvRel kissatZSCfg ρ₁ ρ₂ 6
        (zsInsertRKinds (zsInsertRKinds Trie.empty 0
          [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal]) 5 [zsKScal])
        (pushTup (as := [.bool]) (true, ())
          (pushTup (as := [i64, i64, i64, i64, i64])
            (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
              avail, fuel, ()) []))
        (pushTup (as := [.bool]) (true, ())
          (pushTup (as := [i64, i64, i64, i64, i64])
            (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
              avail, fuel, ()) [])) :=
      ZSEnvRel.pushRKinds (ts := [.bool]) (ks := [zsKScal]) (ZSEnvRel.init hargs0_rel)
        ⟨⟨rfl, trivial⟩, trivial⟩
    obtain ⟨fk1, fk2, r, m₁', m₂', hk1, hk2, hq_f, hpr_f⟩ :=
      zs_afterPh_lockstep hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run k_true .nil henv1 hpre_p
        hchk_kt hno_kt hwp_kt
    have hlook_ph : lookupFn kissatModule "kissat_parse_header" [i64, i64, i64] [.bool] =
        some Src.Dimacs.kissat_parse_header_body :=
      lookupFn_of_mem full_moduleOk.nodup zs_fnParseHeader_mem_lit
    let F1 := Nat.max fp1 (fk1 + 1); let F2 := Nat.max fp2 (fk2 + 1)
    have hph1' : interpFlat kissatModule F1 []
        (pushTup (as := [i64, i64, i64])
          (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64, ()) [])
        (reifyFunc Src.Dimacs.kissat_parse_header_body) m₁ = .ok (true, ()) m₁p := by
      dsimp only [interpFn, interpFunc] at hph1; rw [← hph1]
      exact interpFlat_mono (Nat.le_max_left fp1 (fk1 + 1)) (by rw [hph1]; intro h; cases h)
    have hph2' : interpFlat kissatModule F2 []
        (pushTup (as := [i64, i64, i64])
          (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64, ()) [])
        (reifyFunc Src.Dimacs.kissat_parse_header_body) m₂ = .ok (true, ()) m₂p := by
      dsimp only [interpFn, interpFunc] at hph2; rw [← hph2]
      exact interpFlat_mono (Nat.le_max_left fp2 (fk2 + 1)) (by rw [hph2]; intro h; cases h)
    let vs₁_0 : List ((t : Ty) × Val t) := pushTup (as := [i64, i64, i64, i64, i64])
      (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 +
        2304#64, avail, fuel, ()) []
    let vs₂_0 : List ((t : Ty) × Val t) := pushTup (as := [i64, i64, i64, i64, i64])
      (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 +
        2304#64, avail, fuel, ()) []
    have hjnz1 : interpFlat kissatModule F1 [] (pushTup (as := [.bool]) (true, ()) vs₁_0)
        (.jnz (.var 0) k_true (.ret (.imm false, ()))) m₁p = .ok (r, ()) m₁' := by
      have h1 : interpFlat kissatModule (fk1 + 1) [] (pushTup (as := [.bool]) (true, ()) vs₁_0)
          (.jnz (.var 0) k_true (.ret (.imm false, ()))) m₁p = .ok (r, ()) m₁' := by
        have hev0 : evalArg (pushTup (as := [.bool]) (true, ()) vs₁_0) (.var (t := .bool) 0) =
            some true := by
          simp [evalArg, pushTup, lookupV, listGet?, castTy]
        dsimp only [interpFlat]; rw [hev0]; exact hk1
      rw [← h1]
      exact interpFlat_mono (Nat.le_max_right fp1 (fk1 + 1)) (by rw [h1]; intro h; cases h)
    have hjnz2 : interpFlat kissatModule F2 [] (pushTup (as := [.bool]) (true, ()) vs₂_0)
        (.jnz (.var 0) k_true (.ret (.imm false, ()))) m₂p = .ok (r, ()) m₂' := by
      have h2 : interpFlat kissatModule (fk2 + 1) [] (pushTup (as := [.bool]) (true, ()) vs₂_0)
          (.jnz (.var 0) k_true (.ret (.imm false, ()))) m₂p = .ok (r, ()) m₂' := by
        have hev0 : evalArg (pushTup (as := [.bool]) (true, ()) vs₂_0) (.var (t := .bool) 0) =
            some true := by
          simp [evalArg, pushTup, lookupV, listGet?, castTy]
        dsimp only [interpFlat]; rw [hev0]; exact hk2
      rw [← h2]
      exact interpFlat_mono (Nat.le_max_right fp2 (fk2 + 1)) (by rw [h2]; intro h; cases h)
    refine ⟨F1 + 1, F2 + 1, r, m₁', m₂', ?_, ?_, fun hrt => ?_⟩
    · have hev1 : evalArgs (ts := [i64, i64, i64]) vs₁_0 (.var 4, .var 3, .var 2, ()) =
          some (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64, ()) :=
            by
        simp [vs₁_0, evalArgs, evalArg, pushTup, lookupV, listGet?, castTy]
      dsimp only [interpFn, interpFunc]; rw [hrf]; dsimp only [interpFlat]
      rw [hev1, hlook_ph]; dsimp only; rw [hph1']; exact hjnz1
    · have hev2 : evalArgs (ts := [i64, i64, i64]) vs₂_0 (.var 4, .var 3, .var 2, ()) =
          some (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64, ()) :=
            by
        simp [vs₂_0, evalArgs, evalArg, pushTup, lookupV, listGet?, castTy]
      dsimp only [interpFn, interpFunc]; rw [hrf]; dsimp only [interpFlat]
      rw [hev2, hlook_ph]; dsimp only; rw [hph2']; exact hjnz2
    · subst hrt
      obtain ⟨hd₁, _, _, _, hhd⟩ := hq_f rfl
      exact ⟨hpr_f rfl, hd₁, hhd⟩

/-! ## 2. `kissat_init_workspace` Framing, `kissat_tiers_init`, & Pre-Init Bridge -/

private theorem zs_envTerminates_runEnv : EnvTerminates kissatModule (runEnv kissatModule) :=
  fun _ _ _ _ _ _ _ ⟨b, f, r, hl, hr, hn, ho⟩ => ⟨b, hl, f, r, hr, hn, ho⟩

private theorem zs_init_workspace_of_steps
    {cnfPtr cnfEnd workBase avail fuel : BitVec 64} {m m_mid : Mem 64}
    (hav : 3456 ≤ avail.toNat) (hfit : workBase.toNat + avail.toNat < 2 ^ 64)
    {f_is : Nat} {r : Bool}
    (his : interpFn kissatModule f_is
      ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
        Src.Internal.kissat_init_state_impl_body⟩
      (cnfPtr, cnfEnd, workBase + 2304#64, avail - 2304#64, fuel, ()) m = .ok (r, ()) m_mid) :
    (r = false → ∃ f, interpFn kissatModule f
      ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        Src.Internal.kissat_init_workspace_body⟩
      (cnfPtr, cnfEnd, workBase, avail, fuel, ()) m = .ok (0#64, ()) m_mid) ∧
    (r = true → ∀ {f_ti : Nat} {m_fin : Mem 64},
      interpFn kissatModule f_ti
        ⟨"kissat_tiers_init", [i64], [], Src.Tiers.kissat_tiers_init_body⟩
        (workBase + 2304#64, ()) m_mid = .ok () m_fin →
      ∃ f, interpFn kissatModule f
        ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
          Src.Internal.kissat_init_workspace_body⟩
        (cnfPtr, cnfEnd, workBase, avail, fuel, ()) m = .ok (workBase + 2304#64, ()) m_fin) := by
  have hlt : avail.ult 3456 = false := by
    rw [BitVec.ult]; exact decide_eq_false (by change ¬ avail.toNat < 3456; omega)
  have hgt : (18446744073709551615 - avail).ult workBase = false := by
    rw [BitVec.ult, BitVec.toNat_sub]
    have h1 := avail.isLt
    exact decide_eq_false (by
      change ¬ (2 ^ 64 - avail.toNat + 18446744073709551615) % 2 ^ 64 < workBase.toNat; omega)
  have hlook_is : lookupFn kissatModule "kissat_init_state" [i64, i64, i64, i64, i64] [.bool] =
      some Src.Internal.kissat_init_state_body :=
    lookupFn_of_mem full_moduleOk.nodup zs_fnInitState_mem_lit
  have hlook_isi : lookupFn kissatModule "kissat_init_state_impl" [i64, i64, i64, i64,
      i64] [.bool] =
      some Src.Internal.kissat_init_state_impl_body :=
    lookupFn_of_mem full_moduleOk.nodup zs_fnInitStateImpl_mem_lit
  have hlook_ti : lookupFn kissatModule "kissat_tiers_init" [i64] [] =
      some Src.Tiers.kissat_tiers_init_body :=
    lookupFn_of_mem full_moduleOk.nodup zs_fnTiersInit_mem_lit
  have his_wp : Func.wp (runEnv kissatModule) Src.Internal.kissat_init_state_body
      (cnfPtr, cnfEnd, workBase + 2304#64, avail - 2304#64, fuel, ()) m
      (fun res m' => res = (r, ()) ∧ m' = m_mid) (fun _ _ _ _ => False) := by
    dsimp only [Func.wp, Src.Internal.kissat_init_state_body, wp, vals, Arg.val]
    exact ⟨fun res m' => res = (r, ()) ∧ m' = m_mid, fun _ _ _ _ => False,
      ⟨Src.Internal.kissat_init_state_impl_body, f_is, .ok (r, ()) m_mid, hlook_isi, his,
        (fun h => by cases h), ⟨rfl, rfl⟩⟩,
      fun _ _ ⟨hr, hm⟩ => ⟨hr, hm⟩, fun _ _ _ _ h => h⟩
  have his_run : ∃ f_s, interpFunc kissatModule f_s Src.Internal.kissat_init_state_body
      (cnfPtr, cnfEnd, workBase + 2304#64, avail - 2304#64, fuel, ()) m = .ok (r, ()) m_mid := by
    have hren := Func.renorm_spec (full_moduleOk.wf_mem zs_fnInitState_mem_lit) his_wp
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
    obtain ⟨f_s, res, hrun, hne, hok⟩ := wp_terminates_flat zs_envTerminates_runEnv _ _
      (reifyFunc Src.Internal.kissat_init_state_body) (by t_kernel_rfl) [] [] _ _ .nil hren
    cases res with
    | outOfFuel => exact False.elim (hne rfl)
    | ub => exact False.elim hok
    | exit _ _ _ => exact False.elim hok
    | ok rv m' => rcases hok with ⟨rfl, rfl⟩; exact ⟨f_s, hrun⟩
  obtain ⟨f_s, hf_s⟩ := his_run
  have hrun_iw : ∀ (Q : Post [i64]),
      Func.wp (runEnv kissatModule) Src.Internal.kissat_init_workspace_body
        (cnfPtr, cnfEnd, workBase, avail, fuel, ()) m Q (fun _ _ _ _ => False) →
      ∃ f res m', interpFn kissatModule f
        ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
          Src.Internal.kissat_init_workspace_body⟩
        (cnfPtr, cnfEnd, workBase, avail, fuel, ()) m = .ok res m' ∧ Q res m' := by
    intro Q hwp
    have hren := Func.renorm_spec (full_moduleOk.wf_mem zs_fnInitWorkspace_mem_lit) hwp
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
    obtain ⟨f, res, hrun, hne, hok⟩ := wp_terminates_flat zs_envTerminates_runEnv _ _
      (reifyFunc Src.Internal.kissat_init_workspace_body) (by t_kernel_rfl) [] [] _ _ .nil hren
    cases res with
    | outOfFuel => exact False.elim (hne rfl)
    | ub => exact False.elim hok
    | exit _ _ _ => exact False.elim hok
    | ok rv m' => exact ⟨f, rv, m', hrun, hok⟩
  constructor
  · intro hr; subst hr
    have hwp : Func.wp (runEnv kissatModule) Src.Internal.kissat_init_workspace_body
        (cnfPtr, cnfEnd, workBase, avail, fuel, ()) m
        (fun rv m' => rv = (0#64, ()) ∧ m' = m_mid) (fun _ _ _ _ => False) := by
      simp only [Func.wp, Src.Internal.kissat_init_workspace_body, wp_let_cmp_eq, wp_let_sub_eq,
        wp_let_add_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
        CmpOp.evalBits, liftCmp, lift2, cast_eq]
      rw [hlt, hgt]
      refine ⟨(fun h => by cases h), fun _ => ⟨(fun h => by cases h), fun _ => ?_⟩⟩
      dsimp only [wp, vals, Arg.val]
      refine ⟨fun rv m' => rv = (false, ()) ∧ m' = m_mid, fun _ _ _ _ => False,
        ⟨Src.Internal.kissat_init_state_body, f_s, .ok (false, ()) m_mid, hlook_is, hf_s,
          (fun h => by cases h), ⟨rfl, rfl⟩⟩,
        fun _ _ ⟨hrv, hm'⟩ => by subst hrv; subst hm'; exact ⟨(fun h => by cases h), fun _ => ⟨rfl,
          rfl⟩⟩,
        fun _ _ _ _ h => h⟩
    obtain ⟨f, rv, m', hrun, hrv, hm'⟩ := hrun_iw _ hwp
    subst hrv; subst hm'; exact ⟨f, hrun⟩
  · intro hr; subst hr; intro f_ti m_fin hti
    have hwp : Func.wp (runEnv kissatModule) Src.Internal.kissat_init_workspace_body
        (cnfPtr, cnfEnd, workBase, avail, fuel, ()) m
        (fun rv m' => rv = (workBase + 2304#64, ()) ∧ m' = m_fin) (fun _ _ _ _ => False) := by
      simp only [Func.wp, Src.Internal.kissat_init_workspace_body, wp_let_cmp_eq, wp_let_sub_eq,
        wp_let_add_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
        CmpOp.evalBits, liftCmp, lift2, cast_eq]
      rw [hlt, hgt]
      refine ⟨(fun h => by cases h), fun _ => ⟨(fun h => by cases h), fun _ => ?_⟩⟩
      dsimp only [wp, vals, Arg.val]
      refine ⟨fun rv m' => rv = (true, ()) ∧ m' = m_mid, fun _ _ _ _ => False,
        ⟨Src.Internal.kissat_init_state_body, f_s, .ok (true, ()) m_mid, hlook_is, hf_s,
          (fun h => by cases h), ⟨rfl, rfl⟩⟩,
        fun _ _ ⟨hrv, hm'⟩ => by
          subst hrv; subst hm'
          refine ⟨fun _ => ?_, (fun h => by cases h)⟩
          exact ⟨fun _ m'' => m'' = m_fin, fun _ _ _ _ => False,
            ⟨Src.Tiers.kissat_tiers_init_body, f_ti, .ok () m_fin, hlook_ti, hti,
              (fun h => by cases h), rfl⟩,
            fun _ _ hm'' => by subst hm''; exact ⟨rfl, rfl⟩, fun _ _ _ _ h => h⟩,
        fun _ _ _ _ h => h⟩
    obtain ⟨f, rv, m', hrun, hrv, hm'⟩ := hrun_iw _ hwp
    subst hrv; subst hm'; exact ⟨f, hrun⟩

private theorem zs_tiers_init_replaces_ext {workBase : BitVec 64}
    {wExt : List UInt8} (hwExt : wExt.length = 2304)
    {m_inner : Mem 64} (hdj : (wExt.At workBase).inter m_inner = ∅)
    {sw : BitVec 64} (hsw : loadVal m_inner i64 (workBase + 2304#64 + 560#64) = some sw) :
    ∃ f m_fin,
      interpFn kissatModule f
        ⟨"kissat_tiers_init", [i64], [], Src.Tiers.kissat_tiers_init_body⟩
        (workBase + 2304#64, ()) ((wExt.At workBase).union m_inner) = .ok () m_fin ∧
      m_fin = ((bytesOf (t := i64) (m6InitExt sw)).At workBase).union m_inner ∧
      ((bytesOf (t := i64) (m6InitExt sw)).At workBase).inter m_inner = ∅ := by
  have hfn := zs_fnTiersInit_mem_lit
  obtain ⟨ext, hext_len, hext_arr⟩ :=
    region_to_array64 (a := workBase) 288 (by decide) ⟨wExt, hwExt, rfl⟩
  unfold loadVal at hsw
  rw [mem_loadInt_def, show i64.bytes = 8 from rfl] at hsw
  cases hbs : m_inner.loadBytes (workBase + 2304#64 + 560#64) 8 with
  | none => rw [hbs] at hsw; cases hsw
  | some bs =>
    rw [hbs] at hsw
    simp only [Option.map_some, Option.bind_some, ofBits, Option.some.injEq] at hsw
    have hbs_len : bs.length = 8 := (zs_loadBytes_eq_some_iff.mp hbs).1
    have hbs_eq : Int.toBytes 8 sw.toInt = bs := by
      rw [← hsw, ← Int.toBytes_emod]
      have htake : (BitVec.ofInt 64 (Int.ofBytes bs)).toInt.take (8 * 8) =
          (Int.ofBytes bs).take (8 * 8) := by
        simp only [Int.take, BitVec.toInt_eq_msb_cond]
        have hpos : (0 : Int) < 2 ^ (8 * 8) := by decide
        have hx : ((BitVec.ofInt 64 (Int.ofBytes bs)).toNat : Int) =
            (Int.ofBytes bs) % (2 ^ (8 * 8) : Int) := by
          rw [BitVec.toNat_ofInt]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
        rw [hx]
        cases (BitVec.ofInt 64 (Int.ofBytes bs)).msb
        · simp
        · simp only [↓reduceIte]
          rw [show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ (8 * 8) by decide,
            Int.sub_emod_right, Int.emod_emod]
      rw [htake, Int.toBytes_emod, ← hbs_len, Int.toBytes_ofBytes_all]
    have hsub_sw : ZSSubMem (bs.At (workBase + 2304#64 + 560#64)) m_inner := by
      intro p b hpb
      have hpm : p ∈ bs.At (workBase + 2304#64 + 560#64) :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hpm
      rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx bs _ i (by omega) (by omega),
        List.getElem?_eq_getElem hi] at hpb
      cases hpb
      have hg := (zs_loadBytes_eq_some_iff.mp hbs).2 i (by omega)
      rw [← ExtHashMap.get?_eq_getElem?, hg, List.getElem?_eq_getElem hi]
    obtain ⟨r_sw, hr_sw⟩ := zs_subMem_exists_frame hsub_sw
    have hcell_sw : (cell64 (workBase + 2304#64 + 560#64) sw ⋆ Eq r_sw) m_inner :=
      sep_mono (fun x hx => by subst hx; dsimp only [cell64]; rw [hbs_eq]) hr_sw
    have hp_sub : workBase + 2304#64 - BitVec.ofNat 64 m6ExtBytes = workBase := by
      rw [show BitVec.ofNat 64 m6ExtBytes = 2304#64 from rfl, BitVec.add_sub_cancel]
    have hmid_wm : (wmMem false (workBase + 2304#64) sw ext ⋆ Eq r_sw)
        ((wExt.At workBase).union m_inner) := by
      unfold wmMem; simp only [Bool.false_eq_true, ↓reduceIte, hp_sub, m6SwitchedOff]
      rw [sep_assoc]
      exact sep_iff.mpr ⟨wExt.At workBase, m_inner, rfl, hdj, hext_arr, hcell_sw⟩
    have hwp : fullEnv "kissat_tiers_init" [i64] [] (workBase + 2304#64, ())
        ((wExt.At workBase).union m_inner)
        (fun _ m' => (wmMem false (workBase + 2304#64) sw (m6InitExt sw) ⋆ Eq r_sw) m')
        (fun _ _ _ _ => False) :=
      zs_fullEnv_has_tiers_init _ _ _ _ ⟨sw, ext, Eq r_sw, hext_len, hmid_wm, fun _ h => h⟩
    have hwp_m :=
        full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hwp⟩
    obtain ⟨f, _, m_fin, hrun, hpost⟩ := interpFn_terminates_of_wp full_moduleOk rfl hfn hwp_m
    unfold wmMem at hpost
    simp only [Bool.false_eq_true, ↓reduceIte, hp_sub, m6SwitchedOff] at hpost
    rw [sep_assoc] at hpost
    rcases sep_iff.mp hpost with ⟨m_ext', m_in', hu', hdj', hm_ext', hm_in'⟩
    have hm_ext_eq : m_ext' = (bytesOf (t := i64) (m6InitExt sw)).At workBase := by
      rw [array64_eq_array] at hm_ext'
      have hm6_len : (m6InitExt sw).length = 288 := by
        simp only [m6InitExt, List.length_set, List.length_replicate, m6ExtWords]
      exact array_eq_bytesOf (t := i64) workBase (m6InitExt sw)
        (by rw [hm6_len]; decide) hm_ext'
    have hm_in_eq : m_in' = m_inner := by
      rcases sep_iff.mp hcell_sw with ⟨c1, r1, hu1, _, hc1, hr1⟩
      rcases sep_iff.mp hm_in' with ⟨c2, r2, hu2, _, hc2, hr2⟩
      subst hr1; subst hr2
      have hceq : c2 = c1 := by
        dsimp only [cell64] at hc1 hc2; rw [← hc1, ← hc2]
      rw [← hu1, ← hu2, hceq]
    subst hm_ext_eq; subst hm_in_eq; subst hu'
    exact ⟨f, _, hrun, rfl, hdj'⟩

private theorem zs_add_ext_memRel {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    {bs_ext : List UInt8} (hlen : bs_ext.length = 2304)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    (hdj1 : (bs_ext.At (ρ₁.base 1)).inter m₁ = ∅)
    (hdj2 : (bs_ext.At (ρ₂.base 1)).inter m₂ = ∅) :
    ZSMemRel kissatZSCfg ρ₁ ρ₂
      ((bs_ext.At (ρ₁.base 1)).union m₁) ((bs_ext.At (ρ₂.base 1)).union m₂) := by
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have hsz1_2 : 3456 ≤ ρ₂.size 1 := hvp.valid₂.structSize 1 (by decide) fullM6HdrDesc rfl
  have hget : ∀ (ρ : Placement) (m : Mem 64) (p : BitVec 64),
      (bs_ext.At (ρ.base 1)).inter m = ∅ →
      ((bs_ext.At (ρ.base 1)).union m).get? p =
        if p ∈ bs_ext.At (ρ.base 1) then (bs_ext.At (ρ.base 1)).get? p else m.get? p := by
    intro ρ m p hdj
    rw [union_comm_of_disjoint _ _ hdj, ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union]
    by_cases hp : p ∈ bs_ext.At (ρ.base 1)
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp)
      simp only [hp, ↓reduceIte, hb, Option.some_or, ExtHashMap.get?_eq_getElem?]
    · simp only [hp, ↓reduceIte, Std.ExtHashMap.getElem?_eq_none hp, Option.none_or,
        ExtHashMap.get?_eq_getElem?]
  have hmem_iff : ∀ (r : RegionId) (hr : r < 3) (o : Nat) (ho : o < ρ₁.size r),
      (ρ₁.base r + BitVec.ofNat 64 o ∈ bs_ext.At (ρ₁.base 1) ↔ r = 1 ∧ o < 2304) ∧
      (ρ₂.base r + BitVec.ofNat 64 o ∈ bs_ext.At (ρ₂.base 1) ↔ r = 1 ∧ o < 2304) := by
    intro r hr o ho
    constructor
    · rw [mem_At_iff, hlen]; constructor
      · rintro ⟨i, hi, heq⟩
        have hr1 : r = 1 := by
          by_cases h : r = 1; · exact h
          · exfalso; exact hvp.valid₁.disjoint r hr 1 (by decide) h _ ⟨o, ho, rfl⟩
              ⟨i, by omega, heq⟩
        subst hr1
        have hoo := hvp.valid₁.add_ofNat_inj (by decide) (Nat.le_of_lt ho) (by omega) heq
        exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, hlt⟩; exact ⟨o, hlt, rfl⟩
    · rw [mem_At_iff, hlen]; constructor
      · rintro ⟨i, hi, heq⟩
        have hr1 : r = 1 := by
          by_cases h : r = 1; · exact h
          · exfalso; exact hvp.valid₂.disjoint r hr 1 (by decide) h _
              ⟨o, (hvp.sameSize r hr) ▸ ho, rfl⟩ ⟨i, by omega, heq⟩
        subst hr1
        have hoo := hvp.valid₂.add_ofNat_inj (by decide)
          (Nat.le_of_lt ((hvp.sameSize 1 (by decide)) ▸ ho)) (by omega) heq
        exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, hlt⟩; exact ⟨o, hlt, rfl⟩
  refine
    { dom₁ := fun p hp => by
        rw [hget _ _ p hdj1] at hp; split at hp
        · next hmem =>
          obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hmem
          rw [hlen] at hi; exact ⟨1, by decide, i, by omega, rfl⟩
        · exact hm.dom₁ p hp
      dom₂ := fun p hp => by
        rw [hget _ _ p hdj2] at hp; split at hp
        · next hmem =>
          obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hmem
          rw [hlen] at hi; exact ⟨1, by decide, i, by omega, rfl⟩
        · exact hm.dom₂ p hp
      mappedEq := fun r hr o ho => by
        rw [hget _ _ _ hdj1, hget _ _ _ hdj2]
        have ⟨h1, h2⟩ := hmem_iff r hr o ho
        by_cases h1in : r = 1 ∧ o < 2304
        · have m1 := h1.mpr h1in; have m2 := h2.mpr h1in
          simp only [m1, m2, ↓reduceIte, ExtHashMap.get?_eq_getElem?,
            Std.ExtHashMap.mem_iff_isSome_getElem?.mp m1,
            Std.ExtHashMap.mem_iff_isSome_getElem?.mp m2]
        · have m1 : ¬ ρ₁.base r + BitVec.ofNat 64 o ∈ bs_ext.At (ρ₁.base 1) :=
            fun h => h1in (h1.mp h)
          have m2 : ¬ ρ₂.base r + BitVec.ofNat 64 o ∈ bs_ext.At (ρ₂.base 1) :=
            fun h => h1in (h2.mp h)
          simp only [m1, m2, ↓reduceIte]; exact hm.mappedEq r hr o ho
      scalarBytes := fun r hr o ho hsc => by
        rw [hget _ _ _ hdj1, hget _ _ _ hdj2]
        have ⟨h1, h2⟩ := hmem_iff r hr o ho
        by_cases h1in : r = 1 ∧ o < 2304
        · have m1 := h1.mpr h1in; have m2 := h2.mpr h1in
          rcases h1in with ⟨rfl, hlt⟩
          simp only [m1, m2, ↓reduceIte]
          rw [get?_At_idx bs_ext _ o (by omega) (by omega),
            get?_At_idx bs_ext _ o (by omega) (by omega)]
        · have m1 : ¬ ρ₁.base r + BitVec.ofNat 64 o ∈ bs_ext.At (ρ₁.base 1) :=
            fun h => h1in (h1.mp h)
          have m2 : ¬ ρ₂.base r + BitVec.ofNat 64 o ∈ bs_ext.At (ρ₂.base 1) :=
            fun h => h1in (h2.mp h)
          simp only [m1, m2, ↓reduceIte]; exact hm.scalarBytes r hr o ho hsc
      fieldRanges₁ := fun r hr sd hsd fr hfr => by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
        unfold ZSCfg.struct? kissatZSCfg at hsd
        rcases hr3 with rfl | rfl | rfl
        · cases hsd
        · cases hsd; cases hfr
        · cases hsd
      fieldRanges₂ := fun r hr sd hsd fr hfr => by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
        unfold ZSCfg.struct? kissatZSCfg at hsd
        rcases hr3 with rfl | rfl | rfl
        · cases hsd
        · cases hsd; cases hfr
        · cases hsd
      ptrSlots := fun r hr sd hsd q hne v₁ v₂ hl₁ hl₂ => ?_ }
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
  rcases hr3 with rfl | rfl | rfl
  · cases hsd
  · cases hsd
    have hq_ge : 288 ≤ q ∧ 8 * q + 8 ≤ 3456 := by
      have hq8 : 8 * q + 8 ≤ 3456 := by
        by_cases h : 8 * q + 8 ≤ 3456; · exact h
        · exfalso; apply hne; unfold fullM6HdrDesc ZSStructDesc.slotKind; simp [h]
      by_cases hlt : q < 288
      · exfalso; apply hne
        unfold fullM6HdrDesc ZSStructDesc.slotKind; simp only [hq8, ↓reduceIte]
        have hfind : ∀ (qs : List Nat) (t : Trie ZSCellKind) (k : Nat), k < 288 →
            t.find? k = none →
            (qs.foldl (fun acc q => acc.insert (288 + q) (.ptr 2 true)) t).find? k = none := by
          intro qs; induction qs with
          | nil => intro t k _ ht; exact ht
          | cons x xs ih =>
            intro t k hk ht; simp only [List.foldl_cons]
            exact ih _ k hk (by rw [Trie.find?_insert_ne _ _ (by omega)]; exact ht)
        unfold fullM6HdrPtrCells
        rw [hfind zsFullHdrDataPtrQs (Trie.empty.insert 290 (.ptr 0 true)) q hlt
          (by rw [Trie.find?_insert_ne _ _ (by omega), Trie.find?_empty])]; rfl
      · omega
    have hld_eq : ∀ (ρ : Placement) (hV : ZSValidPlacement kissatZSCfg ρ) (m : Mem 64)
        (hdj : (bs_ext.At (ρ.base 1)).inter m = ∅),
        loadVal ((bs_ext.At (ρ.base 1)).union m) i64 (ρ.base 1 + BitVec.ofNat 64 (8 * q)) =
          loadVal m i64 (ρ.base 1 + BitVec.ofNat 64 (8 * q)) := by
      intro ρ hV m hdj
      apply zs_loadVal_congr; intro i hi
      rw [show i64.bytes = 8 from rfl] at hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hget ρ m _ hdj]
      have hnot : ρ.base 1 + BitVec.ofNat 64 (8 * q + i) ∉ bs_ext.At (ρ.base 1) := by
        intro hm_in; obtain ⟨j, hj, heq⟩ := (mem_At_iff _ _ _).mp hm_in
        rw [hlen] at hj
        have hsz : 3456 ≤ ρ.size 1 := hV.structSize 1 (by decide) fullM6HdrDesc rfl
        have := hV.add_ofNat_inj (by decide) (by omega) (by omega) heq; omega
      simp only [hnot, ↓reduceIte]
    rw [hld_eq ρ₁ hvp.valid₁ m₁ hdj1] at hl₁
    rw [hld_eq ρ₂ hvp.valid₂ m₂ hdj2] at hl₂
    exact hm.ptrSlots 1 (by decide) fullM6HdrDesc rfl q hne v₁ v₂ hl₁ hl₂
  · cases hsd

private theorem zs_split_work_inner {ρ : Placement} (hV : ZSValidPlacement kissatZSCfg ρ)
    (hsz1 : ρ.size 1 = 3456) (hcarve : ρ.base 2 = ρ.base 1 + 3456#64)
    {cnfBytes wInit : List UInt8}
    (hlen0 : cnfBytes.length = ρ.size 0) (hw : wInit.length = 3456 + ρ.size 2) :
    let wExt := wInit.take 2304
    let wRest := wInit.drop 2304
    let m_in := (cnfBytes.At (ρ.base 0)).union (wRest.At (ρ.base 1 + 2304#64))
    wExt.length = 2304 ∧ wRest.length = 1152 + ρ.size 2 ∧
    (cnfBytes.At (ρ.base 0)).inter (wRest.At (ρ.base 1 + 2304#64)) = ∅ ∧
    (wExt.At (ρ.base 1)).inter m_in = ∅ ∧
    (cnfBytes.At (ρ.base 0)).union (wInit.At (ρ.base 1)) = (wExt.At (ρ.base 1)).union m_in ∧
    (∀ p, (m_in.get? p).isSome = true → ∃ r < 3, inRegion ρ r p) ∧
    (∀ o, o < ρ.size 0 → m_in.get? (ρ.base 0 + BitVec.ofNat 64 o) = cnfBytes[o]?) ∧
    (∀ o, o < 2304 → m_in.get? (ρ.base 1 + BitVec.ofNat 64 o) = none) ∧
    (∀ o, 2304 ≤ o → o < 3456 → m_in.get? (ρ.base 1 + BitVec.ofNat 64 o) = wInit[o]?) ∧
    (∀ o, o < ρ.size 2 → m_in.get? (ρ.base 2 + BitVec.ofNat 64 o) = wInit[3456 + o]?) := by
  intro wExt wRest m_in
  have hmax0 : ρ.size 0 ≤ qbe3MaxBytes := hV.size_le_max (by decide)
  have hmax2 : ρ.size 2 ≤ qbe3MaxBytes := hV.size_le_max (by decide)
  have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
  have hlE : wExt.length = 2304 := List.length_take_of_le (by omega)
  have hlR : wRest.length = 1152 + ρ.size 2 := by rw [List.length_drop, hw]; omega
  have hR_inReg : ∀ p, p ∈ wRest.At (ρ.base 1 + 2304#64) →
      (∃ o, 2304 ≤ o ∧ o < 3456 ∧ p = ρ.base 1 + BitVec.ofNat 64 o) ∨
      (∃ o, o < ρ.size 2 ∧ p = ρ.base 2 + BitVec.ofNat 64 o) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hp
    rw [hlR] at hj
    by_cases hj1 : j < 1152
    · left; refine ⟨2304 + j, by omega, by omega, ?_⟩
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    · right; refine ⟨j - 1152, by omega, ?_⟩
      rw [hcarve, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
        show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (ρ.base 1 + ·) (congrArg (BitVec.ofNat 64) (by omega))
  have hdj0R : (cnfBytes.At (ρ.base 0)).inter (wRest.At (ρ.base 1 + 2304#64)) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    obtain ⟨i, hi, hi_eq⟩ := (mem_At_iff _ _ _).mp hp.1
    rcases hR_inReg p hp.2 with ⟨o, _, ho, ho_eq⟩ | ⟨o, ho, ho_eq⟩
    · exact hV.disjoint 0 (by decide) 1 (by decide) (by decide) p
        ⟨i, hlen0 ▸ hi, hi_eq⟩ ⟨o, by omega, ho_eq⟩
    · exact hV.disjoint 0 (by decide) 2 (by decide) (by decide) p
        ⟨i, hlen0 ▸ hi, hi_eq⟩ ⟨o, ho, ho_eq⟩
  have hdjER : (wExt.At (ρ.base 1)).inter (wRest.At (ρ.base 1 + 2304#64)) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    obtain ⟨i, hi, hi_eq⟩ := (mem_At_iff _ _ _).mp hp.1
    rw [hlE] at hi
    rcases hR_inReg p hp.2 with ⟨o, ho1, ho2, ho_eq⟩ | ⟨o, ho, ho_eq⟩
    · have := hV.add_ofNat_inj (by decide) (by omega) (by omega) (hi_eq.symm.trans ho_eq); omega
    · exact hV.disjoint 1 (by decide) 2 (by decide) (by decide) p
        ⟨i, by omega, hi_eq⟩ ⟨o, ho, ho_eq⟩
  have hdjE0 : (wExt.At (ρ.base 1)).inter (cnfBytes.At (ρ.base 0)) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    obtain ⟨i, hi, hi_eq⟩ := (mem_At_iff _ _ _).mp hp.1; rw [hlE] at hi
    obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp hp.2
    exact hV.disjoint 1 (by decide) 0 (by decide) (by decide) p
      ⟨i, by omega, hi_eq⟩ ⟨j, hlen0 ▸ hj, hj_eq⟩
  have hdjEm : (wExt.At (ρ.base 1)).inter m_in = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    have hm_in : p ∈ cnfBytes.At (ρ.base 0) ∨ p ∈ wRest.At (ρ.base 1 + 2304#64) := by
      have h1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.2
      dsimp only [m_in] at h1; rw [union_eq, getElem?_union] at h1
      cases hR : (wRest.At (ρ.base 1 + 2304#64))[p]? with
      | some _ => exact Or.inr (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hR]; rfl))
      | none =>
        rw [hR, Option.none_or] at h1; exact Or.inl (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr h1)
    rcases hm_in with h0 | hR
    · exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdjE0 p
        (by rw [inter_eq, mem_inter_iff]; exact ⟨hp.1, h0⟩)
    · exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdjER p
        (by rw [inter_eq, mem_inter_iff]; exact ⟨hp.1, hR⟩)
  have hAt_w : wInit.At (ρ.base 1) = (wExt.At (ρ.base 1)).union (wRest.At (ρ.base 1 + 2304#64)) :=
      by
    have happ : wInit = wExt ++ wRest := (List.take_append_drop 2304 wInit).symm
    have hsep := Mem.At_append_sep wExt wRest (ρ.base 1) (by rw [hlE, hlR]; omega)
    have heq : (Eq (wExt.At (ρ.base 1)) ⋆
        Eq (wRest.At (ρ.base 1 + 2304#64))) (wInit.At (ρ.base 1)) := by
      rw [happ, ← hlE]; rw [← hsep]
    rcases sep_iff.mp heq with ⟨_, _, hu, _, rfl, rfl⟩
    exact hu.symm
  have hreassoc : (cnfBytes.At (ρ.base 0)).union (wInit.At (ρ.base 1)) =
      (wExt.At (ρ.base 1)).union m_in := by
    rw [hAt_w]; dsimp only [m_in]
    apply Std.ExtHashMap.ext_getElem?; intro p
    simp only [union_eq, getElem?_union]
    cases hR : (wRest.At (ρ.base 1 + 2304#64))[p]? with
    | some v => simp [Option.some_or]
    | none =>
      simp only [Option.none_or]
      cases hE : (wExt.At (ρ.base 1))[p]? with
      | none => simp
      | some v =>
        have hpE : p ∈ wExt.At (ρ.base 1) :=
          Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hE]; rfl)
        have hnot0 : p ∉ cnfBytes.At (ρ.base 0) := fun hp0 =>
          Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdjE0 p
            (by rw [inter_eq, mem_inter_iff]; exact ⟨hpE, hp0⟩)
        rw [Std.ExtHashMap.getElem?_eq_none hnot0]; rfl
  refine ⟨hlE, hlR, hdj0R, hdjEm, hreassoc, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hmem : p ∈ m_in := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
      (by simpa [ExtHashMap.get?_eq_getElem?] using hp)
    have h1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem
    dsimp only [m_in] at h1; rw [union_eq, getElem?_union] at h1
    cases hR : (wRest.At (ρ.base 1 + 2304#64))[p]? with
    | some _ =>
      have hpR : p ∈ wRest.At (ρ.base 1 + 2304#64) :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hR]; rfl)
      rcases hR_inReg p hpR with ⟨o, _, ho, rfl⟩ | ⟨o, ho, rfl⟩
      · exact ⟨1, by decide, o, by omega, rfl⟩
      · exact ⟨2, by decide, o, ho, rfl⟩
    | none =>
      rw [hR, Option.none_or] at h1
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr h1)
      exact ⟨0, by decide, i, hlen0 ▸ hi, rfl⟩
  · intro o ho
    have hnotR : ρ.base 0 + BitVec.ofNat 64 o ∉ wRest.At (ρ.base 1 + 2304#64) := fun hR =>
      Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj0R _
        (by rw [inter_eq, mem_inter_iff]; exact ⟨(mem_At_iff _ _ _).mpr ⟨o, hlen0.symm ▸ ho, rfl⟩,
          hR⟩)
    dsimp only [m_in]; rw [ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      Std.ExtHashMap.getElem?_eq_none hnotR, Option.none_or, ← ExtHashMap.get?_eq_getElem?,
      get?_At_idx cnfBytes _ o (by omega) (by omega)]
  · intro o ho
    have hnot0 : ρ.base 1 + BitVec.ofNat 64 o ∉ cnfBytes.At (ρ.base 0) := fun h0 =>
      Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdjE0 _
        (by rw [inter_eq, mem_inter_iff]; exact ⟨(mem_At_iff _ _ _).mpr ⟨o, by omega, rfl⟩, h0⟩)
    have hnotR : ρ.base 1 + BitVec.ofNat 64 o ∉ wRest.At (ρ.base 1 + 2304#64) := fun hR =>
      Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdjER _
        (by rw [inter_eq, mem_inter_iff]; exact ⟨(mem_At_iff _ _ _).mpr ⟨o, by omega, rfl⟩, hR⟩)
    dsimp only [m_in]; rw [ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      Std.ExtHashMap.getElem?_eq_none hnotR, Std.ExtHashMap.getElem?_eq_none hnot0]; rfl
  · intro o ho1 ho2
    have ha : ρ.base 1 + BitVec.ofNat 64 o = ρ.base 1 + 2304#64 + BitVec.ofNat 64 (o - 2304) := by
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]; exact congrArg (ρ.base 1 + ·) (congrArg (BitVec.ofNat 64) (by omega))
    have hR : (wRest.At (ρ.base 1 + 2304#64))[ρ.base 1 + BitVec.ofNat 64 o]? = wInit[o]? := by
      rw [ha, ← ExtHashMap.get?_eq_getElem?, get?_At_idx wRest _ (o - 2304) (by omega) (by omega)]
      simp only [wRest, List.getElem?_drop, show 2304 + (o - 2304) = o by omega]
    dsimp only [m_in]; rw [ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union, hR,
      List.getElem?_eq_getElem (by omega), Option.some_or]
  · intro o ho
    have ha : ρ.base 2 + BitVec.ofNat 64 o = ρ.base 1 + 2304#64 + BitVec.ofNat 64 (1152 + o) := by
      rw [hcarve, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
        show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (ρ.base 1 + ·) (congrArg (BitVec.ofNat 64) (by omega))
    have hR : (wRest.At (ρ.base 1 + 2304#64))[ρ.base 2 + BitVec.ofNat 64 o]? = wInit[3456 + o]? :=
        by
      rw [ha, ← ExtHashMap.get?_eq_getElem?, get?_At_idx wRest _ (1152 + o) (by omega) (by omega)]
      simp only [wRest, List.getElem?_drop, show 2304 + (1152 + o) = 3456 + o by omega]
    dsimp only [m_in]; rw [ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union, hR,
      List.getElem?_eq_getElem (by omega), Option.some_or]

/-! ## 3. Unified, Cross-Placement (`ρ_canon → ρ₂`), & Same-Placement (`ρ → ρ`) Theorems -/

private theorem kissat_init_workspace_zs_reloc_gen
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hsz1_eq : ρ₁.size 1 = 3456)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hlen0 : cnfBytes.length = ρ₁.size 0)
    (hw1 : wInit₁.length = 3456 + ρ₁.size 2) (hw2 : wInit₂.length = 3456 + ρ₂.size 2)
    (heq : zsKissatWorkScalEq wInit₁ wInit₂)
    (fuel : BitVec 64)
    {PostRel : Mem 64 → Mem 64 → Prop}
    (hpost_run : ∀ {Q_top : Post [.bool]} {tf : TFlat [.bool]} {nv : Nat} {env : Trie ZSVarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {ls₁ ls₂ : List (GroupFrame [.bool])}
      {ls_d : List ((ts : List Ty) × Cont ts)} {m₁a m₂a : Mem 64},
      ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁a m₂a →
      (∀ o, 2304 ≤ o → o < 3456 → (m₁a.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true) →
      zsCheckPostArenas nv env tf = true →
      wp (Env.ofModule kissatModule fullEnv) Q_top (fun _ _ _ _ => False)
        (denote Val Cont tf vs₁ ls_d) m₁a →
      ∃ f₁ f₂ m₁' m₂',
        interpFlat kissatModule f₁ ls₁ vs₁ tf m₁a = .ok (true, ()) m₁' ∧
        interpFlat kissatModule f₂ ls₂ vs₂ tf m₂a = .ok (true, ()) m₂' ∧
        Q_top (true, ()) m₁' ∧
        PostRel m₁' m₂')
    (hpost_addExt : ∀ {bs_ext : List UInt8} {m₁a m₂a : Mem 64},
      bs_ext.length = 2304 → PostRel m₁a m₂a →
      (bs_ext.At (ρ₁.base 1)).inter m₁a = ∅ →
      (bs_ext.At (ρ₂.base 1)).inter m₂a = ∅ →
      PostRel ((bs_ext.At (ρ₁.base 1)).union m₁a) ((bs_ext.At (ρ₂.base 1)).union m₂a))
    (hpost_sw : ∀ {m₁a m₂a : Mem 64} {sw : BitVec 64},
      PostRel m₁a m₂a →
      loadVal m₁a i64 (ρ₁.base 1 + 2304#64 + 560#64) = some sw →
      loadVal m₂a i64 (ρ₂.base 1 + 2304#64 + 560#64) = some sw) :
    let fnIw : Fn := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩
    let avail : BitVec 64 := BitVec.ofNat 64 (3456 + ρ₁.size 2)
    let m₁ := (cnfBytes.At (ρ₁.base 0)).union (wInit₁.At (ρ₁.base 1))
    let m₂ := (cnfBytes.At (ρ₂.base 0)).union (wInit₂.At (ρ₂.base 1))
    ∃ f₁ f₂, ∃ ok : Bool, ∃ m₁' m₂',
      interpFn kissatModule f₁ fnIw
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1, avail, fuel, ()) m₁ =
          .ok (if ok then ρ₁.base 1 + 2304#64 else 0#64, ()) m₁' ∧
      interpFn kissatModule f₂ fnIw
        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1, avail, fuel, ()) m₂ =
          .ok (if ok then ρ₂.base 1 + 2304#64 else 0#64, ()) m₂' ∧
      (ok = true → PostRel m₁' m₂') := by
  intro fnIw avail m₁ m₂
  have hsz1_2 : ρ₂.size 1 = 3456 := (hvp.sameSize 1 (by decide)).symm.trans hsz1_eq
  have hsz0_2 : cnfBytes.length = ρ₂.size 0 := hlen0.trans (hvp.sameSize 0 (by decide))
  have hsz2_eq : ρ₁.size 2 = ρ₂.size 2 := hvp.sameSize 2 (by decide)
  obtain ⟨hlE1, hlR1, hdj0R1, hdjEm1, hre1, hdom1, hg0_1, hg1a_1, hg1b_1, hg2_1⟩ :=
    zs_split_work_inner hvp.valid₁ hsz1_eq hcarve₁ hlen0 hw1
  obtain ⟨hlE2, hlR2, hdj0R2, hdjEm2, hre2, hdom2, hg0_2, hg1a_2, hg1b_2, hg2_2⟩ :=
    zs_split_work_inner hvp.valid₂ hsz1_2 hcarve₂ hsz0_2 hw2
  let m_in₁ := (cnfBytes.At (ρ₁.base 0)).union ((wInit₁.drop 2304).At (ρ₁.base 1 + 2304#64))
  let m_in₂ := (cnfBytes.At (ρ₂.base 0)).union ((wInit₂.drop 2304).At (ρ₂.base 1 + 2304#64))
  have hpre : ZSKissatPreInitRel ρ₁ ρ₂ false m_in₁ m_in₂ :=
    { dom₁ := hdom1, dom₂ := hdom2
      mappedEq := fun r hr o ho => by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by
          cases r with
          | zero => exact Or.inl rfl
          | succ r' =>
            cases r' with
            | zero => exact Or.inr (Or.inl rfl)
            | succ r'' =>
              cases r'' with
              | zero => exact Or.inr (Or.inr rfl)
              | succ _ => exact False.elim (Nat.not_lt.mpr (by omega) hr)
        rcases hr3 with rfl | rfl | rfl
        · rw [hg0_1 o ho, hg0_2 o ((hvp.sameSize 0 (by decide)) ▸ ho)]
        · rw [hsz1_eq] at ho
          by_cases hlt : o < 2304
          · rw [hg1a_1 o hlt, hg1a_2 o hlt]
          · rw [hg1b_1 o (by omega) ho, hg1b_2 o (by omega) ho,
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
            simp only [Option.isSome_some]
        · rw [hg2_1 o ho, hg2_2 o (hsz2_eq ▸ ho),
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
          simp only [Option.isSome_some]
      scalarBytes := fun r hr o ho hsc => by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by
          cases r with
          | zero => exact Or.inl rfl
          | succ r' =>
            cases r' with
            | zero => exact Or.inr (Or.inl rfl)
            | succ r'' =>
              cases r'' with
              | zero => exact Or.inr (Or.inr rfl)
              | succ _ => exact False.elim (Nat.not_lt.mpr (by omega) hr)
        rcases hr3 with rfl | rfl | rfl
        · rw [hg0_1 o ho, hg0_2 o ((hvp.sameSize 0 (by decide)) ▸ ho)]
        · rw [hsz1_eq] at ho
          by_cases hlt : o < 2304
          · rw [hg1a_1 o hlt, hg1a_2 o hlt]
          · rw [hg1b_1 o (by omega) ho, hg1b_2 o (by omega) ho]
            exact heq.2.2 o (by omega) ho hsc
        · rw [hg2_1 o ho, hg2_2 o (hsz2_eq ▸ ho)]
          exact heq.2.1 (3456 + o) (by omega) (by omega)
      curOk := fun h => by cases h }
  have hin1 : ∀ i (hi : i < cnfBytes.length),
      m_in₁.get? (ρ₁.base 0 + BitVec.ofNat 64 i) = some (cnfBytes[i]'hi) := fun i hi => by
    rw [hg0_1 i (hlen0 ▸ hi), List.getElem?_eq_getElem hi]
  have hfull1 : ∀ o, 2304 ≤ o → o < 3456 →
      (m_in₁.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true := fun o h1 h2 => by
    rw [hg1b_1 o h1 h2, List.getElem?_eq_getElem (by omega)]; rfl
  have hsep1 : (bytes (ρ₁.base 0) cnfBytes ⋆
      region (ρ₁.base 1 + 2304#64) (1152 + ρ₁.size 2)) m_in₁ :=
    sep_iff.mpr ⟨_, _, rfl, hdj0R1, rfl, ⟨wInit₁.drop 2304, hlR1, rfl⟩⟩
  have hsep2 : (bytes (ρ₂.base 0) cnfBytes ⋆
      region (ρ₂.base 1 + 2304#64) (1152 + ρ₂.size 2)) m_in₂ :=
    sep_iff.mpr ⟨_, _, rfl, hdj0R2, rfl, ⟨wInit₂.drop 2304, hlR2, rfl⟩⟩
  obtain ⟨f_is1, f_is2, r, m_in1', m_in2', his1, his2, hrt⟩ :=
    kissat_init_state_impl_zs_reloc_gen hvp hcarve₁ hcarve₂ hlen0 hpre hin1 hfull1 hsep1 hsep2
      hpost_run
  have hmax2 : ρ₁.size 2 ≤ qbe3MaxBytes := hvp.valid₁.size_le_max (by decide)
  have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
  have hav_toNat : avail.toNat = 3456 + ρ₁.size 2 := by
    dsimp only [avail]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hav_sub : avail - 2304#64 = BitVec.ofNat 64 (1152 + ρ₁.size 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hav_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1 : (2 ^ 64 - 2304 + (3456 + ρ₁.size 2)) % 2 ^ 64 = 1152 + ρ₁.size 2 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hfit1 : (ρ₁.base 1).toNat + avail.toNat < 2 ^ 64 := by
    have hf1 := hvp.valid₁.fits 1 (by decide); have hf2 := hvp.valid₁.fits 2 (by decide)
    have hb2 : (ρ₁.base 2).toNat = (ρ₁.base 1).toNat + 3456 := by
      rw [hcarve₁, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  have hfit2 : (ρ₂.base 1).toNat + avail.toNat < 2 ^ 64 := by
    have hf1 := hvp.valid₂.fits 1 (by decide); have hf2 := hvp.valid₂.fits 2 (by decide)
    have hb2 : (ρ₂.base 2).toNat = (ρ₂.base 1).toNat + 3456 := by
      rw [hcarve₂, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  have hinter_symm : ∀ {a b : Mem 64}, a.inter b = ∅ → b.inter a = ∅ := by
    intro a b h
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem] at h ⊢
    intro p hp; rw [inter_eq, mem_inter_iff] at hp
    exact h p (by rw [inter_eq, mem_inter_iff]; exact ⟨hp.2, hp.1⟩)
  have hfr1 := interpFn_frame (M := kissatModule) (F := (wInit₁.take 2304).At (ρ₁.base 1))
    (hinter_symm hdjEm1) his1
  have hfr2 := interpFn_frame (M := kissatModule) (F := (wInit₂.take 2304).At (ρ₂.base 1))
    (hinter_symm hdjEm2) his2
  have his1_f : interpFn kissatModule f_is1
      ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
        Src.Internal.kissat_init_state_impl_body⟩
      (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
        avail - 2304#64, fuel, ()) m₁ =
      .ok (r, ()) (((wInit₁.take 2304).At (ρ₁.base 1)).union m_in1') := by
    rw [hav_sub, show m₁ = ((wInit₁.take 2304).At (ρ₁.base 1)).union m_in₁ from hre1,
      union_comm_of_disjoint _ _ hdjEm1, union_comm_of_disjoint _ _ (hinter_symm hfr1.1)]
    exact hfr1.2
  have his2_f : interpFn kissatModule f_is2
      ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
        Src.Internal.kissat_init_state_impl_body⟩
      (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
        avail - 2304#64, fuel, ()) m₂ =
      .ok (r, ()) (((wInit₂.take 2304).At (ρ₂.base 1)).union m_in2') := by
    rw [hav_sub, show m₂ = ((wInit₂.take 2304).At (ρ₂.base 1)).union m_in₂ from hre2,
      union_comm_of_disjoint _ _ hdjEm2, union_comm_of_disjoint _ _ (hinter_symm hfr2.1)]
    exact hfr2.2
  have hws1 := zs_init_workspace_of_steps (by omega) hfit1 his1_f
  have hws2 := zs_init_workspace_of_steps (by omega) hfit2 his2_f
  cases r with
  | false =>
    obtain ⟨f1, hrun1⟩ := hws1.1 rfl
    obtain ⟨f2, hrun2⟩ := hws2.1 rfl
    exact ⟨f1, f2, false, _, _, hrun1, hrun2, fun h => by cases h⟩
  | true =>
    obtain ⟨hpr_in, hd₁, hhd1⟩ := hrt rfl
    let sw := (zsFullHdrWords hd₁)[70]'(by rw [zsFullHdrWords_length]; decide)
    have hsw1 : loadVal m_in1' i64 (ρ₁.base 1 + 2304#64 + 560#64) = some sw := by
      have hl := zs_fullHdr_loadVal_slot_sep hhd1 (j := 70) (by decide)
      simpa only [show BitVec.ofNat 64 (8 * 70) = 560#64 from rfl] using hl
    have hsw2 : loadVal m_in2' i64 (ρ₂.base 1 + 2304#64 + 560#64) = some sw :=
      hpost_sw hpr_in hsw1
    obtain ⟨fti1, m_fin1, hti1, hm_fin1, hdj_ext1⟩ :=
      zs_tiers_init_replaces_ext hlE1 (hinter_symm hfr1.1) hsw1
    obtain ⟨fti2, m_fin2, hti2, hm_fin2, hdj_ext2⟩ :=
      zs_tiers_init_replaces_ext hlE2 (hinter_symm hfr2.1) hsw2
    obtain ⟨f1, hrun1⟩ := hws1.2 rfl hti1
    obtain ⟨f2, hrun2⟩ := hws2.2 rfl hti2
    have hbs_len : (bytesOf (t := i64) (m6InitExt sw)).length = 2304 := by
      rw [bytesOf_length]
      have hm6 : (m6InitExt sw).length = 288 := by
        simp only [m6InitExt, List.length_set, List.length_replicate, m6ExtWords]
      rw [hm6]; decide
    refine ⟨f1, f2, true, m_fin1, m_fin2, hrun1, hrun2, fun _ => ?_⟩
    rw [hm_fin1, hm_fin2]
    exact hpost_addExt hbs_len hpr_in hdj_ext1 hdj_ext2

/-- Cross-placement zero-slack relocation of `kissat_init_workspace` from any `hgap2` anchor
(`ρ₁ = zsKissatCanonPlacement`) to any valid zero-slack 8B-aligned placement `ρ₂`, from ANY two
`zsKissatWorkScalEq` workspaces! -/
theorem kissat_init_workspace_zs_reloc_canon
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hsz1_eq : ρ₁.size 1 = 3456)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hlen0 : cnfBytes.length = ρ₁.size 0)
    (hw1 : wInit₁.length = 3456 + ρ₁.size 2) (hw2 : wInit₂.length = 3456 + ρ₂.size 2)
    (heq : zsKissatWorkScalEq wInit₁ wInit₂)
    (fuel : BitVec 64) :
    let fnIw : Fn := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩
    let avail : BitVec 64 := BitVec.ofNat 64 (3456 + ρ₁.size 2)
    let m₁ := (cnfBytes.At (ρ₁.base 0)).union (wInit₁.At (ρ₁.base 1))
    let m₂ := (cnfBytes.At (ρ₂.base 0)).union (wInit₂.At (ρ₂.base 1))
    ∃ f₁ f₂, ∃ ok : Bool, ∃ m₁' m₂',
      interpFn kissatModule f₁ fnIw
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1, avail, fuel, ()) m₁ =
          .ok (if ok then ρ₁.base 1 + 2304#64 else 0#64, ()) m₁' ∧
      interpFn kissatModule f₂ fnIw
        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1, avail, fuel, ()) m₂ =
          .ok (if ok then ρ₂.base 1 + 2304#64 else 0#64, ()) m₂' ∧
      (ok = true → ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂') := by
  refine kissat_init_workspace_zs_reloc_gen hvp hsz1_eq hcarve₁ hcarve₂ hlen0 hw1 hw2 heq fuel
    (PostRel := ZSMemRel kissatZSCfg ρ₁ ρ₂)
    (fun henv hm _ hchk hwp =>
      zs_postArenas_lockstep hvp (envTerminates_of_moduleOk full_moduleOk rfl)
        (zs_cal_postInit_canon hvp hgap2) henv hm hchk hwp)
    (fun hlen hm hdj1 hdj2 => zs_add_ext_memRel hvp hlen hm hdj1 hdj2)
    (fun {m₁a m₂a _} hm hl1 => ?_)
  have hcongr : loadVal m₁a i64 (ρ₁.base 1 + 2304#64 + 560#64) =
      loadVal m₂a i64 (ρ₂.base 1 + 2304#64 + 560#64) := by
    apply zs_loadVal_congr; intro i hi
    rw [show i64.bytes = 8 from rfl] at hi
    have ha1 : ρ₁.base 1 + 2304#64 + 560#64 + BitVec.ofNat 64 i =
        ρ₁.base 1 + BitVec.ofNat 64 (2864 + i) := by
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
        show (560#64 : BitVec 64) = BitVec.ofNat 64 560 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    have ha2 : ρ₂.base 1 + 2304#64 + 560#64 + BitVec.ofNat 64 i =
        ρ₂.base 1 + BitVec.ofNat 64 (2864 + i) := by
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
        show (560#64 : BitVec 64) = BitVec.ofNat 64 560 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    have hsc : kissatZSCfg.isScalarByte 1 (2864 + i) = true := by
      change fullM6HdrDesc.isScalarByte (2864 + i) = true
      unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot
      have hlt : 2864 + i < fullM6HdrDesc.size := by change 2864 + i < 3456; omega
      have hdiv : (2864 + i) / 8 = 358 := by omega
      simp only [hlt, ↓reduceIte, hdiv]
      decide
    rw [ha1, ha2]
    exact hm.scalarBytes 1 (by decide) (2864 + i) (by omega) hsc
  rw [← hcongr]; exact hl1

/-- Same-placement (`ρ → ρ`) equivalence of `kissat_init_workspace` from ANY two
`zsKissatWorkScalEq` workspaces, yielding literal equality `m₁' = m₂'` on success! -/
theorem kissat_init_workspace_zs_reloc_self
    {ρ : Placement} (hV : ZSValidPlacement kissatZSCfg ρ)
    (hsz1_eq : ρ.size 1 = 3456)
    (hcarve : ρ.base 2 = ρ.base 1 + 3456#64)
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hlen0 : cnfBytes.length = ρ.size 0)
    (hw1 : wInit₁.length = 3456 + ρ.size 2) (hw2 : wInit₂.length = 3456 + ρ.size 2)
    (heq : zsKissatWorkScalEq wInit₁ wInit₂)
    (fuel : BitVec 64) :
    let fnIw : Fn := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩
    let avail : BitVec 64 := BitVec.ofNat 64 (3456 + ρ.size 2)
    let m₁ := (cnfBytes.At (ρ.base 0)).union (wInit₁.At (ρ.base 1))
    let m₂ := (cnfBytes.At (ρ.base 0)).union (wInit₂.At (ρ.base 1))
    ∃ f₁ f₂, ∃ ok : Bool, ∃ m₁' m₂',
      interpFn kissatModule f₁ fnIw
        (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1, avail, fuel, ()) m₁ =
          .ok (if ok then ρ.base 1 + 2304#64 else 0#64, ()) m₁' ∧
      interpFn kissatModule f₂ fnIw
        (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1, avail, fuel, ()) m₂ =
          .ok (if ok then ρ.base 1 + 2304#64 else 0#64, ()) m₂' ∧
      (ok = true → m₁' = m₂') := by
  have hvp : ZSValidPair kissatZSCfg ρ ρ := ⟨hV, hV, fun _ _ => rfl⟩
  refine kissat_init_workspace_zs_reloc_gen hvp hsz1_eq hcarve hcarve hlen0 hw1 hw2 heq fuel
    (PostRel := Eq)
    (fun henv hm hfull hchk hwp => by
      have hm_eq := zs_memRel_kissat_self_eq hV hm hfull
      subst hm_eq
      obtain ⟨f, m', hrun1, hrun2, hq⟩ :=
        zs_postArenas_self_eq hV (envTerminates_of_moduleOk full_moduleOk rfl) henv hchk hwp
      exact ⟨f, f, m', m', hrun1, hrun2, hq, rfl⟩)
    (fun _ hmeq _ _ => by rw [hmeq])
    (fun hmeq hl1 => by rw [← hmeq]; exact hl1)

end

private theorem univNativeBinSlabIndepKissatInitWs_std3_bundle : True := by
  let _ := @kissat_init_workspace_zs_reloc_canon
  let _ := @kissat_init_workspace_zs_reloc_self
  trivial

#assert_std3 univNativeBinSlabIndepKissatInitWs_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitWs
