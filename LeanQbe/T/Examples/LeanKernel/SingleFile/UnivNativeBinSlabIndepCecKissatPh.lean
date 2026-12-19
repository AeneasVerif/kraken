/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg
public import LeanQbe.T.Examples.Cec.KissatLink
import LeanQbe.T.Det.Frame
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack `kissat_parse_header` Arbitrary-Input & `512 KiB` Init Preservation
(`SingleFile/UnivNativeBinSlabIndepCecKissatPh`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
- `zs_kissat_to_cecLinkedMod`: module lift from `kissatModule` to un-inlined `cecLinkedMod`.
- `zsCecKittenDimacs` & `zs_cec_init_ws_512k_ne_zero`: proves `"p cnf 1 0\n"` with `524288 ≤ wlen`
  ALWAYS returns `workPtr + 2304#64` (never `0#64`) from `kissat_init_workspace`.
- `ZSKissatOptRel`: `ZSKissatPreInitRel false` plus `.optPtrOff` on all `42` pointer slots of
  `FullHdr`.
- `zs_kissat_parse_header_step_opt`: proves `kissat_parse_header` preserves `ZSKissatOptRel` for
  **ANY** `cnfBytes` (valid OR invalid `parseHeader cnfBytes = none`)!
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
    throwError "UnivNativeBinSlabIndepCecKissatPh leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatPh

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissat

/-! ## 1. Module Lift, `512 KiB` Dummy-DIMACS Success & `ZSKissatOptRel` -/

public theorem zs_kissat_to_cecLinkedMod {fuel : Nat} {fn : Fn} {args : Tup Val fn.as}
    {m m' : Mem 64} {r : Tup Val fn.rs}
    (h : interpFn kissatModule fuel fn args m = .ok r m') :
    interpFn cecLinkedMod fuel fn args m = .ok r m' :=
  interpFn_mono_mod cecLinked_uninl_moduleOk.nodup
    (fun _ hg => List.mem_append_left _ (List.mem_append_left _ hg)) h

public theorem zs_runEnv_of_interpFn {fn : Fn} (hfn : fn ∈ kissatModule.fns)
    {f : Nat} {xs : Tup Val fn.as} {m m' : Mem 64} {r : Tup Val fn.rs}
    (hrun : interpFn kissatModule f fn xs m = .ok r m') :
    runEnv kissatModule fn.name fn.as fn.rs xs m
      (fun rv mv => rv = r ∧ mv = m') (fun _ _ _ _ => False) :=
  ⟨fn.body, f, .ok r m', lookupFn_of_mem full_moduleOk.nodup hfn, hrun,
    (fun h => by cases h), ⟨rfl, rfl⟩⟩

/-- Fixed 10-byte dummy DIMACS string `"p cnf 1 0\n"` written by `cec_init_kitten`. -/
@[expose] public def zsCecKittenDimacs : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 49, 32, 48, 10]

private theorem zs_parseHeader_kittenDimacs :
    parseHeader zsCecKittenDimacs = some (1, 0, [10]) := by
  decide

private theorem zs_not_initAvailInsufficient_512k {avail : Nat} (h512 : 524288 ≤ avail) :
    ¬ initAvailInsufficient (avail - 2304) 1 0 := by
  intro h
  rcases h with hlt | ⟨max_v, _, _, hge, hlt⟩
  · have hf1 : Spec.Internal.fullFixedBytes 1 = 1760 := by decide
    omega
  · unfold initMaxDynBytes at hlt
    split at hlt <;> omega

public theorem zs_fnInitWsLit_mem :
    (⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩ : Fn) ∈ Internal.fns :=
    List.mem_of_getElem? (i := 11) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

public theorem zs_fnInitStateLit_mem :
    (⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool],
      Src.Internal.kissat_init_state_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool],
      Src.Internal.kissat_init_state_body⟩ : Fn) ∈ Internal.fns :=
    List.mem_of_getElem? (i := 10) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

public theorem zs_fnInitStateImplLit_mem :
    (⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
      Src.Internal.kissat_init_state_impl_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
      Src.Internal.kissat_init_state_impl_body⟩ : Fn) ∈ Internal.fns :=
    List.mem_of_getElem? (i := 9) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

public theorem zs_fnParseHeaderLit_mem :
    (⟨"kissat_parse_header", [i64, i64, i64], [.bool],
      Src.Dimacs.kissat_parse_header_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_parse_header", [i64, i64, i64], [.bool],
      Src.Dimacs.kissat_parse_header_body⟩ : Fn) ∈ Dimacs.fns :=
    List.mem_of_getElem? (i := 5) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_fnSkipWsCommentsLit_mem :
    (⟨"kissat_skip_ws_comments", [i64, i64], [i64],
      Src.Dimacs.kissat_skip_ws_comments_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_skip_ws_comments", [i64, i64], [i64],
      Src.Dimacs.kissat_skip_ws_comments_body⟩ : Fn) ∈ Dimacs.fns :=
    List.mem_of_getElem? (i := 2) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

/-- For `"p cnf 1 0\n"` (`10` bytes) and `524288 ≤ wlen`, `kissat_init_workspace` ALWAYS returns
`workPtr + 2304#64` (never `0#64`)! -/
public theorem zs_cec_init_ws_512k_ne_zero {inPtr workPtr fuel : BitVec 64} {wInit : List UInt8}
    (h512 : 524288 ≤ wInit.length) (hfit : inPtr.toNat + 10 < 2 ^ 64)
    (hwfit : workPtr.toNat + wInit.length < 2 ^ 64)
    (hdj : (zsCecKittenDimacs.At inPtr).inter (wInit.At workPtr) = ∅)
    {f : Nat} {r : BitVec 64} {m' : Mem 64}
    (hrun : interpFn kissatModule f
      ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        Src.Internal.kissat_init_workspace_body⟩
      (inPtr, inPtr + 10#64, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((zsCecKittenDimacs.At inPtr).union (wInit.At workPtr)) = .ok (r, ()) m') :
    r = workPtr + 2304#64 := by
  have hwl : (BitVec.ofNat 64 wInit.length).toNat = wInit.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hwp : fullEnv "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
      (inPtr, inPtr + 10#64, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((zsCecKittenDimacs.At inPtr).union (wInit.At workPtr))
      (fun rv _ => rv = (workPtr + 2304#64, ())) (fun _ _ _ _ => False) := by
    refine zs_fullEnv_has_init_workspace _ _ _ _ ⟨zsCecKittenDimacs, emp, rfl, hfit, by omega,
      by rw [sep_emp, hwl]; exact sep_iff.mpr ⟨_, _, rfl, hdj, rfl, ⟨wInit, rfl, rfl⟩⟩,
      fun _ _ hbad => by
        rw [hwl] at hbad
        rcases hbad with hlt | hne
        · omega
        · exact False.elim (zs_not_initAvailInsufficient_512k h512
            (hne 1 0 [10] zs_parseHeader_kittenDimacs)),
      fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  have hwp_m := full_moduleOk.ofModule.wp_mem zs_fnInitWsLit_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem zs_fnInitWsLit_mem), hwp⟩
  obtain ⟨f', r', m'', hrun', hreq⟩ :=
    interpFn_terminates_of_wp full_moduleOk rfl zs_fnInitWsLit_mem hwp_m
  have heq := interpFn_ok_eq hrun hrun'
  rw [hreq] at heq; exact congrArg Prod.fst heq.1

/-- Strengthened pre-init relation tracking BOTH `ZSKissatPreInitRel` AND `.optPtrOff` on all `42`
pointer slots of `FullHdr` (`[2304..3456)`). -/
@[expose] public def ZSKissatOptRel (ρ₁ ρ₂ : Placement) (m₁ m₂ : Mem 64) : Prop :=
  ZSKissatPreInitRel ρ₁ ρ₂ false m₁ m₂ ∧
  ∀ q < 432, fullM6HdrDesc.slotKind q ≠ .scal →
    ∀ v₁ v₂,
      loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) = some v₁ →
      loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) = some v₂ →
      match fullM6HdrDesc.slotKind q with
      | .ptr r _ | .optPtr r | .optPtrOff r =>
          v₁ = v₂ ∨ v₂ = v₁ + ρ₁.delta ρ₂ r
      | _ => True

/-! ## 2. Factored `kissat_parse_header` Helpers -/

private theorem zs_fullEnv_has_skip_ws_comments :
    fullEnv.Has "kissat_skip_ws_comments" kissatSkipWsCommentsSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_skip_ws_comments", [i64, i64], [i64], kissatSkipWsCommentsSpec, true⟩)
    (zs_fullSpecs_mem_dimacs (by simp [Spec.Dimacs.specs])) (fun _ _ _ _ _ h => h)

private theorem zs_dimacs_toBytes_len (d : KissatDimacs) : d.toBytes.length = 32 := by
  simp [KissatDimacs.toBytes, Int.toBytes_length]

private theorem zs_list_append4_2 {a b c d : List UInt8}
    (ha : a.length = 8) (hb : b.length = 8) (hc : c.length = 8) (hd : d.length = 8)
    {j : Nat} (hj : j < 8) :
    ((a ++ b ++ c ++ d)[16 + j]'(by simp only [List.length_append, ha, hb, hc, hd]; omega)) =
    c[j]'(by omega) := by
  have h1 : 16 + j < (a ++ b ++ c).length := by simp only [List.length_append, ha, hb, hc]; omega
  rw [List.getElem_append_left h1]
  have h2 : (a ++ b).length ≤ 16 + j := by simp only [List.length_append, ha, hb]; omega
  rw [List.getElem_append_right h2]
  have hge : ∀ {x y : Nat} {hx : x < c.length} {hy : y < c.length}, x = y → c[x] = c[y] :=
    fun h => by subst h; rfl
  exact hge (by simp only [List.length_append, ha, hb]; omega)

private theorem zs_dimacs_toBytes_cur_indep (d : KissatDimacs) (p0 : BitVec 64)
    {i : Nat} (hi : i < 32) (hne : ¬ (16 ≤ i ∧ i < 24)) :
    ({ d with cur := p0 } : KissatDimacs).toBytes[i]'(by rw [zs_dimacs_toBytes_len]; exact hi) =
    d.toBytes[i]'(by rw [zs_dimacs_toBytes_len]; exact hi) := by
  have hlen8 : ∀ x : Int, (Int.toBytes 8 x).length = 8 := Int.toBytes_length 8
  unfold KissatDimacs.toBytes
  simp only [List.append_assoc, List.getElem_append, hlen8]
  split <;> try rfl
  split <;> try rfl
  split
  · omega
  · rfl

private theorem zs_split_dimacs_sub {ρ : Placement} (hV : ZSValidPlacement kissatZSCfg ρ)
    {cnfBytes : List UInt8} (hsz0 : cnfBytes.length = ρ.size 0) (hsz1 : ρ.size 1 = 3456)
    {m : Mem 64}
    (hin : ∀ i (hi : i < cnfBytes.length),
      m.get? (ρ.base 0 + BitVec.ofNat 64 i) = some (cnfBytes[i]'hi))
    (hd_map : ∀ o < 32, (m.get? (ρ.base 1 + 2304#64 + BitVec.ofNat 64 o)).isSome = true) :
    ∃ (d : KissatDimacs) (r_rest : Mem 64),
      let m_sm := (cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))
      (cnfBytes.At (ρ.base 0)).inter (d.At (ρ.base 1 + 2304#64)) = ∅ ∧
      m_sm.inter r_rest = ∅ ∧
      m = m_sm.union r_rest ∧
      (∀ o < 32, m.get? (ρ.base 1 + 2304#64 + BitVec.ofNat 64 o) =
        (d.At (ρ.base 1 + 2304#64)).get? (ρ.base 1 + 2304#64 + BitVec.ofNat 64 o)) := by
  have hlb : (m.loadBytes (ρ.base 1 + 2304#64) 32).isSome := zs_loadBytes_isSome_iff.mpr hd_map
  obtain ⟨dbs, hdbs⟩ := Option.isSome_iff_exists.mp hlb
  obtain ⟨hdbs_len, hdbs_get⟩ := zs_loadBytes_eq_some_iff.mp hdbs
  let ld64 := fun k => BitVec.ofInt 64 (Int.ofBytes ((dbs.drop (8 * k)).take 8))
  let d : KissatDimacs := ⟨ld64 0, ld64 1, ld64 2, ld64 3⟩
  have hd_bytes : d.toBytes = dbs := by
    have hchunk : ∀ k < 4, Int.toBytes 8 (ld64 k).toInt = (dbs.drop (8 * k)).take 8 := by
      intro k hk
      let ch := (dbs.drop (8 * k)).take 8
      have hcl : ch.length = 8 := by
        simp only [ch, List.length_take, List.length_drop, hdbs_len]; omega
      dsimp only [ld64]; rw [← Int.toBytes_emod]
      have htake : (BitVec.ofInt 64 (Int.ofBytes ch)).toInt.take (8 * 8) =
          (Int.ofBytes ch).take (8 * 8) := by
        simp only [Int.take, BitVec.toInt_eq_msb_cond]
        have hpos : (0 : Int) < 2 ^ (8 * 8) := by decide
        have hx : ((BitVec.ofInt 64 (Int.ofBytes ch)).toNat : Int) =
            (Int.ofBytes ch) % (2 ^ (8 * 8) : Int) := by
          rw [BitVec.toNat_ofInt]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
        rw [hx]; cases (BitVec.ofInt 64 (Int.ofBytes ch)).msb
        · simp
        · simp only [↓reduceIte]
          rw [show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ (8 * 8) by decide,
            Int.sub_emod_right, Int.emod_emod]
      rw [htake, Int.toBytes_emod]
      simpa only [hcl] using Int.toBytes_ofBytes_all ch
    unfold KissatDimacs.toBytes
    rw [hchunk 0 (by decide), hchunk 1 (by decide), hchunk 2 (by decide), hchunk 3 (by decide)]
    apply List.ext_getElem (by
      simp only [List.length_append, List.length_take, List.length_drop, hdbs_len]; omega)
    intro i hi _
    have hi32 : i < 32 := by omega
    simp only [List.append_assoc]
    have hge_idx : ∀ {a b : Nat} {ha : a < dbs.length} {hb : b < dbs.length}, a = b →
        dbs[a] = dbs[b] := fun h => by subst h; rfl
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by
          simp only [List.length_take, List.length_drop, hdbs_len]; omega),
        List.getElem_take, List.getElem_drop]; exact hge_idx (by omega)
    · by_cases h16 : i < 16
      · rw [List.getElem_append_right (by
            simp only [List.length_take, List.length_drop, hdbs_len]; omega),
          List.getElem_append_left (by
            simp only [List.length_take, List.length_drop, hdbs_len]; omega),
          List.getElem_take, List.getElem_drop]
        exact hge_idx (by simp only [List.length_take, List.length_drop, hdbs_len]; omega)
      · by_cases h24 : i < 24
        · rw [List.getElem_append_right (by
              simp only [List.length_take, List.length_drop, hdbs_len]; omega),
            List.getElem_append_right (by
              simp only [List.length_take, List.length_drop, hdbs_len]; omega),
            List.getElem_append_left (by
              simp only [List.length_take, List.length_drop, hdbs_len]; omega),
            List.getElem_take, List.getElem_drop]
          exact hge_idx (by simp only [List.length_take, List.length_drop, hdbs_len]; omega)
        · rw [List.getElem_append_right (by
              simp only [List.length_take, List.length_drop, hdbs_len]; omega),
            List.getElem_append_right (by
              simp only [List.length_take, List.length_drop, hdbs_len]; omega),
            List.getElem_append_right (by
              simp only [List.length_take, List.length_drop, hdbs_len]; omega),
            List.getElem_take, List.getElem_drop]
          exact hge_idx (by simp only [List.length_take, List.length_drop, hdbs_len]; omega)
  have hdj_0d : (cnfBytes.At (ρ.base 0)).inter (d.At (ρ.base 1 + 2304#64)) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hp
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp.1
    obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp hp.2
    rw [hd_bytes, hdbs_len] at hj
    exact hV.disjoint 0 (by decide) 1 (by decide) (by decide) _ ⟨i, hsz0 ▸ hi, rfl⟩
      ⟨2304 + j, by omega, by
        rw [hj_eq, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add]⟩
  have hsub_sm : ZSSubMem ((cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))) m := by
    intro p b hpb
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hpb
    cases hd_p : (d.At (ρ.base 1 + 2304#64))[p]? with
    | some bd =>
      rw [hd_p, Option.some_or, Option.some.injEq] at hpb; subst hpb
      have hpm : p ∈ d.At (ρ.base 1 + 2304#64) :=
        ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hd_p]; rfl)
      obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hpm
      rw [hd_bytes, hdbs_len] at hj
      change (d.toBytes.At (ρ.base 1 + 2304#64))[ρ.base 1 + 2304#64 + BitVec.ofNat 64 j]? =
        some bd at hd_p
      rw [hd_bytes, ← ExtHashMap.get?_eq_getElem?,
        get?_At_idx dbs _ j (by omega) (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at hd_p
      subst hd_p
      rw [← ExtHashMap.get?_eq_getElem?, hdbs_get j hj, List.getElem?_eq_getElem (by omega)]
    | none =>
      rw [hd_p, Option.none_or] at hpb
      have hpm : p ∈ cnfBytes.At (ρ.base 0) :=
        ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hpm
      have hfit0 := hV.fits 0 (by decide)
      rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx cnfBytes _ i (by omega) (by omega),
        List.getElem?_eq_getElem hi, Option.some.injEq] at hpb
      subst hpb; rw [← ExtHashMap.get?_eq_getElem?, hin i hi]
  obtain ⟨r_rest, hr_sep⟩ := zs_subMem_exists_frame hsub_sm
  rcases sep_iff.mp hr_sep with ⟨a, b, hu, hdj_ab, rfl, rfl⟩
  refine ⟨d, r_rest, hdj_0d, hdj_ab, hu.symm, fun o ho => ?_⟩
  change _ = (d.toBytes.At (ρ.base 1 + 2304#64)).get? _
  rw [hd_bytes, get?_At_idx dbs _ o (by omega) (by omega), hdbs_get o ho]

private theorem zs_ph_fake_memRel {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 3456)
    {cnfBytes : List UInt8} (hlen0 : cnfBytes.length = ρ₁.size 0)
    {d₁ d₂ : KissatDimacs}
    (hscal_d : ∀ o (ho : o < 32), fullM6HdrDesc.isScalarByte (2304 + o) = true →
      d₁.toBytes[o]'(by rw [zs_dimacs_toBytes_len]; exact ho) =
      d₂.toBytes[o]'(by rw [zs_dimacs_toBytes_len]; exact ho)) :
    ZSMemRel kissatZSCfg ρ₁ ρ₂
      ((cnfBytes.At (ρ₁.base 0)).union
        (({ d₁ with cur := ρ₁.base 0 } : KissatDimacs).At (ρ₁.base 1 + 2304#64)))
      ((cnfBytes.At (ρ₂.base 0)).union
        (({ d₂ with cur := ρ₂.base 0 } : KissatDimacs).At (ρ₂.base 1 + 2304#64))) := by
  have hsz0_2 : cnfBytes.length = ρ₂.size 0 := hlen0.trans (hvp.sameSize 0 (by decide))
  have hsz1_2 : ρ₂.size 1 = 3456 := (hvp.sameSize 1 (by decide)).symm.trans hsz1
  have hd_len := zs_dimacs_toBytes_len
  have hget_f : ∀ (ρ : Placement) (hV : ZSValidPlacement kissatZSCfg ρ)
      (hsz0 : cnfBytes.length = ρ.size 0) (hsz1' : ρ.size 1 = 3456)
      (d : KissatDimacs) (r : Nat) (hr : r < 3) (o : Nat) (ho : o < ρ.size r),
      ((cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))).get?
        (ρ.base r + BitVec.ofNat 64 o) =
      if hr0 : r = 0 then some (cnfBytes[o]'(by subst hr0; omega))
      else if hr1 : r = 1 ∧ 2304 ≤ o ∧ o < 2336 then
        some (d.toBytes[o - 2304]'(by rw [hd_len]; omega))
      else none := by
    intro ρ hV hsz0 hsz1' d r hr o ho
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr3 with rfl | rfl | rfl
    · have hnd : (d.At (ρ.base 1 + 2304#64))[ρ.base 0 + BitVec.ofNat 64 o]? = none := by
        apply ExtHashMap.getElem?_eq_none; intro hmem
        obtain ⟨j, hj, hje⟩ := (mem_At_iff _ _ _).mp hmem
        rw [hd_len] at hj
        exact hV.disjoint 0 (by decide) 1 (by decide) (by decide) _ ⟨o, ho, rfl⟩
          ⟨2304 + j, by omega, by
            rw [hje, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
              BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      have hf0 := hV.fits 0 (by decide)
      rw [hnd, Option.none_or, ← ExtHashMap.get?_eq_getElem?,
        get?_At_idx cnfBytes _ o (by omega) (by omega), List.getElem?_eq_getElem (by omega)]
      simp
    · have hn0 : (cnfBytes.At (ρ.base 0))[ρ.base 1 + BitVec.ofNat 64 o]? = none := by
        apply ExtHashMap.getElem?_eq_none; intro hmem
        obtain ⟨i, hi, hie⟩ := (mem_At_iff _ _ _).mp hmem
        exact hV.disjoint 1 (by decide) 0 (by decide) (by decide) _ ⟨o, ho, rfl⟩ ⟨i, hsz0 ▸ hi, hie⟩
      rw [hn0]
      by_cases hin_d : 2304 ≤ o ∧ o < 2336
      · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, true_and, hin_d]
        have ha : ρ.base 1 + BitVec.ofNat 64 o =
            ρ.base 1 + 2304#64 + BitVec.ofNat 64 (o - 2304) := by
          rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add, show 2304 + (o - 2304) = o by omega]
        rw [ha, ← ExtHashMap.get?_eq_getElem?,
          get?_At_idx d.toBytes _ (o - 2304) (by omega) (by rw [hd_len]; decide),
          List.getElem?_eq_getElem (by rw [hd_len]; omega), Option.some_or]
      · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, true_and, hin_d]
        have hnd : (d.At (ρ.base 1 + 2304#64))[ρ.base 1 + BitVec.ofNat 64 o]? = none := by
          apply ExtHashMap.getElem?_eq_none; intro hmem
          obtain ⟨j, hj, hje⟩ := (mem_At_iff _ _ _).mp hmem
          rw [hd_len] at hj
          have hje' : ρ.base 1 + BitVec.ofNat 64 o = ρ.base 1 + BitVec.ofNat 64 (2304 + j) := by
            rw [hje, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
              BitVec.add_assoc, ← BitVec.ofNat_add]
          have heq_o := hV.add_ofNat_inj (by decide) (by omega) (by omega) hje'
          omega
        rw [hnd]; rfl
    · have hn0 : (cnfBytes.At (ρ.base 0))[ρ.base 2 + BitVec.ofNat 64 o]? = none := by
        apply ExtHashMap.getElem?_eq_none; intro hmem
        obtain ⟨i, hi, hie⟩ := (mem_At_iff _ _ _).mp hmem
        exact hV.disjoint 2 (by decide) 0 (by decide) (by decide) _ ⟨o, ho, rfl⟩ ⟨i, hsz0 ▸ hi, hie⟩
      have hnd : (d.At (ρ.base 1 + 2304#64))[ρ.base 2 + BitVec.ofNat 64 o]? = none := by
        apply ExtHashMap.getElem?_eq_none; intro hmem
        obtain ⟨j, hj, hje⟩ := (mem_At_iff _ _ _).mp hmem
        rw [hd_len] at hj
        exact hV.disjoint 2 (by decide) 1 (by decide) (by decide) _ ⟨o, ho, rfl⟩
          ⟨2304 + j, by omega, by
            rw [hje, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
              BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      rw [hnd, hn0]; rfl
  have hdom_f : ∀ (ρ : Placement) (hsz0 : cnfBytes.length = ρ.size 0) (hsz1' : ρ.size 1 = 3456)
      (d : KissatDimacs) (p : BitVec 64),
      (((cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))).get? p).isSome = true →
      zsInDom kissatZSCfg ρ p := by
    intro ρ hsz0 hsz1' d p hp
    have hmem : p ∈ (cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64)) :=
      ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [← ExtHashMap.get?_eq_getElem?])
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hmem
    rcases hmem with h0 | hd
    · obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp h0; exact ⟨0, by decide, i, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hd; rw [hd_len] at hj
      exact ⟨1, by decide, 2304 + j, by omega, by
        rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add]⟩
  refine ⟨hdom_f ρ₁ hlen0 hsz1 _ , hdom_f ρ₂ hsz0_2 hsz1_2 _, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr o ho
    rw [hget_f ρ₁ hvp.valid₁ hlen0 hsz1 _ r hr o ho,
      hget_f ρ₂ hvp.valid₂ hsz0_2 hsz1_2 _ r hr o ((hvp.sameSize r hr) ▸ ho)]
    split
    · simp only [Option.isSome_some]
    · split <;> simp only [Option.isSome_some, Option.isSome_none]
  · intro r hr o ho hsc
    rw [hget_f ρ₁ hvp.valid₁ hlen0 hsz1 _ r hr o ho,
      hget_f ρ₂ hvp.valid₂ hsz0_2 hsz1_2 _ r hr o ((hvp.sameSize r hr) ▸ ho)]
    split
    · rfl
    · split
      · next h1d =>
        rcases h1d with ⟨rfl, hlo, hhi⟩
        change fullM6HdrDesc.isScalarByte o = true at hsc
        have hne_cur : ¬ (16 ≤ o - 2304 ∧ o - 2304 < 24) := by
          intro hcur
          unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot at hsc
          simp only [show o < fullM6HdrDesc.size by change o < 3456; omega, ↓reduceIte,
            show o / 8 = 290 by omega] at hsc
          have h290 : fullM6HdrDesc.slotKind 290 = .ptr 0 true := by t_kernel_rfl
          rw [h290] at hsc; cases hsc
        rw [zs_dimacs_toBytes_cur_indep d₁ (ρ₁.base 0) (by omega) hne_cur,
          zs_dimacs_toBytes_cur_indep d₂ (ρ₂.base 0) (by omega) hne_cur]
        exact congrArg some (hscal_d (o - 2304) (by omega)
          (by simpa only [show 2304 + (o - 2304) = o by omega] using hsc))
      · rfl
  · intro r hr sd hsd q hqne v₁ v₂ hl1 hl2
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    unfold ZSCfg.struct? kissatZSCfg at hsd
    rcases hr3 with rfl | rfl | rfl
    · cases hsd
    · cases hsd
      have hq_290 : q = 290 := by
        by_cases h290 : q = 290
        · exact h290
        · exfalso
          have hlt32 : 2304 ≤ 8 * q ∧ 8 * q < 2336 := by
            unfold loadVal at hl1
            dsimp only [Ty.bytes, Ty.size] at hl1; rw [mem_loadInt_def] at hl1
            cases hbs : Mem.loadBytes ((cnfBytes.At (ρ₁.base 0)).union
                (({ d₁ with cur := ρ₁.base 0 } : KissatDimacs).At (ρ₁.base 1 + 2304#64)))
                (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) 8 with
            | none => rw [hbs] at hl1; cases hl1
            | some bs =>
              have his := zs_loadBytes_isSome_iff.mp (by rw [hbs]; rfl) 0 (by decide)
              rw [BitVec.add_zero] at his
              have hq_lt : 8 * q < ρ₁.size 1 := by
                by_cases h : 8 * q < 3456; · omega
                · exfalso; apply hqne; unfold ZSStructDesc.slotKind
                  simp [show ¬ 8 * q + 8 ≤ fullM6HdrDesc.size by change ¬ 8 * q + 8 ≤ 3456; omega]
              rw [hget_f ρ₁ hvp.valid₁ hlen0 hsz1 _ 1 (by decide) (8 * q) hq_lt] at his
              simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, true_and] at his
              split at his
              · next h1 => exact h1
              · cases his
          have hq_or : q = 288 ∨ q = 289 ∨ q = 291 := by omega
          rcases hq_or with rfl | rfl | rfl <;> exact hqne (by t_kernel_rfl)
      subst hq_290
      have hk290 : fullM6HdrDesc.slotKind 290 = .ptr 0 true := by t_kernel_rfl
      rw [hk290]
      have hl_cur : ∀ (ρ : Placement) (hV : ZSValidPlacement kissatZSCfg ρ)
          (hsz0 : cnfBytes.length = ρ.size 0) (hsz1' : ρ.size 1 = 3456) (d : KissatDimacs),
          loadVal ((cnfBytes.At (ρ.base 0)).union (({ d with cur := ρ.base 0 } : KissatDimacs).At
            (ρ.base 1 + 2304#64))) i64 (ρ.base 1 + BitVec.ofNat 64 (8 * 290)) = some (ρ.base 0) :=
              by
        intro ρ hV hsz0 hsz1' d
        have hlb : Mem.loadBytes
            ((cnfBytes.At (ρ.base 0)).union
              (({ d with cur := ρ.base 0 } : KissatDimacs).At (ρ.base 1 + 2304#64)))
            (ρ.base 1 + BitVec.ofNat 64 (8 * 290)) 8 =
            some (Int.toBytes 8 (ρ.base 0).toInt) := by
          rw [zs_loadBytes_eq_some_iff]; refine ⟨Int.toBytes_length _ _, fun j hj => ?_⟩
          rw [BitVec.add_assoc, ← BitVec.ofNat_add,
            hget_f ρ hV hsz0 hsz1' { d with cur := ρ.base 0 } 1 (by decide)
              (8 * 290 + j) (by omega)]
          simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, true_and,
            show 2304 ≤ 8 * 290 + j ∧ 8 * 290 + j < 2336 by omega]
          rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hj)]
          apply congrArg some; unfold KissatDimacs.toBytes
          have hge : ∀ {l : List UInt8} {x y : Nat} {hx : x < l.length} {hy : y < l.length},
              x = y → l[x] = l[y] := fun h => by subst h; rfl
          refine (hge (y := 16 + j)
            (hy := by
              simp only [List.length_append, Int.toBytes_length]; omega) (by omega)).trans ?_
          have hassoc : ∀ (a b c e : List UInt8), (a ++ b) ++ (c ++ e) = a ++ b ++ c ++ e :=
            fun a b c e => by simp [List.append_assoc]
          have hge2 : ∀ {l₁ l₂ : List UInt8} (hl : l₁ = l₂) {x : Nat}
              {hx₁ : x < l₁.length} {hx₂ : x < l₂.length}, l₁[x] = l₂[x] := fun hl => by
            subst hl; intros; rfl
          refine (hge2 (hassoc _ _ _ _)
            (hx₂ := by simp only [List.length_append, Int.toBytes_length]; omega)).trans ?_
          exact zs_list_append4_2 (Int.toBytes_length 8 _) (Int.toBytes_length 8 _)
            (Int.toBytes_length 8 _) (Int.toBytes_length 8 _) hj
        unfold loadVal; dsimp only [Ty.bytes, Ty.size]
        rw [mem_loadInt_def, hlb]; simp only [Option.map_some, ofBits]
        exact congrArg some (BitVec.ofInt_ofBytes_toBytes 64 8 rfl (ρ.base 0))
      have hv1 := Option.some.inj (hl1.symm.trans (hl_cur ρ₁ hvp.valid₁ hlen0 hsz1 d₁))
      have hv2 := Option.some.inj (hl2.symm.trans (hl_cur ρ₂ hvp.valid₂ hsz0_2 hsz1_2 d₂))
      subst hv1; subst hv2
      exact ⟨by decide, 0, Nat.zero_le _, Nat.zero_le _, by simp, by simp⟩
    · cases hsd
  · intro r hr sd hsd fr hfr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    unfold ZSCfg.struct? kissatZSCfg at hsd
    rcases hr3 with rfl | rfl | rfl
    · cases hsd
    · cases hsd; cases hfr
    · cases hsd
  · intro r hr sd hsd fr hfr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    unfold ZSCfg.struct? kissatZSCfg at hsd
    rcases hr3 with rfl | rfl | rfl
    · cases hsd
    · cases hsd; cases hfr
    · cases hsd

private theorem zs_ph_cur_overwrite {ρ : Placement} {cnfBytes : List UInt8}
    (hfit0 : (ρ.base 0).toNat + cnfBytes.length < 2 ^ 64)
    {d : KissatDimacs} {j1 : Nat} (hlt : j1 < cnfBytes.length) (hch : cnfBytes[j1]'hlt = 112)
    (hdj0d : (cnfBytes.At (ρ.base 0)).inter (d.At (ρ.base 1 + 2304#64)) = ∅)
    (hdjf : (cnfBytes.At (ρ.base 0)).inter
      (({ d with cur := ρ.base 0 } : KissatDimacs).At (ρ.base 1 + 2304#64)) = ∅)
    {fsw_f fsw_s f_in : Nat} {ok : Bool} {mf' : Mem 64}
    (hr_swf : interpFn kissatModule fsw_f
      ⟨"kissat_skip_ws_comments", [i64, i64], [i64], Src.Dimacs.kissat_skip_ws_comments_body⟩
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ())
      ((cnfBytes.At (ρ.base 0)).union
        (({ d with cur := ρ.base 0 } : KissatDimacs).At (ρ.base 1 + 2304#64))) =
      .ok (ρ.base 0 + BitVec.ofNat 64 j1, ())
      ((cnfBytes.At (ρ.base 0)).union
        (({ d with cur := ρ.base 0 } : KissatDimacs).At (ρ.base 1 + 2304#64))))
    (hr_sws : interpFn kissatModule fsw_s
      ⟨"kissat_skip_ws_comments", [i64, i64], [i64], Src.Dimacs.kissat_skip_ws_comments_body⟩
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ())
      ((cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))) =
      .ok (ρ.base 0 + BitVec.ofNat 64 j1, ())
      ((cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))))
    (hrun_f : interpFn kissatModule f_in
      ⟨"kissat_parse_header", [i64, i64, i64], [.bool], Src.Dimacs.kissat_parse_header_body⟩
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1 + 2304#64, ())
      ((cnfBytes.At (ρ.base 0)).union
        (({ d with cur := ρ.base 0 } : KissatDimacs).At (ρ.base 1 + 2304#64))) =
      .ok (ok, ()) mf') :
    ∃ f_out, interpFn kissatModule f_out
      ⟨"kissat_parse_header", [i64, i64, i64], [.bool], Src.Dimacs.kissat_parse_header_body⟩
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1 + 2304#64, ())
      ((cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))) = .ok (ok, ()) mf' := by
  have hd_len := zs_dimacs_toBytes_len
  let ms : Mem 64 := (cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))
  let mf : Mem 64 := (cnfBytes.At (ρ.base 0)).union
    (({ d with cur := ρ.base 0 } : KissatDimacs).At (ρ.base 1 + 2304#64))
  have hwp_in : Func.wp (runEnv kissatModule) Src.Dimacs.kissat_parse_header_body
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1 + 2304#64, ()) mf
      (fun rv mv => rv = (ok, ()) ∧ mv = mf') (fun _ _ _ _ => False) := by
    have hren_eq := Func.renorm_eq_self (full_moduleOk.wf_mem zs_fnParseHeaderLit_mem)
    dsimp only at hren_eq; rw [← hren_eq]
    exact interpFlat_complete (M := kissatModule) (fun _ _ _ _ _ _ _ h => h) f_in
      (fun rv mv => rv = (ok, ()) ∧ mv = mf') (fun _ _ _ _ => False) [] []
      (pushTup (as := [i64, i64, i64])
        (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1 + 2304#64, ()) [])
      (reifyFunc Src.Dimacs.kissat_parse_header_body) mf (.ok (ok, ()) mf')
      (by t_kernel_rfl) .nil hrun_f (by intro h; cases h) ⟨rfl, rfl⟩
  have hstore_eq : storeMem ms i64 (ρ.base 1 + 2304#64 + 16#64)
        (ρ.base 0 + BitVec.ofNat 64 j1 + 1#64) =
      storeMem mf i64 (ρ.base 1 + 2304#64 + 16#64)
        (ρ.base 0 + BitVec.ofNat 64 j1 + 1#64) := by
    apply ExtHashMap.ext_getElem?; intro q
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?,
      zs_storeMem_get? (by decide), zs_storeMem_get? (by decide)]
    dsimp only [Ty.bytes, Ty.size, toBits, BitVec.setWidth_eq]
    by_cases hcur : (q - (ρ.base 1 + 2304#64 + 16#64)).toNat < 8
    · rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hcur),
        Option.some_or, Option.some_or]
    · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega),
        Option.none_or, Option.none_or]
      dsimp only [ms, mf]
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?,
        ExtHashMap.union_eq, ExtHashMap.union_eq,
        ExtHashMap.getElem?_union, ExtHashMap.getElem?_union]
      congr 1
      by_cases hqd : q ∈ d.At (ρ.base 1 + 2304#64)
      · obtain ⟨o, ho, rfl⟩ := (mem_At_iff _ _ _).mp hqd; rw [hd_len] at ho
        have ho_not_cur : ¬ (16 ≤ o ∧ o < 24) := by
          intro h16; apply hcur
          have hsub : (ρ.base 1 + 2304#64 + BitVec.ofNat 64 o) - (ρ.base 1 + 2304#64 + 16#64) =
              BitVec.ofNat 64 (o - 16) := by
            rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
            have ho_eq : BitVec.ofNat 64 o = BitVec.ofNat 64 16 + BitVec.ofNat 64 (o - 16) := by
              rw [← BitVec.ofNat_add]; congr 1; omega
            rw [ho_eq]; bv_omega
          rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?,
          get?_At_idx d.toBytes _ o (by omega) (by rw [hd_len]; decide),
          get?_At_idx ({ d with cur := ρ.base 0 } : KissatDimacs).toBytes _ o
            (by omega) (by rw [hd_len]; decide),
          List.getElem?_eq_getElem (by rw [hd_len]; exact ho),
          List.getElem?_eq_getElem (by rw [hd_len]; exact ho)]
        congr 1; exact (zs_dimacs_toBytes_cur_indep d (ρ.base 0) ho ho_not_cur).symm
      · have hqf : q ∉ ({ d with cur := ρ.base 0 } : KissatDimacs).At (ρ.base 1 + 2304#64) := by
          intro hmem; apply hqd
          obtain ⟨o, ho, rfl⟩ := (mem_At_iff _ _ _).mp hmem; rw [hd_len] at ho
          exact (mem_At_iff _ _ _).mpr ⟨o, by rw [hd_len]; exact ho, rfl⟩
        rw [ExtHashMap.getElem?_eq_none hqd, ExtHashMap.getElem?_eq_none hqf]
  have hld_p : ∀ (mA : Mem 64) (dA : KissatDimacs),
      (cnfBytes.At (ρ.base 0)).inter (dA.At (ρ.base 1 + 2304#64)) = ∅ →
      mA = (cnfBytes.At (ρ.base 0)).union (dA.At (ρ.base 1 + 2304#64)) →
      loadVal mA i8 (ρ.base 0 + BitVec.ofNat 64 j1) = some 112#8 := by
    intro mA dA hdjA hmA
    have hget : mA.get? (ρ.base 0 + BitVec.ofNat 64 j1) = some 112 := by
      rw [hmA, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      have hnd : (dA.At (ρ.base 1 + 2304#64))[ρ.base 0 + BitVec.ofNat 64 j1]? = none := by
        apply ExtHashMap.getElem?_eq_none; intro hmem
        exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdjA _
          (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
              exact ⟨(mem_At_iff _ _ _).mpr ⟨j1, hlt, rfl⟩, hmem⟩)
      rw [hnd, Option.none_or, ← ExtHashMap.get?_eq_getElem?,
        get?_At_idx cnfBytes _ j1 (by omega) (by omega), List.getElem?_eq_getElem hlt, hch]
    unfold loadVal; dsimp only [Ty.bytes, Ty.size]
    rw [mem_loadInt_def, mem_loadBytes_def]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil,
      List.mapM_cons, List.mapM_nil, id_eq, BitVec.add_zero, hget,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, ofBits]
    rfl
  have hst_ok_s : storeOk ms i64 (ρ.base 1 + 2304#64 + 16#64) := by
    have his : (ms.loadBytes (ρ.base 1 + 2304#64 + 16#64) 8).isSome := by
      rw [zs_loadBytes_isSome_iff]; intro j hj; dsimp only [ms]
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← ExtHashMap.get?_eq_getElem?,
        get?_At_idx d.toBytes _ (16 + j) (by omega) (by rw [hd_len]; omega),
        List.getElem?_eq_getElem (by rw [hd_len]; omega), Option.some_or]; rfl
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp his
    exact ⟨Int.ofBytes bs, by dsimp only [Ty.bytes, Ty.size]; rw [mem_loadInt_def, hbs]; rfl⟩
  have huge_f : (ρ.base 0 + BitVec.ofNat 64 cnfBytes.length).ule
      (ρ.base 0 + BitVec.ofNat 64 j1) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cnfBytes.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ρ.base 0).toNat + j1 < 2 ^ 64),
      Nat.mod_eq_of_lt hfit0]
    omega
  dsimp only [Func.wp, Src.Dimacs.kissat_parse_header_body, wp, vals, Arg.val] at hwp_in
  obtain ⟨P_sw, E_sw, ⟨b_sw, f_sw, res_sw, hlk_sw, hrun_sw, hne_sw, hok_sw⟩, hP_sw, hE_sw⟩ := hwp_in
  have hlk_sw_eq := lookupFn_of_mem full_moduleOk.nodup zs_fnSkipWsCommentsLit_mem
  rw [hlk_sw_eq] at hlk_sw; cases hlk_sw
  cases res_sw with
  | outOfFuel => exact False.elim (hne_sw rfl)
  | ub => exact False.elim hok_sw
  | exit _ _ _ => exact False.elim (hE_sw _ _ _ _ hok_sw)
  | ok r_sw m_sw =>
    rcases r_sw with ⟨r_sw_v, ⟨⟩⟩
    have heq_sw := interpFn_ok_eq hrun_sw hr_swf
    have hr_eq : r_sw_v = ρ.base 0 + BitVec.ofNat 64 j1 := congrArg Prod.fst heq_sw.1
    have hm_eq : m_sw = mf := heq_sw.2
    subst hr_eq; subst hm_eq
    have hcont := hP_sw (ρ.base 0 + BitVec.ofNat 64 j1, ()) mf hok_sw
    dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, liftCmp, lift2, vals, Arg.val] at hcont
    simp only [huge_f, Bool.false_eq_true, false_implies, true_implies, true_and] at hcont
    obtain ⟨ch_v, hld_ch, hch_br⟩ := hcont
    have hch_eq := Option.some.inj
      (hld_ch.symm.trans (hld_p mf { d with cur := ρ.base 0 } hdjf rfl))
    subst hch_eq
    obtain ⟨_, hcont_after⟩ := hch_br.2 (by decide)
    have hwp_out : Func.wp (runEnv kissatModule) Src.Dimacs.kissat_parse_header_body
        (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1 + 2304#64, ()) ms
        (fun rv mv => rv = (ok, ()) ∧ mv = mf') (fun _ _ _ _ => False) := by
      dsimp only [Func.wp, Src.Dimacs.kissat_parse_header_body, wp, vals, Arg.val]
      refine ⟨fun rv mv => rv = (ρ.base 0 + BitVec.ofNat 64 j1, ()) ∧ mv = ms,
        fun _ _ _ _ => False, zs_runEnv_of_interpFn zs_fnSkipWsCommentsLit_mem hr_sws,
        fun _ _ ⟨hrv, hmv⟩ => ?_, fun _ _ _ _ hx => hx⟩
      subst hrv; subst hmv
      dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, liftCmp, lift2, vals, Arg.val]
      simp only [huge_f, Bool.false_eq_true, false_implies, true_implies, true_and]
      refine ⟨112#8, hld_p ms d hdj0d rfl,
        (fun h => absurd (of_decide_eq_true h) (by decide)), fun _ => ⟨hst_ok_s, ?_⟩⟩
      rcases hcont_after with ⟨P_w, E_w, hcall_w, hP_w, hE_w⟩
      exact ⟨P_w, E_w, hstore_eq.symm ▸ hcall_w, hP_w, hE_w⟩
    have hterm_run : EnvTerminates kissatModule (runEnv kissatModule) :=
      fun _ _ _ _ _ _ _ ⟨b, f, res, hl, hr, hn, ho⟩ => ⟨b, hl, f, res, hr, hn, ho⟩
    have hren := Func.renorm_spec (full_moduleOk.wf_mem zs_fnParseHeaderLit_mem) hwp_out
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
    obtain ⟨f, res, hr, hne, hok⟩ := wp_terminates_flat hterm_run
      (fun rv mv => rv = (ok, ()) ∧ mv = mf') (fun _ _ _ _ => False)
      (reifyFunc Src.Dimacs.kissat_parse_header_body) (by t_kernel_rfl) [] []
      (pushTup (as := [i64, i64, i64])
        (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1 + 2304#64, ()) [])
      ms .nil hren
    cases res with
    | outOfFuel => exact False.elim (hne rfl)
    | ub | exit _ _ _ => exact False.elim hok
    | ok rv mv => rcases hok with ⟨rfl, rfl⟩; exact ⟨f, hr⟩

private theorem zs_ph_recombine_optRel {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 3456)
    {cnfBytes : List UInt8} (hlen0 : cnfBytes.length = ρ₁.size 0)
    {d₁ d₂ d₁' : KissatDimacs} {r₁ r₂ m₁ m₂ mf₁' mf₂' : Mem 64}
    (hm : ZSKissatOptRel ρ₁ ρ₂ m₁ m₂)
    (hdj1 : ((cnfBytes.At (ρ₁.base 0)).union (d₁.At (ρ₁.base 1 + 2304#64))).inter r₁ = ∅)
    (hdj2 : ((cnfBytes.At (ρ₂.base 0)).union (d₂.At (ρ₂.base 1 + 2304#64))).inter r₂ = ∅)
    (hu1 : m₁ = ((cnfBytes.At (ρ₁.base 0)).union (d₁.At (ρ₁.base 1 + 2304#64))).union r₁)
    (hu2 : m₂ = ((cnfBytes.At (ρ₂.base 0)).union (d₂.At (ρ₂.base 1 + 2304#64))).union r₂)
    (hdj1' : mf₁'.inter r₁ = ∅) (hdj2' : mf₂'.inter r₂ = ∅)
    (hmf1'_eq : mf₁' = (cnfBytes.At (ρ₁.base 0)).union (d₁'.At (ρ₁.base 1 + 2304#64)))
    (hmf'_rel : ZSMemRel kissatZSCfg ρ₁ ρ₂ mf₁' mf₂') :
    ZSKissatOptRel ρ₁ ρ₂ (mf₁'.union r₁) (mf₂'.union r₂) := by
  have hsz0_2 : cnfBytes.length = ρ₂.size 0 := hlen0.trans (hvp.sameSize 0 (by decide))
  have hsz1_2 : ρ₂.size 1 = 3456 := (hvp.sameSize 1 (by decide)).symm.trans hsz1
  have hd_len := zs_dimacs_toBytes_len
  let ms₁ := (cnfBytes.At (ρ₁.base 0)).union (d₁.At (ρ₁.base 1 + 2304#64))
  let ms₂ := (cnfBytes.At (ρ₂.base 0)).union (d₂.At (ρ₂.base 1 + 2304#64))
  have hdom_mf1' : ∀ p, (mf₁'.get? p).isSome = true ↔ (ms₁.get? p).isSome = true := by
    intro p
    simp only [hmf1'_eq, ms₁, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
      ExtHashMap.getElem?_union]
    have hd_dom : (d₁'.At (ρ₁.base 1 + 2304#64))[p]?.isSome =
        (d₁.At (ρ₁.base 1 + 2304#64))[p]?.isSome := by
      cases h1 : (d₁'.At (ρ₁.base 1 + 2304#64))[p]? with
      | some _ =>
        have hmem : p ∈ d₁'.At (ρ₁.base 1 + 2304#64) :=
          ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h1]; rfl)
        obtain ⟨o, ho, rfl⟩ := (mem_At_iff _ _ _).mp hmem; rw [hd_len] at ho
        have hmem2 : ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 o ∈ d₁.At (ρ₁.base 1 + 2304#64) :=
          (mem_At_iff _ _ _).mpr ⟨o, by rw [hd_len]; exact ho, rfl⟩
        rw [ExtHashMap.mem_iff_isSome_getElem?.mp hmem2]; rfl
      | none =>
        have hnm : p ∉ d₁.At (ρ₁.base 1 + 2304#64) := fun hmem => by
          obtain ⟨o, ho, rfl⟩ := (mem_At_iff _ _ _).mp hmem; rw [hd_len] at ho
          have hmem1 : ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 o ∈ d₁'.At (ρ₁.base 1 + 2304#64) :=
            (mem_At_iff _ _ _).mpr ⟨o, by rw [hd_len]; exact ho, rfl⟩
          have := ExtHashMap.mem_iff_isSome_getElem?.mp hmem1; rw [h1] at this; cases this
        rw [ExtHashMap.getElem?_eq_none hnm]
    cases h1 : (d₁'.At (ρ₁.base 1 + 2304#64))[p]? <;>
      cases h2 : (d₁.At (ρ₁.base 1 + 2304#64))[p]? <;> simp_all
  have hget_union : ∀ {a b : Mem 64} (hdj : a.inter b = ∅) (p : BitVec 64),
      (a.union b).get? p = if (a.get? p).isSome then a.get? p else b.get? p := by
    intro a b hdj p
    rw [union_comm_of_disjoint a b hdj, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
      ExtHashMap.getElem?_union]
    cases ha : a[p]? <;> simp [ExtHashMap.get?_eq_getElem?, ha]
  have hsm_iff : ∀ (r : Nat) (hr : r < 3) (o : Nat) (ho : o < ρ₁.size r),
      ((mf₁'.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = true ↔
        r = 0 ∨ (r = 1 ∧ 2304 ≤ o ∧ o < 2336)) ∧
      ((mf₂'.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome = true ↔
        r = 0 ∨ (r = 1 ∧ 2304 ≤ o ∧ o < 2336)) := by
    intro r hr o ho
    have h1 : (mf₁'.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = true ↔
        r = 0 ∨ (r = 1 ∧ 2304 ≤ o ∧ o < 2336) := by
      rw [hdom_mf1']
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr3 with rfl | rfl | rfl
      · constructor
        · intro _; exact Or.inl rfl
        · intro _; dsimp only [ms₁]
          rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
          have hf0 := hvp.valid₁.fits 0 (by decide)
          have h0m : (cnfBytes.At (ρ₁.base 0))[ρ₁.base 0 + BitVec.ofNat 64 o]? =
              some (cnfBytes[o]'(by omega)) := by
            rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx cnfBytes _ o (by omega) (by omega),
              List.getElem?_eq_getElem (by omega)]
          cases (d₁.At (ρ₁.base 1 + 2304#64))[ρ₁.base 0 + BitVec.ofNat 64 o]? <;> simp [h0m]
      · constructor
        · intro hsm
          have hmem : ρ₁.base 1 + BitVec.ofNat 64 o ∈ ms₁ :=
            ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [← ExtHashMap.get?_eq_getElem?])
          dsimp only [ms₁] at hmem; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hmem
          rcases hmem with h0 | hd
          · exfalso; obtain ⟨i, hi, hie⟩ := (mem_At_iff _ _ _).mp h0
            exact hvp.valid₁.disjoint 1 (by decide) 0 (by decide) (by decide) _ ⟨o, ho, rfl⟩
              ⟨i, hlen0 ▸ hi, hie⟩
          · obtain ⟨j, hj, hje⟩ := (mem_At_iff _ _ _).mp hd; rw [hd_len] at hj
            have hje' : ρ₁.base 1 + BitVec.ofNat 64 o = ρ₁.base 1 + BitVec.ofNat 64 (2304 + j) := by
              rw [hje, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add]
            have heqo := hvp.valid₁.add_ofNat_inj (by decide) (by omega) (by omega) hje'
            exact Or.inr ⟨rfl, by omega, by omega⟩
        · rintro (h0 | ⟨_, h1a, h1b⟩)
          · cases h0
          · dsimp only [ms₁]
            rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
            have ha : ρ₁.base 1 + BitVec.ofNat 64 o =
                ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (o - 2304) := by
              rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add, show 2304 + (o - 2304) = o by omega]
            rw [ha, ← ExtHashMap.get?_eq_getElem?,
              get?_At_idx d₁.toBytes _ (o - 2304) (by omega) (by rw [hd_len]; omega),
              List.getElem?_eq_getElem (by rw [hd_len]; omega), Option.some_or]; rfl
      · constructor
        · intro hsm
          have hmem : ρ₁.base 2 + BitVec.ofNat 64 o ∈ ms₁ :=
            ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [← ExtHashMap.get?_eq_getElem?])
          dsimp only [ms₁] at hmem; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hmem
          rcases hmem with h0 | hd
          · obtain ⟨i, hi, hie⟩ := (mem_At_iff _ _ _).mp h0
            exact False.elim (hvp.valid₁.disjoint 2 (by decide) 0 (by decide) (by decide) _
              ⟨o, ho, rfl⟩ ⟨i, hlen0 ▸ hi, hie⟩)
          · obtain ⟨j, hj, hje⟩ := (mem_At_iff _ _ _).mp hd; rw [hd_len] at hj
            exact False.elim (hvp.valid₁.disjoint 2 (by decide) 1 (by decide) (by decide) _
              ⟨o, ho, rfl⟩ ⟨2304 + j, by omega, by
                rw [hje, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
                  BitVec.add_assoc, ← BitVec.ofNat_add]⟩)
        · rintro (h0 | ⟨h1, _⟩)
          · cases h0
          · cases h1
    exact ⟨h1, (hmf'_rel.mappedEq r hr o ho).symm.trans h1⟩
  have hr_orig : ∀ (r : RegionId) (hr : r < 3) (o : Nat) (ho : o < ρ₁.size r),
      ¬ (r = 0 ∨ (r = 1 ∧ 2304 ≤ o ∧ o < 2336)) →
      r₁.get? (ρ₁.base r + BitVec.ofNat 64 o) = m₁.get? (ρ₁.base r + BitVec.ofNat 64 o) ∧
      r₂.get? (ρ₂.base r + BitVec.ofNat 64 o) = m₂.get? (ρ₂.base r + BitVec.ofNat 64 o) := by
    intro r hr o ho hnot
    have ⟨hs1, _⟩ := hsm_iff r hr o ho
    have hm1_n : (ms₁.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = false := by
      cases h : (ms₁.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome
      · rfl
      · exact False.elim (hnot (hs1.mp ((hdom_mf1' _).mpr h)))
    have hm2_n : (ms₂.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome = false := by
      cases h : (ms₂.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome
      · rfl
      · exfalso
        have hmem : ρ₂.base r + BitVec.ofNat 64 o ∈ ms₂ :=
          ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [← ExtHashMap.get?_eq_getElem?])
        dsimp only [ms₂] at hmem; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hmem
        rcases hmem with h0 | hd
        · obtain ⟨i, hi, hie⟩ := (mem_At_iff _ _ _).mp h0
          by_cases hr0 : r = 0
          · exact hnot (Or.inl hr0)
          · exact hvp.valid₂.disjoint r hr 0 (by decide) hr0 _
              ⟨o, (hvp.sameSize r hr) ▸ ho, rfl⟩ ⟨i, hsz0_2 ▸ hi, hie⟩
        · obtain ⟨j, hj, hje⟩ := (mem_At_iff _ _ _).mp hd; rw [hd_len] at hj
          by_cases hr1 : r = 1
          · subst hr1
            have hje' : ρ₂.base 1 + BitVec.ofNat 64 o = ρ₂.base 1 + BitVec.ofNat 64 (2304 + j) := by
              rw [hje, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add]
            have heqo := hvp.valid₂.add_ofNat_inj (by decide) (by omega) (by omega) hje'
            exact hnot (Or.inr ⟨rfl, by omega, by omega⟩)
          · exact hvp.valid₂.disjoint r hr 1 (by decide) hr1 _
              ⟨o, (hvp.sameSize r hr) ▸ ho, rfl⟩
              ⟨2304 + j, by omega, by
                rw [hje, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
                  BitVec.add_assoc, ← BitVec.ofNat_add]⟩
    exact ⟨by conv => rhs; rw [hu1, hget_union hdj1, hm1_n]; simp only [Bool.false_eq_true,
      ↓reduceIte],
           by conv => rhs; rw [hu2, hget_union hdj2, hm2_n]; simp only [Bool.false_eq_true,
             ↓reduceIte]⟩
  refine ⟨⟨?_, ?_, ?_, ?_, fun h => by cases h⟩, ?_⟩
  · intro p hp; rw [hget_union hdj1'] at hp; split at hp
    · exact hmf'_rel.dom₁ p hp
    · apply hm.1.dom₁ p; rw [hu1, hget_union hdj1]
      have hnone : (ms₁.get? p).isSome = false := by
        cases h : (ms₁.get? p).isSome
        · rfl
        · exfalso
          exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj1 p
            (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [←
                  ExtHashMap.get?_eq_getElem?]),
                  ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [← ExtHashMap.get?_eq_getElem?])⟩)
      rw [hnone]; exact hp
  · intro p hp; rw [hget_union hdj2'] at hp; split at hp
    · exact hmf'_rel.dom₂ p hp
    · apply hm.1.dom₂ p; rw [hu2, hget_union hdj2]
      have hnone : (ms₂.get? p).isSome = false := by
        cases h : (ms₂.get? p).isSome
        · rfl
        · exfalso
          exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj2 p
            (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [←
                  ExtHashMap.get?_eq_getElem?]),
                  ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [← ExtHashMap.get?_eq_getElem?])⟩)
      rw [hnone]; exact hp
  · intro r hr o ho
    rw [hget_union hdj1', hget_union hdj2']
    have ⟨hs1, hs2⟩ := hsm_iff r hr o ho
    by_cases hin_sm : r = 0 ∨ (r = 1 ∧ 2304 ≤ o ∧ o < 2336)
    · rw [hs1.mpr hin_sm, hs2.mpr hin_sm]; simp only [↓reduceIte]
      exact Bool.eq_iff_iff.mpr (hmf'_rel.mappedEq r hr o ho)
    · have hf1 : (mf₁'.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = false := by
        cases h : (mf₁'.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome
        · rfl
        · exact False.elim (hin_sm (hs1.mp h))
      have hf2 : (mf₂'.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome = false := by
        cases h : (mf₂'.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome
        · rfl
        · exact False.elim (hin_sm (hs2.mp h))
      rw [hf1, hf2]; simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨e1, e2⟩ := hr_orig r hr o ho hin_sm; rw [e1, e2]; exact hm.1.mappedEq r hr o ho
  · intro r hr o ho hsc
    rw [hget_union hdj1', hget_union hdj2']
    have ⟨hs1, hs2⟩ := hsm_iff r hr o ho
    by_cases hin_sm : r = 0 ∨ (r = 1 ∧ 2304 ≤ o ∧ o < 2336)
    · rw [hs1.mpr hin_sm, hs2.mpr hin_sm]
      simp only [↓reduceIte]; exact hmf'_rel.scalarBytes r hr o ho hsc
    · have hf1 : (mf₁'.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = false := by
        cases h : (mf₁'.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome
        · rfl
        · exact False.elim (hin_sm (hs1.mp h))
      have hf2 : (mf₂'.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome = false := by
        cases h : (mf₂'.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome
        · rfl
        · exact False.elim (hin_sm (hs2.mp h))
      rw [hf1, hf2]; simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨e1, e2⟩ := hr_orig r hr o ho hin_sm; rw [e1, e2]; exact hm.1.scalarBytes r hr o ho hsc
  · intro q hq hne v₁ v₂ hl1 hl2
    by_cases h290 : q = 290
    · subst h290
      have hk290 : fullM6HdrDesc.slotKind 290 = .ptr 0 true := by t_kernel_rfl
      rw [hk290]
      have hlg : ∀ (mf' r_x : Mem 64) (ρ : Placement) (hdj' : mf'.inter r_x = ∅)
          (hs_in : ∀ j < 8, (mf'.get? (ρ.base 1 + BitVec.ofNat 64 (8 * 290 + j))).isSome = true),
          loadVal (mf'.union r_x) i64 (ρ.base 1 + BitVec.ofNat 64 (8 * 290)) =
          loadVal mf' i64 (ρ.base 1 + BitVec.ofNat 64 (8 * 290)) := by
        intro mf' r_x ρ hdj' hs_in
        apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
        rw [hget_union hdj', BitVec.add_assoc, ← BitVec.ofNat_add, hs_in j hj]; rfl
      rw [hlg mf₁' r₁ ρ₁ hdj1' (fun j hj => (hsm_iff 1 (by decide) (8 * 290 + j) (by omega)).1.mpr
        (Or.inr ⟨rfl, by omega, by omega⟩))] at hl1
      rw [hlg mf₂' r₂ ρ₂ hdj2' (fun j hj => (hsm_iff 1 (by decide) (8 * 290 + j) (by omega)).2.mpr
        (Or.inr ⟨rfl, by omega, by omega⟩))] at hl2
      have hr := hmf'_rel.ptrSlots 1 (by decide) fullM6HdrDesc rfl 290 hne v₁ v₂ hl1 hl2
      rw [hk290] at hr; rcases hr with ⟨_, o, _, _, rfl, rfl⟩
      exact Or.inr (by unfold Placement.delta; bv_omega)
    · have hnot_d : ¬ (288 ≤ q ∧ q < 292) := by
        intro hq_in; have : q = 288 ∨ q = 289 ∨ q = 291 := by omega
        rcases this with rfl | rfl | rfl <;> exact hne (by t_kernel_rfl)
      have hlg_orig : loadVal (mf₁'.union r₁) i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) =
            loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) ∧
          loadVal (mf₂'.union r₂) i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) =
            loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) := by
        constructor <;> (apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj)
        · rw [hget_union hdj1', BitVec.add_assoc, ← BitVec.ofNat_add]
          have hnot : ¬ ((1 : Nat) = 0 ∨ (1 = 1 ∧ 2304 ≤ 8 * q + j ∧ 8 * q + j < 2336)) := by omega
          have hf : (mf₁'.get? (ρ₁.base 1 + BitVec.ofNat 64 (8 * q + j))).isSome = false := by
            cases h : (mf₁'.get? (ρ₁.base 1 + BitVec.ofNat 64 (8 * q + j))).isSome
            · rfl
            · exact False.elim (hnot ((hsm_iff 1 (by decide) (8 * q + j) (by omega)).1.mp h))
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hr_orig 1 (by decide) (8 * q + j) (by omega) hnot).1
        · rw [hget_union hdj2', BitVec.add_assoc, ← BitVec.ofNat_add]
          have hnot : ¬ ((1 : Nat) = 0 ∨ (1 = 1 ∧ 2304 ≤ 8 * q + j ∧ 8 * q + j < 2336)) := by omega
          have hf : (mf₂'.get? (ρ₂.base 1 + BitVec.ofNat 64 (8 * q + j))).isSome = false := by
            cases h : (mf₂'.get? (ρ₂.base 1 + BitVec.ofNat 64 (8 * q + j))).isSome
            · rfl
            · exact False.elim (hnot ((hsm_iff 1 (by decide) (8 * q + j) (by omega)).2.mp h))
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hr_orig 1 (by decide) (8 * q + j) (by omega) hnot).2
      rw [hlg_orig.1] at hl1; rw [hlg_orig.2] at hl2
      exact hm.2 q hq hne v₁ v₂ hl1 hl2

private theorem zs_ph_early_fail {ρ : Placement} {cnfBytes : List UInt8}
    (hfit0 : (ρ.base 0).toNat + cnfBytes.length < 2 ^ 64)
    {d : KissatDimacs} {j1 : Nat} (hj1 : j1 ≤ cnfBytes.length)
    (hnot_p : ¬ ∃ hlt : j1 < cnfBytes.length, cnfBytes[j1]'hlt = 112)
    (hdj0d : (cnfBytes.At (ρ.base 0)).inter (d.At (ρ.base 1 + 2304#64)) = ∅)
    {fsw : Nat}
    (hr_sw : interpFn kissatModule fsw
      ⟨"kissat_skip_ws_comments", [i64, i64], [i64], Src.Dimacs.kissat_skip_ws_comments_body⟩
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ())
      ((cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))) =
      .ok (ρ.base 0 + BitVec.ofNat 64 j1, ())
      ((cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64)))) :
    ∃ f, interpFn kissatModule f
      ⟨"kissat_parse_header", [i64, i64, i64], [.bool], Src.Dimacs.kissat_parse_header_body⟩
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1 + 2304#64, ())
      ((cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))) =
      .ok (false, ()) ((cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))) := by
  let ms : Mem 64 := (cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64))
  have hwp : Func.wp (runEnv kissatModule) Src.Dimacs.kissat_parse_header_body
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1 + 2304#64, ()) ms
      (fun rv mv => rv = (false, ()) ∧ mv = ms) (fun _ _ _ _ => False) := by
    dsimp only [Func.wp, Src.Dimacs.kissat_parse_header_body, wp, vals, Arg.val]
    refine ⟨fun rv mv => rv = (ρ.base 0 + BitVec.ofNat 64 j1, ()) ∧ mv = ms,
      fun _ _ _ _ => False, zs_runEnv_of_interpFn zs_fnSkipWsCommentsLit_mem hr_sw,
      fun _ _ ⟨hrv, hmv⟩ => ?_, fun _ _ _ _ hx => hx⟩
    subst hrv; subst hmv
    dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, liftCmp, lift2, vals, Arg.val]
    by_cases hlt : j1 < cnfBytes.length
    · have hne_ch : cnfBytes[j1]'hlt ≠ 112 := fun hc => hnot_p ⟨hlt, hc⟩
      have huge_f : (ρ.base 0 + BitVec.ofNat 64 cnfBytes.length).ule
          (ρ.base 0 + BitVec.ofNat 64 j1) = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cnfBytes.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (ρ.base 0).toNat + j1 < 2 ^ 64),
          Nat.mod_eq_of_lt hfit0]
        omega
      have hget : ms.get? (ρ.base 0 + BitVec.ofNat 64 j1) = some (cnfBytes[j1]'hlt) := by
        dsimp only [ms]
        rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
        have hnd : (d.At (ρ.base 1 + 2304#64))[ρ.base 0 + BitVec.ofNat 64 j1]? = none := by
          apply ExtHashMap.getElem?_eq_none; intro hmem
          exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj0d _
            (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                exact ⟨(mem_At_iff _ _ _).mpr ⟨j1, hlt, rfl⟩, hmem⟩)
        rw [hnd, Option.none_or, ← ExtHashMap.get?_eq_getElem?,
          get?_At_idx cnfBytes _ j1 (by omega) (by omega), List.getElem?_eq_getElem hlt]
      have hld : loadVal ms i8 (ρ.base 0 + BitVec.ofNat 64 j1) =
          some (BitVec.ofNat 8 (cnfBytes[j1]'hlt).toNat) := by
        unfold loadVal; dsimp only [Ty.bytes, Ty.size]
        rw [mem_loadInt_def, mem_loadBytes_def]
        simp only [List.range, List.range.loop, List.map_cons, List.map_nil,
          List.mapM_cons, List.mapM_nil, id_eq, BitVec.add_zero, hget,
          Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, ofBits]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp only [Int.ofBytes, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
        have hlt256 : (cnfBytes[j1]'hlt).toNat < 256 := (cnfBytes[j1]'hlt).toBitVec.isLt
        have h1 : (((cnfBytes[j1]'hlt).toNat : Int) % 256).toNat = (cnfBytes[j1]'hlt).toNat := by
          omega
        simpa using h1
      have hne_bv : BitVec.ofNat 8 (cnfBytes[j1]'hlt).toNat ≠ 112 := fun heq => by
        apply hne_ch; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have h := congrArg BitVec.toNat heq
        have hlt256 : (cnfBytes[j1]'hlt).toNat < 256 := (cnfBytes[j1]'hlt).toBitVec.isLt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256] at h
        exact h
      have hne_zext : BitVec.setWidth 32 (BitVec.ofNat 8 (cnfBytes[j1]'hlt).toNat) ≠
          BitVec.setWidth 32 (BitVec.setWidth 8 (112#32)) := by
        intro heq; apply hne_bv; apply BitVec.eq_of_toNat_eq
        have hn := congrArg BitVec.toNat heq
        have h112 : (112#32 : BitVec 32).toNat = 112 := rfl
        have h112_8 : (112 : BitVec 8).toNat = 112 := rfl
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h112] at hn
        have hlt256 : (cnfBytes[j1]'hlt).toNat < 256 := (cnfBytes[j1]'hlt).toBitVec.isLt
        simp only [BitVec.toNat_ofNat, h112_8]; omega
      rw [huge_f]
      refine ⟨(fun h => by cases h), fun _ => ⟨_, hld, fun _ => ⟨rfl, rfl⟩,
        fun hf => absurd hne_zext (of_decide_eq_false hf)⟩⟩
    · have heq_j : j1 = cnfBytes.length := by omega
      subst heq_j
      have huge_t : (ρ.base 0 + BitVec.ofNat 64 cnfBytes.length).ule
          (ρ.base 0 + BitVec.ofNat 64 cnfBytes.length) = true := by simp [BitVec.ule]
      rw [huge_t]; exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  have hterm_run : EnvTerminates kissatModule (runEnv kissatModule) :=
    fun _ _ _ _ _ _ _ ⟨b, f, res, hl, hr, hn, ho⟩ => ⟨b, hl, f, res, hr, hn, ho⟩
  have hren := Func.renorm_spec (full_moduleOk.wf_mem zs_fnParseHeaderLit_mem) hwp
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  obtain ⟨f, res, hr, hne, hok⟩ := wp_terminates_flat hterm_run
    (fun rv mv => rv = (false, ()) ∧ mv = ms) (fun _ _ _ _ => False)
    (reifyFunc Src.Dimacs.kissat_parse_header_body) (by t_kernel_rfl) [] []
    (pushTup (as := [i64, i64, i64])
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1 + 2304#64, ()) [])
    ms .nil hren
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub | exit _ _ _ => exact False.elim hok
  | ok rv mv => rcases hok with ⟨rfl, rfl⟩; exact ⟨f, hr⟩

/-! ## 3. Public `kissat_parse_header` Arbitrary-`cnfBytes` Preservation Theorem -/

/-- `kissat_parse_header` runs identically across any valid pair `(ρ₁, ρ₂)` and preserves
`ZSKissatOptRel` for **ANY** `cnfBytes` (valid OR invalid `parseHeader cnfBytes = none`)! -/
public theorem zs_kissat_parse_header_step_opt {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 3456)
    {cnfBytes : List UInt8} (hlen0 : cnfBytes.length = ρ₁.size 0)
    {m₁ m₂ : Mem 64} (hm : ZSKissatOptRel ρ₁ ρ₂ m₁ m₂)
    (hin1 : ∀ i (hi : i < cnfBytes.length),
      m₁.get? (ρ₁.base 0 + BitVec.ofNat 64 i) = some (cnfBytes[i]'hi))
    (hfull1 : ∀ o, 2304 ≤ o → o < 3456 →
      (m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true) :
    let fnPh : Fn := ⟨"kissat_parse_header", [i64, i64, i64], [.bool],
      Src.Dimacs.kissat_parse_header_body⟩
    ∃ (f₁ f₂ : Nat) (ok : Bool) (m₁' m₂' : Mem 64),
      interpFn kissatModule f₁ fnPh
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64, ()) m₁ =
          .ok (ok, ()) m₁' ∧
      interpFn kissatModule f₂ fnPh
        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64, ()) m₂ =
          .ok (ok, ()) m₂' ∧
      ZSKissatOptRel ρ₁ ρ₂ m₁' m₂' := by
  intro fnPh
  have hsz0_2 : cnfBytes.length = ρ₂.size 0 := hlen0.trans (hvp.sameSize 0 (by decide))
  have hsz1_2 : ρ₂.size 1 = 3456 := (hvp.sameSize 1 (by decide)).symm.trans hsz1
  have hfit0_1 : (ρ₁.base 0).toNat + cnfBytes.length < 2 ^ 64 := by
    have := hvp.valid₁.fits 0 (by decide); omega
  have hfit0_2 : (ρ₂.base 0).toNat + cnfBytes.length < 2 ^ 64 := by
    have := hvp.valid₂.fits 0 (by decide); omega
  have hd_len := zs_dimacs_toBytes_len
  have hin2 : ∀ i (hi : i < cnfBytes.length),
      m₂.get? (ρ₂.base 0 + BitVec.ofNat 64 i) = some (cnfBytes[i]'hi) := fun i hi => by
    rw [← hm.1.scalarBytes 0 (by decide) i (by omega) rfl, hin1 i hi]
  have hd_map1 : ∀ o < 32, (m₁.get? (ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 o)).isSome = true := by
    intro o ho
    rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact hfull1 (2304 + o) (by omega) (by omega)
  have hd_map2 : ∀ o < 32, (m₂.get? (ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 o)).isSome = true := by
    intro o ho
    rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← hm.1.mappedEq 1 (by decide) (2304 + o) (by omega)]
    exact hfull1 (2304 + o) (by omega) (by omega)
  obtain ⟨d₁, r₁, hdj0d1, hdj1, hu1, hgd1⟩ :=
    zs_split_dimacs_sub hvp.valid₁ hlen0 hsz1 hin1 hd_map1
  obtain ⟨d₂, r₂, hdj0d2, hdj2, hu2, hgd2⟩ :=
    zs_split_dimacs_sub hvp.valid₂ hsz0_2 hsz1_2 hin2 hd_map2
  let ms₁ := (cnfBytes.At (ρ₁.base 0)).union (d₁.At (ρ₁.base 1 + 2304#64))
  let ms₂ := (cnfBytes.At (ρ₂.base 0)).union (d₂.At (ρ₂.base 1 + 2304#64))
  have hskip_wp : ∀ (ρ : Placement) (hfit0 : (ρ.base 0).toNat + cnfBytes.length < 2 ^ 64)
      (ms : Mem 64) (d : KissatDimacs)
      (hdj0d : (cnfBytes.At (ρ.base 0)).inter (d.At (ρ.base 1 + 2304#64)) = ∅),
      ms = (cnfBytes.At (ρ.base 0)).union (d.At (ρ.base 1 + 2304#64)) →
      ∃ f j, j ≤ cnfBytes.length ∧ cnfBytes.drop j = skipWsComments cnfBytes ∧
        interpFn kissatModule f
          ⟨"kissat_skip_ws_comments", [i64, i64], [i64], Src.Dimacs.kissat_skip_ws_comments_body⟩
          (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ()) ms =
            .ok (ρ.base 0 + BitVec.ofNat 64 j, ()) ms := by
    intro ρ hfit0 ms d hdj0d hms
    have hwp : fullEnv "kissat_skip_ws_comments" [i64, i64] [i64]
        (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ()) ms
        (fun rv mv => ∃ j, j ≤ cnfBytes.length ∧ cnfBytes.drop j = skipWsComments cnfBytes ∧
          rv = (ρ.base 0 + BitVec.ofNat 64 j, ()) ∧ mv = ms) (fun _ _ _ _ => False) :=
      zs_fullEnv_has_skip_ws_comments _ _ _ _ ⟨ρ.base 0, cnfBytes, 0, Eq (d.At (ρ.base 1 +
        2304#64)),
        by simp, rfl, hfit0, Nat.zero_le _,
        sep_iff.mpr ⟨_, _, hms.symm, hdj0d, rfl, rfl⟩,
        fun j _ hj hdrop => ⟨j, hj, by simpa using hdrop, rfl, rfl⟩⟩
    have hwp_m := full_moduleOk.ofModule.wp_mem zs_fnSkipWsCommentsLit_mem
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_fnSkipWsCommentsLit_mem), hwp⟩
    obtain ⟨f, rv, mv, hr, j, hj, hdrop, rfl, rfl⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_fnSkipWsCommentsLit_mem hwp_m
    exact ⟨f, j, hj, hdrop, hr⟩
  obtain ⟨fsw1, j1, hj1, hdrop1, hsw1⟩ := hskip_wp ρ₁ hfit0_1 ms₁ d₁ hdj0d1 rfl
  obtain ⟨fsw2, j2, hj2, hdrop2, hsw2⟩ := hskip_wp ρ₂ hfit0_2 ms₂ d₂ hdj0d2 rfl
  have hjeq : j2 = j1 := by
    have hlen := congrArg List.length (hdrop2.trans hdrop1.symm)
    rw [List.length_drop, List.length_drop] at hlen; omega
  subst j2
  by_cases hp_ok : ∃ hlt : j1 < cnfBytes.length, cnfBytes[j1]'hlt = 112
  · obtain ⟨hlt, hch⟩ := hp_ok
    let d₁f : KissatDimacs := { d₁ with cur := ρ₁.base 0 }
    let d₂f : KissatDimacs := { d₂ with cur := ρ₂.base 0 }
    let mf₁ := (cnfBytes.At (ρ₁.base 0)).union (d₁f.At (ρ₁.base 1 + 2304#64))
    let mf₂ := (cnfBytes.At (ρ₂.base 0)).union (d₂f.At (ρ₂.base 1 + 2304#64))
    have hdj_f : ∀ (ρ : Placement) (hV : ZSValidPlacement kissatZSCfg ρ)
        (hsz0 : cnfBytes.length = ρ.size 0) (hsz1' : ρ.size 1 = 3456) (d : KissatDimacs),
        (cnfBytes.At (ρ.base 0)).inter (d.At (ρ.base 1 + 2304#64)) = ∅ := by
      intro ρ hV hsz0 hsz1' d
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hp
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp.1
      obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp hp.2; rw [hd_len] at hj
      exact hV.disjoint 0 (by decide) 1 (by decide) (by decide) _ ⟨i, hsz0 ▸ hi, rfl⟩
        ⟨2304 + j, by omega, by
          rw [hj_eq, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add]⟩
    have hdjf1 := hdj_f ρ₁ hvp.valid₁ hlen0 hsz1 d₁f
    have hdjf2 := hdj_f ρ₂ hvp.valid₂ hsz0_2 hsz1_2 d₂f
    obtain ⟨fsw_f1, jf1, _, hdf1, hr_swf1⟩ := hskip_wp ρ₁ hfit0_1 mf₁ d₁f hdjf1 rfl
    have hjf1 : jf1 = j1 := by
      have hl := congrArg List.length (hdf1.trans hdrop1.symm)
      rw [List.length_drop, List.length_drop] at hl; omega
    subst jf1
    obtain ⟨fsw_f2, jf2, _, hdf2, hr_swf2⟩ := hskip_wp ρ₂ hfit0_2 mf₂ d₂f hdjf2 rfl
    have hjf2 : jf2 = j1 := by
      have hl := congrArg List.length (hdf2.trans hdrop1.symm)
      rw [List.length_drop, List.length_drop] at hl; omega
    subst jf2
    have hwp_f1 : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool]
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64, ()) mf₁
        (fun _ m' => ∃ d' : KissatDimacs,
          (bytes (ρ₁.base 0) cnfBytes ⋆ Eq (d'.At (ρ₁.base 1 + 2304#64)) ⋆ emp) m')
        (fun _ _ _ _ => False) := by
      refine zs_fullEnv_has_parse_header _ _ _ _ ⟨d₁f, cnfBytes, emp, rfl, hfit0_1,
        by rw [sep_emp]; exact sep_iff.mpr ⟨_, _, rfl, hdjf1, rfl, rfl⟩, ?_⟩
      cases parseHeader cnfBytes with
      | none => intro d' m' hm'; exact ⟨d', hm'⟩
      | some p => intro j m' _ _ _ _ hm'; exact ⟨_, hm'⟩
    have hwp_mf1 := full_moduleOk.ofModule.wp_mem zs_fnParseHeaderLit_mem
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_fnParseHeaderLit_mem), hwp_f1⟩
    obtain ⟨ff1, ⟨ok, ⟨⟩⟩, mf₁', hrf1, d₁', hmf1'_sep⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_fnParseHeaderLit_mem hwp_mf1
    have hscal_d : ∀ o (ho : o < 32), fullM6HdrDesc.isScalarByte (2304 + o) = true →
        d₁.toBytes[o]'(by rw [hd_len]; exact ho) = d₂.toBytes[o]'(by rw [hd_len]; exact ho) := by
      intro o ho hsc
      have h1 := hgd1 o ho; have h2 := hgd2 o ho
      have heq_m := hm.1.scalarBytes 1 (by decide) (2304 + o) (by omega) hsc
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add] at h1 h2
      rw [h1, h2] at heq_m
      have ha1 : ρ₁.base 1 + BitVec.ofNat 64 (2304 + o) =
          ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 o := by
        rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha2 : ρ₂.base 1 + BitVec.ofNat 64 (2304 + o) =
          ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 o := by
        rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add]
      change (d₁.toBytes.At _).get? _ = (d₂.toBytes.At _).get? _ at heq_m
      rw [ha1, ha2, get?_At_idx d₁.toBytes _ o (by omega) (by rw [hd_len]; decide),
        get?_At_idx d₂.toBytes _ o (by omega) (by rw [hd_len]; decide),
        List.getElem?_eq_getElem (by rw [hd_len]; exact ho),
        List.getElem?_eq_getElem (by rw [hd_len]; exact ho)] at heq_m
      exact Option.some.inj heq_m
    have hmf_rel := zs_ph_fake_memRel hvp hsz1 hlen0 hscal_d
    have hlock_ph := kissat_zsFnLockstepGood zs_fnParseHeaderLit_mem
      (sig := zsKmkSig [zsKInPtr, zsKInPtr, zsKHdr] [zsKScal]) (by decide)
    have hargs_ph : ZSTupValRel kissatZSCfg ρ₁ ρ₂ [zsKInPtr, zsKInPtr, zsKHdr] [i64, i64, i64]
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64, ())
        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64, ()) :=
      ⟨⟨by decide, 0, Nat.zero_le _, Nat.zero_le _, by simp, by simp⟩,
       ⟨by decide, cnfBytes.length, Nat.zero_le _, by omega, rfl, rfl⟩,
       ⟨by decide, 2304, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩, trivial⟩
    have hno_ub_ph : ∀ (ρ : Placement) (args : Tup Val [i64, i64, i64]) (m : Mem 64),
        ZSValidPlacement kissatZSCfg ρ →
        (∀ r < kissatZSCfg.numRegions, ρ₁.size r = ρ.size r) →
        ZSTupValRel kissatZSCfg ρ₁ ρ [zsKInPtr, zsKInPtr, zsKHdr] [i64, i64, i64]
          (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64, ()) args →
        ZSMemRel kissatZSCfg ρ₁ ρ mf₁ m →
        ∀ f, interpFn kissatModule f fnPh args m ≠ .ub := by
      intro ρ args m hVρ hszρ haρ hmρ f_ub
      rcases args with ⟨a0, a1, a2, ⟨⟩⟩; rcases haρ with ⟨ha0, ha1, ha2, _⟩
      have eq0 : a0 = ρ.base 0 := by
        rcases ha0 with ⟨_, o, _, _, h0, rfl⟩
        have ho : o = 0 := by
          have hn := congrArg BitVec.toNat h0
          rw [hvp.valid₁.add_ofNat_toNat (by decide) (by omega)] at hn; omega
        subst ho; exact BitVec.add_zero _
      have eq1 : a1 = ρ.base 0 + BitVec.ofNat 64 cnfBytes.length := by
        rcases ha1 with ⟨_, o, _, _, h1, rfl⟩
        have ho : o = cnfBytes.length := by
          have hn := congrArg BitVec.toNat h1
          rw [hvp.valid₁.add_ofNat_toNat (by decide) (by omega),
            hvp.valid₁.add_ofNat_toNat (by decide) (by omega)] at hn; omega
        subst ho; rfl
      have eq2 : a2 = ρ.base 1 + 2304#64 := (zs_kHdr_eq ha2).2
      subst eq0; subst eq1; subst eq2
      have hsz0ρ : cnfBytes.length = ρ.size 0 := hlen0.trans (hszρ 0 (by decide))
      have hsz1ρ : ρ.size 1 = 3456 := (hszρ 1 (by decide)).symm.trans hsz1
      have hinρ : ∀ i (hi : i < cnfBytes.length),
          m.get? (ρ.base 0 + BitVec.ofNat 64 i) = some (cnfBytes[i]'hi) := fun i hi => by
        rw [← hmρ.scalarBytes 0 (by decide) i (by omega) rfl]
        dsimp only [mf₁]
        rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
        have hnd : (d₁f.At (ρ₁.base 1 + 2304#64))[ρ₁.base 0 + BitVec.ofNat 64 i]? = none := by
          apply ExtHashMap.getElem?_eq_none; intro hmem
          obtain ⟨j, hj, hje⟩ := (mem_At_iff _ _ _).mp hmem; rw [hd_len] at hj
          exact hvp.valid₁.disjoint 0 (by decide) 1 (by decide) (by decide) _ ⟨i, by omega, rfl⟩
            ⟨2304 + j, by omega, by
              rw [hje, show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add]⟩
        rw [hnd, Option.none_or, ← ExtHashMap.get?_eq_getElem?,
          get?_At_idx cnfBytes _ i (by omega) (by omega), List.getElem?_eq_getElem hi]
      have hd_mapρ : ∀ o < 32, (m.get? (ρ.base 1 + 2304#64 + BitVec.ofNat 64 o)).isSome = true := by
        intro o ho
        rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add]
        refine (hmρ.mappedEq 1 (by decide) (2304 + o) (by omega)).mp ?_
        dsimp only [mf₁]
        rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
        have ha : ρ₁.base 1 + BitVec.ofNat 64 (2304 + o) =
            ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 o := by
          rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [ha, ← ExtHashMap.get?_eq_getElem?,
          get?_At_idx d₁f.toBytes _ o (by omega) (by rw [hd_len]; decide),
          List.getElem?_eq_getElem (by rw [hd_len]; exact ho), Option.some_or]; rfl
      obtain ⟨dρ, rρ, hdj0dρ, hdjρ, huρ, _⟩ := zs_split_dimacs_sub hVρ hsz0ρ hsz1ρ hinρ hd_mapρ
      have hfit0ρ : (ρ.base 0).toNat + cnfBytes.length < 2 ^ 64 := by
        have := hVρ.fits 0 (by decide); omega
      have hwpρ : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool]
          (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ.base 1 + 2304#64, ()) m
          (fun _ _ => True) (fun _ _ _ _ => False) := by
        refine zs_fullEnv_has_parse_header _ _ _ _ ⟨dρ, cnfBytes, Eq rρ, rfl, hfit0ρ,
          sep_iff.mpr ⟨_, _, huρ.symm, hdjρ, sep_iff.mpr ⟨_, _, rfl, hdj0dρ, rfl, rfl⟩, rfl⟩, ?_⟩
        cases parseHeader cnfBytes with
        | none => intro _ _ _; trivial
        | some p => rcases p with ⟨mv, nc, rest⟩; intro _ _ _ _ _ _ _; trivial
      exact zs_moduleOk_interpFn_not_ub full_moduleOk rfl zs_fnParseHeaderLit_mem hwpρ f_ub
    obtain ⟨⟨ok₂, ⟨⟩⟩, mf₂', hrf2, ⟨⟨hok_eq, _⟩, _⟩, hmf'_rel⟩ :=
      hlock_ph.to_validPair_mid (by decide) rfl (by t_kernel_rfl) zs_kissat_shOk
        (by intro k hk; dsimp only [zsKmkSig] at hk; simp at hk; rcases hk with rfl | rfl | rfl <;>
          trivial)
        (by intro k hk; dsimp only [zsKmkSig] at hk; simp at hk; rcases hk with rfl | rfl | rfl <;>
          trivial)
        (by intro k hk; dsimp only [zsKmkSig] at hk; simp at hk; rcases hk with rfl | rfl | rfl <;>
          rfl)
        (by intro k hk; dsimp only [zsKmkSig] at hk; simp at hk; rcases hk with rfl; rfl)
        hvp hargs_ph hmf_rel hrf1
        (fun ρ args m hV hsz ha hm_m => hno_ub_ph ρ args m hV hsz ha hm_m ff1)
    subst hok_eq
    obtain ⟨f_s1, hrs1⟩ := zs_ph_cur_overwrite hfit0_1 hlt hch hdj0d1 hdjf1 hr_swf1 hsw1 hrf1
    obtain ⟨f_s2, hrs2⟩ := zs_ph_cur_overwrite hfit0_2 hlt hch hdj0d2 hdjf2 hr_swf2 hsw2 hrf2
    obtain ⟨hdj1', hfr1⟩ := interpFn_frame (M := kissatModule) (F := r₁) hdj1 hrs1
    obtain ⟨hdj2', hfr2⟩ := interpFn_frame (M := kissatModule) (F := r₂) hdj2 hrs2
    rw [← hu1] at hfr1; rw [← hu2] at hfr2
    have hmf1'_eq : mf₁' = (cnfBytes.At (ρ₁.base 0)).union (d₁'.At (ρ₁.base 1 + 2304#64)) := by
      rcases sep_iff.mp (by rw [sep_emp] at hmf1'_sep; exact hmf1'_sep) with ⟨a, b, hu, _, ha, hb⟩
      dsimp only [bytes] at ha; subst ha; subst hb; exact hu.symm
    exact ⟨f_s1, f_s2, ok, mf₁'.union r₁, mf₂'.union r₂, hfr1, hfr2,
      zs_ph_recombine_optRel hvp hsz1 hlen0 hm hdj1 hdj2 hu1 hu2 hdj1' hdj2' hmf1'_eq hmf'_rel⟩
  · obtain ⟨f_s1, hrs1⟩ := zs_ph_early_fail hfit0_1 hj1 hp_ok hdj0d1 hsw1
    obtain ⟨f_s2, hrs2⟩ := zs_ph_early_fail hfit0_2 hj1 hp_ok hdj0d2 hsw2
    obtain ⟨_, hfr1⟩ := interpFn_frame (M := kissatModule) (F := r₁) hdj1 hrs1
    obtain ⟨_, hfr2⟩ := interpFn_frame (M := kissatModule) (F := r₂) hdj2 hrs2
    rw [← hu1] at hfr1; rw [← hu2] at hfr2
    exact ⟨f_s1, f_s2, false, m₁, m₂, hfr1, hfr2, hm⟩

#assert_std3 zs_kissat_to_cecLinkedMod
#assert_std3 zs_runEnv_of_interpFn
#assert_std3 zsCecKittenDimacs
#assert_std3 zs_fnInitWsLit_mem
#assert_std3 zs_fnInitStateLit_mem
#assert_std3 zs_fnInitStateImplLit_mem
#assert_std3 zs_fnParseHeaderLit_mem
#assert_std3 zs_cec_init_ws_512k_ne_zero
#assert_std3 ZSKissatOptRel
#assert_std3 zs_kissat_parse_header_step_opt

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatPh
