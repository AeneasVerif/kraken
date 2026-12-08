/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Full
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
public import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Program
public import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Spec
public import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Proofs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed SoftFloat & Full `38/38` `rtC0FullMod` Runtime Certificate (`Runtime/SoftFloat/Cert.lean`)

Assembles:
1. Standalone closed `ModuleOk softFloatEnv softFloatMod` (`27` pure-C0 IEEE-754 binary64
   functions, `0` externs, `exits = ["lcnf_panic"]`, `<= std3`).
2. Composed `38/38` `rtC0FullMod` (`80` core runtime fns + `27` SoftFloat fns = `107` functions,
   `0` externs, `exits = ["lcnf_panic"]`), closing `rtC0CoreMod` from `35/38` to `38/38`
   `Lower.rtCalls` with `ModuleOk rtC0FullEnv rtC0FullMod` (`<= std3`, zero edits to `rtC0CoreMod`
   or `LeanQbe/Claims/*`).
3. Concrete `Mem 64` non-vacuity witness (`nv_softFloat_nonvacuous`, `XPost := False`) and
   `#assert_std3` axiom hygiene guards.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.SoftFloat

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

/-! ## 1. Standalone Closed `softFloatMod` Certificate (`27` fns, `0` externs, `lcnf_panic`) -/

@[expose] public def softFloatEnv : Env := Env.ofTable softFloatSpecs

public theorem softFloatSpecs_sigs :
    softFloatSpecs.map SpecEntry.sig = softFloatMod.fns.map Fn.sig := rfl

public theorem softFloatSegCert : SegCert [] softFloatMod.fns softFloatSpecs := by
  intro Γ _ hOwn
  have hShr := has_sf_shr_sticky hOwn
  have hRp := has_sf_round_pack hOwn
  have hAdd := has_sf_add hOwn
  have hSub := has_sf_sub hOwn
  have hMul := has_sf_mul hOwn
  have hDivEx := has_sf_div_u64_exact hOwn
  have hDiv := has_sf_div hOwn
  have hSqrt := has_sf_sqrt hOwn
  have hBeq := has_sf_beq hOwn
  have hLt := has_sf_lt hOwn
  have hLe := has_sf_le hOwn
  have hMin := has_sf_fmin hOwn
  have hMax := has_sf_fmax hOwn
  have hFl := has_sf_floor hOwn
  have hCe := has_sf_ceil hOwn
  have hRd := has_sf_round hOwn
  have hToU := has_sf_to_u64 hOwn
  have hToI := has_sf_to_i64 hOwn
  have hOfU := has_sf_of_u64 hOwn
  have hMul64 := has_sf_mul192x64 hOwn
  have hMulNorm := has_sf_mul192_norm hOwn
  have hSciSm := has_sf_of_sci_small hOwn
  have hSciLg := has_sf_of_sci_large hOwn
  have hSciU := has_sf_of_sci_u64 hOwn
  simp only [TableImpl, softFloatMod, sfCore_fns, softFloatSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, sf_shr_sticky_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_round_pack_wp Γ hShr⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_add_wp Γ hShr hRp⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_sub_wp Γ hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_mul_wp Γ hRp⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_div_u64_exact_wp Γ hRp⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_div_wp Γ hDivEx⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_sqrt_wp Γ hRp⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_beq_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_lt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_le_wp Γ hLt⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_fmin_wp Γ hLt⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_fmax_wp Γ hLt⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_floor_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_ceil_wp Γ hFl⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_round_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_to_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_to_i64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_of_u64_wp Γ hShr hRp⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_mul192x64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_mul192_norm_wp Γ hMul64⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_of_sci_small_wp Γ hDivEx hRp⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_of_sci_large_wp Γ hMulNorm hRp⟩,
    ⟨⟨rfl, rfl, rfl⟩, sf_of_sci_u64_wp Γ hSciSm hSciLg⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_float_bin_wp Γ hAdd hSub hMul hDiv hBeq hLt hLe hMin hMax⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_float_un_wp Γ hSqrt hFl hCe hRd hToU hOfU hToI⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_float_of_sci_wp Γ hSciU⟩,
    trivial⟩

public theorem softFloatEnv_sat : softFloatEnv.Sat softFloatSpecs :=
  Env.Sat.ofTable_self softFloatSpecs_nodup

public theorem softFloatMod_tableImpl :
    TableImpl softFloatEnv softFloatMod.fns softFloatSpecs :=
  softFloatSegCert softFloatEnv (Env.Sat.nil softFloatEnv) softFloatEnv_sat

public theorem softFloatMod_moduleOk : ModuleOk softFloatEnv softFloatMod :=
  ModuleOk.ofCanonicalSigs softFloatMod_checkAcyclic softFloatMod_allFns_wf softFloatSpecs_sigs
    (fun Γ hOwn => softFloatSegCert Γ (Env.Sat.nil Γ) hOwn)

public theorem softFloatMod_fn_sound {fn : Fn} (hfn : fn ∈ softFloatMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : softFloatEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp softFloatEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic softFloatMod_checkAcyclic)
    softFloatMod_tableImpl fn hfn xs m Q X hspec

public theorem lcnf_float_bin_sound :
    ∀ xs m Q X, lcnfFloatBinSpec xs m Q X → Func.wp softFloatEnv lcnf_float_bin.body xs m Q X :=
  fun xs m Q X hs =>
    softFloatMod_fn_sound (List.mem_of_getElem? (i := 24) rfl)
      (has_lcnf_float_bin softFloatEnv_sat xs m Q X hs)

public theorem lcnf_float_un_sound :
    ∀ xs m Q X, lcnfFloatUnSpec xs m Q X → Func.wp softFloatEnv lcnf_float_un.body xs m Q X :=
  fun xs m Q X hs =>
    softFloatMod_fn_sound (List.mem_of_getElem? (i := 25) rfl)
      (has_lcnf_float_un softFloatEnv_sat xs m Q X hs)

public theorem lcnf_float_of_sci_sound :
    ∀ xs m Q X, lcnfFloatOfSciSpec xs m Q X →
      Func.wp softFloatEnv lcnf_float_of_sci.body xs m Q X :=
  fun xs m Q X hs =>
    softFloatMod_fn_sound (List.mem_of_getElem? (i := 26) rfl)
      (has_lcnf_float_of_sci softFloatEnv_sat xs m Q X hs)

/-! ## 2. Full `38/38` `rtC0FullMod` Runtime Composition (`rtC0CoreMod ++ softFloatMod`) -/

/-- All `107` pure-C0 runtime functions (`80` core runtime + `27` SoftFloat). -/
@[expose] public def rtC0FullFns : List Fn :=
  rtC0CoreMod.fns ++ softFloatMod.fns

/-- Closed `38/38` pure-C0 `LeanLCNF` runtime module (`107` functions, `0` externs,
`exits = ["lcnf_panic"]`), covering every entry of `Lower.rtCalls` including
`lcnf_float_bin`, `lcnf_float_un`, and `lcnf_float_of_sci`. -/
@[expose] public def rtC0FullMod : Module :=
  { fns := rtC0FullFns, externs := [], exits := rtC0CoreMod.exits }

/-- Link lowered `LeanLCNF` program functions (`tfs`) with the full `38/38` pure-C0 runtime
(`rtC0FullMod`), producing `0` externs even for float-using programs. -/
@[expose] public def linkLcnfWithRtC0Full (tfs : List Frontend.C0.TFlatFn) : Module :=
  { fns := rtC0FullFns ++ Frontend.C0.tflatFnsToFns tfs
    externs := []
    exits := rtExitSyms }

/-- Canonical `107`-row specification table for `rtC0FullMod`. -/
@[expose] public def rtC0FullSpecs : List SpecEntry :=
  rtC0CoreSpecEntries ++ softFloatSpecs

/-- Canonical `107`-row specification environment for `rtC0FullMod`. -/
@[expose] public def rtC0FullEnv : Env := Env.ofTable rtC0FullSpecs

/-- `Lower.rtCalls` symbols implemented by `rtC0FullMod` (all `38/38`). -/
@[expose] public def rtC0FullImplementedCalls : List Sym :=
  (rtCalls.map (·.1)).filter fun s => (rtC0FullFns.map Fn.name).contains s

/-- Remaining `Lower.rtCalls` symbols missing from `rtC0FullMod` (`[]`). -/
@[expose] public def rtC0FullMissingCalls : List Sym :=
  (rtCalls.map (·.1)).filter fun s => !(rtC0FullFns.map Fn.name).contains s

public theorem rtC0FullFns_length : rtC0FullFns.length = 107 := by decide

public theorem rtC0FullMod_externs_nil : rtC0FullMod.externs = [] := rfl

public theorem rtC0FullMod_checkAcyclic : rtC0FullMod.checkAcyclic = true := by
  t_kernel_rfl

public theorem rtC0FullMod_allFns_wf : AllFns Fn.Wf rtC0FullMod.fns :=
  AllFns.append rtC0CoreMod_allFns_wf softFloatMod_allFns_wf

public theorem rtC0FullSpecs_sigs :
    rtC0FullSpecs.map SpecEntry.sig = rtC0FullMod.fns.map Fn.sig := by
  simp only [rtC0FullSpecs, rtC0FullMod, rtC0FullFns, List.map_append,
    rtC0CoreSpecEntries_sigs, softFloatSpecs_sigs]

public theorem rtC0FullSpecs_nodup : (rtC0FullSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclic rtC0FullMod_checkAcyclic (names_eq_of_sigs_eq rtC0FullSpecs_sigs)

public theorem rtC0FullEnv_sat : rtC0FullEnv.Sat rtC0FullSpecs :=
  Env.Sat.ofTable_self rtC0FullSpecs_nodup

/-- `Γ`-parametric segment certificate for all `107` functions of `rtC0FullMod`. -/
public theorem rtC0Full_cert : SegCert [] rtC0FullMod.fns rtC0FullSpecs := by
  intro Γ _ hSat
  have tCore := rtC0Core_cert Γ hSat.left
  have tSf := softFloatSegCert Γ (Env.Sat.nil Γ) hSat.right
  simpa only [rtC0FullMod, rtC0FullFns, rtC0FullSpecs] using
    TableImpl.append_sigs tCore rtC0CoreSpecEntries_sigs tSf

/-- Whole-module soundness certificate (`107` functions, `0` externs, `38/38` `rtCalls`,
`<= std3`) for `rtC0FullMod` under `rtC0FullEnv`. -/
public theorem rtC0FullMod_moduleOk : ModuleOk rtC0FullEnv rtC0FullMod :=
  ModuleOk.ofCanonicalSigs rtC0FullMod_checkAcyclic rtC0FullMod_allFns_wf rtC0FullSpecs_sigs
    (fun Γ hOwn => rtC0Full_cert Γ (Env.Sat.nil Γ) hOwn)

public theorem rtC0FullMod_fn_sound {fn : Fn} (hfn : fn ∈ rtC0FullMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : rtC0FullEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp rtC0FullEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic rtC0FullMod_checkAcyclic)
    (rtC0Full_cert rtC0FullEnv (Env.Sat.nil rtC0FullEnv) rtC0FullEnv_sat) fn hfn xs m Q X hspec

/-- `rtC0FullMod` closes `rtC0CoreMod` from `35/38` to `38/38` `Lower.rtCalls`, with exact
signature match for every single runtime call. -/
public theorem rtC0FullMod_rtCalls_all_38 :
    rtCalls.length = 38 ∧
    rtC0FullImplementedCalls.length = 38 ∧
    rtC0FullMissingCalls = [] ∧
    (∀ entry ∈ rtCalls, entry ∈ rtC0FullMod.fns.map Fn.sig) := by
  decide

/-! ## 3. Concrete `Mem 64` Non-Vacuity Witness (`XPost := False`) -/

/-- Non-vacuity witness under `rtC0FullEnv` (`XPost := False`): parses `1.5` (`15e-1`) via
`lcnf_float_of_sci`, adds `2.5` via `lcnf_float_bin`, and takes `sqrt(4.0) = 2.0` via
`lcnf_float_un` on an empty concrete `Mem 64`. -/
public theorem nv_softFloat_nonvacuous :
    let m0 : Mem 64 := ∅
    Func.wp rtC0FullEnv lcnf_float_of_sci.body
      (0#64, 31#64, 1#64, 3#64, ()) m0
      (fun r1 m1 => r1 = (0x3FF8000000000000#64, ()) ∧ m1 = m0 ∧
        Func.wp rtC0FullEnv lcnf_float_bin.body
          (0#64, 0#64, r1.1, 0x4004000000000000#64, ()) m1
          (fun r2 m2 => r2 = (0x4010000000000000#64, ()) ∧ m2 = m0 ∧
            Func.wp rtC0FullEnv lcnf_float_un.body
              (0#64, 2#64, r2.1, ()) m2
              (fun r3 m3 => r3 = (0x4000000000000000#64, ()) ∧ m3 = m0)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  have hSfSat : rtC0FullEnv.Sat softFloatSpecs := rtC0FullEnv_sat.right
  refine rtC0FullMod_fn_sound
    (fn := lcnf_float_of_sci)
    (List.mem_append_right _ (List.mem_of_getElem? (i := 26) rfl))
    (has_lcnf_float_of_sci hSfSat _ _ _ _ ?_)
  refine ⟨Prod.ext (by decide) rfl, rfl, ?_⟩
  refine rtC0FullMod_fn_sound
    (fn := lcnf_float_bin)
    (List.mem_append_right _ (List.mem_of_getElem? (i := 24) rfl))
    (has_lcnf_float_bin hSfSat _ _ _ _ ?_)
  refine ⟨Prod.ext (by decide) rfl, rfl, ?_⟩
  refine rtC0FullMod_fn_sound
    (fn := lcnf_float_un)
    (List.mem_append_right _ (List.mem_of_getElem? (i := 25) rfl))
    (has_lcnf_float_un hSfSat _ _ _ _ ?_)
  exact ⟨Prod.ext (by decide) rfl, rfl⟩

/-! ## 4. `<= std3` Axiom Hygiene Guards -/

#assert_std3 softFloatSegCert
#assert_std3 softFloatMod_moduleOk
#assert_std3 lcnf_float_bin_sound
#assert_std3 lcnf_float_un_sound
#assert_std3 lcnf_float_of_sci_sound
#assert_std3 rtC0Full_cert
#assert_std3 rtC0FullMod_moduleOk
#assert_std3 rtC0FullMod_rtCalls_all_38
#assert_std3 nv_softFloat_nonvacuous

end LeanQbe.T.LeanLCNF.Runtime.SoftFloat
