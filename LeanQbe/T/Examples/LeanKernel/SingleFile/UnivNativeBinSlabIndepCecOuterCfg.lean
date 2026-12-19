/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuelInv
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# 5-Region Zero-Slack CEC Run-Phase Config & Certificates
(`SingleFile/UnivNativeBinSlabIndepCecOuterCfg`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
- Keeps `sub_work = [sub_work .. work_end)` as ONE contiguous Region `4` (`struct? 4` of size
  `3456` with `.tailPtr 4 3456 qbe3MaxBytes` for Kitten/Kissat arena pointers in `[3456 .. size
  4)`),
  so ALL `27` CEC core run fns + `7` Bitblast fns + `14` Kitten fns pass `t_kernel_rfl` together in
  a single `5`-region (`4`-region for `.noKissat`) config where `R4` is contiguous on every `ρm`!
- Certifies `zsFnNoHdrI64 2` for all `48` checked functions (`0` `i64` stores to `CecCtx`!).
- Provides `zsCecTo6 : Placement → Placement` splitting `R4` at `3456` with `hcarve` by definition
  for bridging into `zs_cec_kissat_init_ws_512k_reloc` & `zs_cec_kissat_solve_bytes_reloc`.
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
    throwError "UnivNativeBinSlabIndepCecOuterCfg leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecOuterCfg

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuelInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg

public section

/-! ## 1. 5-Region Contiguous-`sub_work` Config & Signatures -/

@[expose] def zsCecOuterShiftTail (c : ZSCellKind) : ZSCellKind :=
  match c with
  | .scal => .scal
  | .ptr 0 b => .ptr 3 b
  | .ptr 2 _ => .tailPtr 4 3456 qbe3MaxBytes
  | .optPtr 2 => .optPtr 4
  | other => other

@[expose] def zsCecOuterShiftOpt (c : ZSCellKind) : ZSCellKind :=
  match c with
  | .scal => .scal
  | .ptr 0 _ | .optPtr 0 | .optPtrOff 0 => .optPtrOff 3
  | .ptr 2 _ | .optPtr 2 | .optPtrOff 2 => .optPtrOff 4
  | other => other

@[expose] def zsCecOuterR4Desc (opt : Bool) : ZSStructDesc :=
  { size := fullM6HdrDesc.size
    ptrCells := zsMapTrie (if opt then zsCecOuterShiftOpt else zsCecOuterShiftTail)
      fullM6HdrDesc.ptrCells
    fieldRanges := [] }

@[expose] def zsCecOuterCtxDesc (mode : ZSCecMode) (withHints : Bool) : ZSStructDesc :=
  let hCell : ZSCellKind := if withHints then .ptr 1 true else .scal
  let endCell : ZSCellKind := match mode with | .noKissat => .ptr 3 true | _ => .ptr 4 true
  let subCell : ZSCellKind := match mode with | .noKissat => .ptr 3 true | _ => .hdrPtr 4 0
  let khCell : ZSCellKind := match mode with | .withKitten => .hdrPtr 4 2304 | _ => .scal
  let t0 := (((((((Trie.empty
    |>.insert 0 (.ptr 2 true))
    |>.insert 1 endCell)
    |>.insert 2 (.ptr 0 true))
    |>.insert 3 (.ptr 0 true))
    |>.insert 4 (.ptr 0 true))
    |>.insert 5 hCell)
    |>.insert 6 hCell)
    |>.insert 7 hCell
  let t1 := ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17] : List Nat).foldl
    (fun t q => t.insert q (.ptr 3 true)) t0
  let t2 := (t1.insert 18 subCell).insert 19 khCell
  let frs : List ZSFieldRange :=
    [ { off := 220, width := 3, lo := 0, hi := 16777215 }
    , { off := 221, width := 3, lo := 0, hi := 16777215 } ] ++
    (if !withHints then
       [ { off := 40, width := 8, lo := 0, hi := 0 }
       , { off := 48, width := 8, lo := 0, hi := 0 }
       , { off := 56, width := 8, lo := 0, hi := 0 } ]
     else []) ++
    (match mode with | .withKitten => [] | _ => [{ off := 224, width := 4, lo := 0, hi := 0 }])
  { size := 240, ptrCells := t2, fieldRanges := frs }

@[expose] def zsCecOuterCfg (mode : ZSCecMode) (withHints : Bool) : ZSCfg :=
  match mode with
  | .noKissat => zsCecRunCfg .noKissat withHints
  | .kissatOnly =>
    { regions :=
        [ { align8 := false, struct? := none }
        , { align8 := false, struct? := none }
        , { align8 := true, struct? := some (zsCecOuterCtxDesc .kissatOnly withHints) }
        , { align8 := true, struct? := none }
        , { align8 := true, struct? := some (zsCecOuterR4Desc true) } ] }
  | .withKitten =>
    { regions :=
        [ { align8 := false, struct? := none }
        , { align8 := false, struct? := none }
        , { align8 := true, struct? := some (zsCecOuterCtxDesc .withKitten withHints) }
        , { align8 := true, struct? := none }
        , { align8 := true, struct? := some (zsCecOuterR4Desc false) } ] }

@[expose] def zsCecOuterSigs (withHints : Bool) : ZSSigTable :=
  let kd := ZSRKind.ptr 4 (.tail 3456 (qbe3MaxBytes * 2))
  let initOnly : List Sym :=
    ["cec_compute_layout", "cec_init_tables", "cec_parse_gates",
     "cec_parse_outs", "cec_parse_problem"]
  ((zsCecSigs withHints).filter fun p => p.1 ∉ initOnly).map fun (nm, sig) =>
    (nm, { argKinds := sig.argKinds.map fun k => match k with | .ptr 5 _ => kd | _ => k
           retKinds := sig.retKinds.map fun k => match k with | .ptr 5 _ => kd | _ => k })

@[expose] def zsCecOuterSigsFor (mode : ZSCecMode) (wh : Bool) : ZSSigTable :=
  match mode with
  | .withKitten => zsCecOuterSigs wh
  | .noKissat | .kissatOnly =>
      (zsCecOuterSigs wh).filter fun p => p.1 ∉ (Kitten.fns.drop 1).map Fn.name

/-- Splits a 5-region outer placement `ρ` (`R4` of size `≥ 3456`) into a 6-region placement
satisfying `(zsCecTo6 ρ).base 5 = (zsCecTo6 ρ).base 4 + 3456#64` by definition! -/
@[expose] def zsCecTo6 (ρ : Placement) : Placement where
  base r := if r == 5 then ρ.base 4 + 3456#64 else ρ.base r
  size r := if r == 4 then 3456 else if r == 5 then ρ.size 4 - 3456 else ρ.size r

/-! ## 2. Sharded `t_kernel_rfl` Certificates (`5`-Region Reloc + `zsNoHdrI64Flat 2`) -/

theorem zs_cec_outer_bb7_checked (mode : ZSCecMode) (wh : Bool) :
    zsFnsRelocChecked (zsCecOuterCfg mode wh) (zsCecOuterSigsFor mode wh) zsCecHints zsCecBb7Fns =
      true := by
  cases mode <;> cases wh <;> t_kernel_rfl

theorem zs_cec_outer_kitten14_checked (wh : Bool) :
    zsFnsRelocChecked (zsCecOuterCfg .withKitten wh) (zsCecOuterSigs wh) zsCecHints Kitten.fns =
      true := by
  cases wh <;> t_kernel_rfl

theorem zs_cec_outer_run_core_checked (mode : ZSCecMode) (wh : Bool) :
    zsFnsRelocChecked (zsCecOuterCfg mode wh) (zsCecOuterSigsFor mode wh) zsCecHints zsCecRunCoreFns
      =
      true := by
  cases mode <;> cases wh <;> t_kernel_rfl

theorem zs_cec_outer_noHdr2_checked (wh : Bool) :
    ((zsCecRunCoreFns ++ zsCecBb7Fns ++ Kitten.fns).all fun fn =>
      (zsSigTableLookup (zsCecOuterSigs wh) fn.name).all fun sig =>
        zsFnNoHdrI64 2 sig fn) = true := by
  cases wh <;> t_kernel_rfl

theorem zs_cec_outer_fieldRangesScalar (mode : ZSCecMode) (wh : Bool) :
    (zsCecOuterCfg mode wh).fieldRangesScalar = true := by
  cases mode <;> cases wh <;> t_kernel_rfl

theorem zs_cec_outer_cfgNoHdr (mode : ZSCecMode) (wh : Bool) :
    ∀ r < (zsCecOuterCfg mode wh).numRegions, ∀ sd, (zsCecOuterCfg mode wh).struct? r = some sd →
      ∀ q, zsIsHdrOf 2 (.ofCellKind (sd.slotKind q)) = false := by
  have hall : ∀ (m : ZSCecMode) (w : Bool),
      ((List.range (zsCecOuterCfg m w).numRegions).all fun r =>
        match (zsCecOuterCfg m w).struct? r with
        | none => true
        | some sd => (List.range (sd.size / 8)).all fun q =>
            !zsIsHdrOf 2 (.ofCellKind (sd.slotKind q))) = true := by
    intro m w; cases m <;> cases w <;> t_kernel_rfl
  intro r hr sd hsd q
  by_cases hq : 8 * q + 8 ≤ sd.size
  · have h1 := List.all_eq_true.mp (hall mode wh) r (List.mem_range.mpr hr)
    rw [hsd] at h1
    have h2 := List.all_eq_true.mp h1 q (List.mem_range.mpr (by omega))
    simpa [Bool.not_eq_true'] using h2
  · unfold ZSStructDesc.slotKind; simp [hq, ZSRKind.ofCellKind, zsIsHdrOf]

theorem zs_cec_outer_sigsNoRet (wh : Bool) :
    ∀ f sig, sig ∈ zsSigTableLookup (zsCecOuterSigs wh) f →
      ∀ k ∈ sig.retKinds, zsIsHdrOf 2 k = false := by
  have hall : ((zsCecOuterSigs wh).all fun e => e.2.retKinds.all fun k => !zsIsHdrOf 2 k) = true :=
      by
    cases wh <;> t_kernel_rfl
  intro f sig hmem k hk
  unfold zsSigTableLookup at hmem
  simp only [List.mem_filterMap] at hmem
  rcases hmem with ⟨e, he, hflt⟩
  split at hflt
  · cases hflt
    have h1 := List.all_eq_true.mp hall e he
    have h2 := List.all_eq_true.mp h1 k hk
    simpa [Bool.not_eq_true'] using h2
  · cases hflt

theorem zs_cec_outer_sigsFor_sub (mode : ZSCecMode) (wh : Bool) (f : Sym) (sig : ZSSig)
    (h : sig ∈ zsSigTableLookup (zsCecOuterSigsFor mode wh) f) :
    sig ∈ zsSigTableLookup (zsCecOuterSigs wh) f := by
  cases mode with
  | withKitten => exact h
  | noKissat | kissatOnly =>
    unfold zsSigTableLookup zsCecOuterSigsFor at h
    unfold zsSigTableLookup
    simp only [List.mem_filterMap, List.mem_filter] at h ⊢
    rcases h with ⟨e, ⟨he, _⟩, hflt⟩
    exact ⟨e, he, hflt⟩

theorem zs_cec_outer_sigsForNoRet (mode : ZSCecMode) (wh : Bool) :
    ∀ f sig, sig ∈ zsSigTableLookup (zsCecOuterSigsFor mode wh) f →
      ∀ k ∈ sig.retKinds, zsIsHdrOf 2 k = false :=
  fun f sig h => zs_cec_outer_sigsNoRet wh f sig (zs_cec_outer_sigsFor_sub mode wh f sig h)

theorem zs_cec_outer_hintsNoHdr (nm : Sym) :
    ∀ hid ks, (zsCecHints nm).find? hid = some ks → ∀ k ∈ ks, zsIsHdrOf 2 k = false := by
  intro hid ks hfd k hk
  unfold zsCecHints at hfd
  split at hfd
  · rw [Trie.find?_insert] at hfd
    split at hfd
    · cases hfd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> rfl
    · cases hfd
  · rw [Trie.find?_insert] at hfd
    split at hfd
    · cases hfd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk; rfl
    · cases hfd
  · rw [Trie.find?_insert] at hfd
    split at hfd
    · cases hfd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> rfl
    · cases hfd
  · cases hfd

theorem zs_cec_outer_shMem (mode : ZSCecMode) (wh : Bool) :
    ∀ r < (zsCecOuterCfg mode wh).numRegions, ∀ sd, (zsCecOuterCfg mode wh).struct? r = some sd →
      ∀ q hh r', sd.slotKind q = .shiftedBase r' hh → hh < 2 ^ 40 := by
  have hall : ∀ (m : ZSCecMode) (w : Bool),
      ((List.range (zsCecOuterCfg m w).numRegions).all fun r =>
        match (zsCecOuterCfg m w).struct? r with
        | none => true
        | some sd => (List.range (sd.size / 8)).all fun q =>
            match sd.slotKind q with
            | .shiftedBase _ hh => decide (hh < 2 ^ 40)
            | _ => true) = true := by
    intro m w; cases m <;> cases w <;> t_kernel_rfl
  intro r hr sd hsd q hh r' hsk
  by_cases hq : 8 * q + 8 ≤ sd.size
  · have h1 := List.all_eq_true.mp (hall mode wh) r (List.mem_range.mpr hr)
    rw [hsd] at h1
    have h2 := List.all_eq_true.mp h1 q (List.mem_range.mpr (by omega))
    rw [hsk] at h2; exact of_decide_eq_true h2
  · unfold ZSStructDesc.slotKind at hsk; simp [hq] at hsk

end

#assert_std3 zsCecOuterShiftTail
#assert_std3 zsCecOuterShiftOpt
#assert_std3 zsCecOuterR4Desc
#assert_std3 zsCecOuterCtxDesc
#assert_std3 zsCecOuterCfg
#assert_std3 zsCecOuterSigs
#assert_std3 zsCecOuterSigsFor
#assert_std3 zsCecTo6
#assert_std3 zs_cec_outer_bb7_checked
#assert_std3 zs_cec_outer_kitten14_checked
#assert_std3 zs_cec_outer_run_core_checked
#assert_std3 zs_cec_outer_noHdr2_checked
#assert_std3 zs_cec_outer_fieldRangesScalar
#assert_std3 zs_cec_outer_cfgNoHdr
#assert_std3 zs_cec_outer_sigsNoRet
#assert_std3 zs_cec_outer_sigsFor_sub
#assert_std3 zs_cec_outer_sigsForNoRet
#assert_std3 zs_cec_outer_hintsNoHdr
#assert_std3 zs_cec_outer_shMem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecOuterCfg
