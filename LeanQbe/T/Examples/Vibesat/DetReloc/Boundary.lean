/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryMem
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_parse_header
import LeanQbe.T.Examples.Kissat.Proofs.Full
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes

/-!
# Vibesat Full `vibesat_solve_bytes` Boundary Relocation (`Vibesat.DetReloc.Boundary`)

Combines `same_placement_wasm_scalar_eq`, `BoundaryStep`, `parseHeader_cur_lockstep`,
`kissat_fnRelocLockstep`, `memRel_vibesat_unproject`, and `vibesat_solve_bytes_wasm_reloc_canon`
to establish `vibesat_solve_bytes_reloc`: full 5-region relocatable determinism for top-level
`vibesat_solve_bytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full

private theorem bytes_work_uniq_of_sep {inPtr workPtr : BitVec 64} {cnfBytes wA wB : List UInt8}
    {m : Mem 64} (hfit : workPtr.toNat + wA.length < 2 ^ 64) (hlen : wA.length = wB.length)
    (hA : (bytes inPtr cnfBytes ⋆ bytes workPtr wA) m)
    (hB : (bytes inPtr cnfBytes ⋆ bytes workPtr wB) m) : wA = wB := by
  have hget : ∀ {w : List UInt8}, workPtr.toNat + w.length < 2 ^ 64 →
      (bytes inPtr cnfBytes ⋆ bytes workPtr w) m →
      ∀ off, off < w.length → m.get? (workPtr + BitVec.ofNat 64 off) = w[off]? := by
    intro w hwfit hsep off hoff
    rcases sep_iff.mp hsep with ⟨m1, m2, rfl, _, rfl, rfl⟩
    rw [Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      get?_At_idx w workPtr off (by omega) (by omega), List.getElem?_eq_getElem hoff]; rfl
  apply List.ext_getElem?; intro off
  by_cases hoff : off < wA.length
  · rw [← hget hfit hA off hoff, hget (hlen ▸ hfit) hB off (hlen ▸ hoff)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## 2. Shared Non-Carved Wasm Helper & `parseHeader = none` Scalar Step -/

private theorem vibesat_solve_bytes_wasm_false_of_kissatScalar
    {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hv : validateModule wm = true) (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes w₁ w₂ : List UInt8}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length w₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ w₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length w₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ w₂.length)
    (hw3456 : 3456 ≤ w₁.length) (hfl0 : fuel ≠ 0#64) (hscal : kissatScalarBytesEq w₁ w₂) :
    let m₁ := (cnfBytes.At inPtr₁).union (w₁.At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union (w₂.At workPtr₂)
    let res₁ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 w₁.length,
        fuel, 0#64, ()) m₁
    let res₂ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 w₂.length,
        fuel, 0#64, ()) m₂
    res₁.1 = res₂.1 ∧
    ∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = w₁.length ∧ wOut₂.length = w₂.length ∧
      (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 ∧
      (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 ∧
      vibesatScalarBytesEq wOut₁ wOut₂ ∧
      (res₁.1.1 = 10#64 →
        extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂) := by
  intro m₁ m₂ res₁ res₂
  have hw_len := hscal.1
  have hsh : VibesatCarveShape false w₁.length := ⟨hw3456, fun h => Bool.noConfusion h⟩
  let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length w₁.length
  let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length w₂.length
  let wC₁ := canonWorkInit ρ₁ w₁
  let wC₂ := canonWorkInit ρ₂ w₂
  have mk_canon_inv : ∀ (inPtr workPtr : BitVec 64) {w : List UInt8}
      (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length w.length)
      (hdj : DisjointBytes inPtr cnfBytes.length workPtr w.length)
      (hw3 : 3456 ≤ w.length),
      let wC := canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length w.length) w
      WasmMemInv false 0#64 0#64 0#64 0#64
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes w.length ⋆ emp) hm)
        ((cnfBytes.At inPtr).union (wC.At workPtr)) := by
    intro inPtr workPtr w hbuf hdj hw3 wC
    have hwc_l : wC.length = w.length := canonWorkInit_length _ _
    have hinv := vibesat_wasmMemInv_of_prefix (inPtr := inPtr) (workPtr := workPtr)
      (cnfBytes := cnfBytes) (wInit := w) (wPre := wC) (ka := w.length) hbuf hdj hw3
      (Nat.le_refl _) hwc_l (fun hc => False.elim ((Nat.lt_irrefl _) hc))
    simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, List.drop_length,
      List.append_nil] at hinv
    exact hinv
  have hinv₁ := mk_canon_inv inPtr₁ workPtr₁ hbuf₁ hdj₁ hw3456
  have hinv₂ := mk_canon_inv inPtr₂ workPtr₂ hbuf₂ hdj₂ (hw_len ▸ hw3456)
  have hs1 := same_placement_wasm_scalar_eq (carve := false) hv hsub hacyc hext hexits hwf hnm
    hmem hty hfEntry hnd hops_g hbuf₁ hdj₁ hsh hfl0 (by simpa using hinv₁)
  have hs2 := same_placement_wasm_scalar_eq (carve := false) hv hsub hacyc hext hexits hwf hnm
    hmem hty hfEntry hnd hops_g hbuf₂ hdj₂ (hw_len ▸ hsh) hfl0 (by simpa using hinv₂)
  simp only [↓reduceIte, Bool.false_eq_true, List.take_length, List.drop_length,
    List.append_nil] at hs1 hs2
  have hrel0_raw := memRel_canonWorkInit hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456 hscal
  have hrel0 : MemRel kissatRelocCfg
      (vibesatPlacementOfBuffers false inPtr₁ workPtr₁ cnfBytes.length w₁.length)
      (vibesatPlacementOfBuffers false inPtr₂ workPtr₂ cnfBytes.length w₁.length)
      ((cnfBytes.At inPtr₁).union (wC₁.At workPtr₁))
      ((cnfBytes.At inPtr₂).union (wC₂.At workPtr₂)) :=
    memRel_kissat_lift_012 (p₁ := ρ₁) (p₂ := ρ₂)
      (fun r hr => match r with
        | 0 | 1 | 2 => rfl | n + 3 => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n)))
      (fun r hr => match r with
        | 0 | 1 | 2 => rfl | n + 3 => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n)))
      (fun r hr => match r with
        | 0 | 1 | 2 => rfl | n + 3 => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n)))
      (fun r hr => match r with
        | 0 | 1 => rfl
        | 2 => congrArg (· - 3456) hw_len.symm
        | n + 3 => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n))) hrel0_raw
  have hrel_v := memRel_vibesat_false_of_kissat hbuf₁ hdj₁ (hw_len ▸ hbuf₂) (hw_len ▸ hdj₂)
    hw3456 hrel0
  have hc_rel := vibesat_solve_bytes_wasm_reloc_canon (carve := false) (fuel := fuel) hv hsub hacyc
    hext hexits hwf hnm hmem hty hfEntry hnd hg_tbl_dom hg_disj_tbl hGuestChk hbuf₁ hdj₁
    (hw_len ▸ hbuf₂) (hw_len ▸ hdj₂) hsh hrel_v hinv₁ (by rw [hw_len]; exact hinv₂)
  simp only [↓reduceIte, Bool.false_eq_true] at hc_rel
  rcases hs1 with ⟨hr1, hm1_iw, wA1, wC1_o, hwA1_l, hwC1_l, hmA1, hmC1, hsc1⟩
  rcases hs2 with ⟨hr2, hm2_iw, wA2, wC2_o, hwA2_l, hwC2_l, hmA2, hmC2, hsc2⟩
  rcases hc_rel with ⟨hrc, _, wD1, wD2, hwD1_l, hwD2_l, hmD1, hmD2, hscD, hmodD⟩
  have hres_eq : res₁.1 = res₂.1 := by
    have h_wlen := congrArg (fun n => (detOutcome (vibesatLinkedMod topoMod)
      fnVibesatSolveBytesWasm (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
        BitVec.ofNat 64 n, fuel, 0#64, ()) ((cnfBytes.At inPtr₂).union (wC₂.At workPtr₂))).fst)
      hw_len
    exact hr1.trans (hrc.trans (h_wlen.trans hr2.symm))
  refine ⟨hres_eq, ?_⟩
  by_cases h10 : res₁.1.1 = 10#64
  · have hne1 : res₁.1.1 ≠ 0#64 := by rw [h10]; decide
    have hne2 : res₂.1.1 ≠ 0#64 := by rw [← congrArg Prod.fst hres_eq, h10]; decide
    have hiw1 := vibesat_solve_bytes_wasm_ne0_implies_init_ne0 hv hsub hacyc hext hexits hwf hnm
      hmem hty hfEntry hnd hops_g hbuf₁ hw3456 hfl0 hne1
    have hiw2 := vibesat_solve_bytes_wasm_ne0_implies_init_ne0 hv hsub hacyc hext hexits hwf hnm
      hmem hty hfEntry hnd hops_g hbuf₂ (hw_len ▸ hw3456) hfl0 hne2
    have hm1_eq := hm1_iw hiw1
    have hm2_eq := hm2_iw hiw2
    have h10_c : (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 w₁.length,
          fuel, 0#64, ())
        ((cnfBytes.At inPtr₁).union (wC₁.At workPtr₁))).1.1 = 10#64 := by
      rw [← congrArg Prod.fst hr1]; exact h10
    have hmD2' : (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wD2)
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 w₂.length,
            fuel, 0#64, ())
          ((cnfBytes.At inPtr₂).union (wC₂.At workPtr₂))).2 := by
      rw [← hw_len]; exact hmD2
    refine ⟨wD1, wD2, hwD1_l, hw_len ▸ hwD2_l,
      by rw [hm1_eq]; exact hmD1, by rw [hm2_eq]; exact hmD2',
      hscD, fun _ => hmodD h10_c⟩
  · have hwCD1 : wC1_o = wD1 :=
      bytes_work_uniq_of_sep (by rw [hwC1_l]; exact hbuf₁.work_fit) (hwC1_l.trans hwD1_l.symm)
        hmC1 hmD1
    have hwCD2 : wC2_o = wD2 :=
      bytes_work_uniq_of_sep (by rw [hwC2_l]; exact hbuf₂.work_fit)
        (hwC2_l.trans (hw_len ▸ hwD2_l).symm) hmC2 (by simpa only [hw_len] using hmD2)
    rw [hwCD1] at hsc1; rw [hwCD2] at hsc2
    have hsc12 : vibesatScalarBytesEq wA1 wA2 :=
      vibesatScalarBytesEq_trans hsc1
        (vibesatScalarBytesEq_trans hscD (vibesatScalarBytesEq_symm hsc2))
    exact ⟨wA1, wA2, hwA1_l, hwA2_l, hmA1, hmA2, hsc12, fun h => absurd h h10⟩

private theorem kissatDimacs_hdr_scalar_eq {d₁ d₂ : KissatDimacs} {off : Nat}
    (hd_eq : d₁.mv = d₂.mv ∧ d₁.nc = d₂.nc ∧ d₁.val = d₂.val)
    (hlo : 2304 ≤ off) (hhi : off < 2336) (hsc : isKissatScalarOff off = true) :
    d₁.toBytes[off - 2304]? = d₂.toBytes[off - 2304]? := by
  have hno2320 : ¬(2320 ≤ off ∧ off < 2328) := by
    intro ⟨h1, h2⟩
    have hq : (off - 2304) / 8 = 2 := by omega
    have hb : (2304 ≤ off && off < 3456) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [isKissatScalarOff, hb, ↓reduceIte, hq] at hsc
    exact Bool.noConfusion ((by decide : (!kissatHdrPtrSlots.contains 2) = false) ▸ hsc)
  rcases (show off < 2320 ∨ 2328 ≤ off by omega) with hlo' | hhi'
  · by_cases h8 : off < 2312
    · have hs := (KissatDimacs.slice_mv d₁).trans (congrArg (fun x : BitVec 64 =>
        Int.toBytes 8 x.toInt) hd_eq.1 |>.trans (KissatDimacs.slice_mv d₂).symm)
      have hgt := congrArg (fun xs : List UInt8 => xs[off - 2304]?) hs
      rwa [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at hgt
    · have hs := (KissatDimacs.slice_nc d₁).trans (congrArg (fun x : BitVec 64 =>
        Int.toBytes 8 x.toInt) hd_eq.2.1 |>.trans (KissatDimacs.slice_nc d₂).symm)
      have hgt := congrArg (fun xs : List UInt8 => xs[off - 2312]?) hs
      rwa [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_drop, List.getElem?_drop, show 8 + (off - 2312) = off - 2304 by omega] at hgt
  · have hs := (KissatDimacs.slice_val d₁).trans (congrArg (fun x : BitVec 64 =>
      Int.toBytes 8 x.toInt) hd_eq.2.2 |>.trans (KissatDimacs.slice_val d₂).symm)
    have hgt := congrArg (fun xs : List UInt8 => xs[off - 2328]?) hs
    rwa [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_drop, show 24 + (off - 2328) = off - 2304 by omega] at hgt

private theorem spliceBytes_eq_of_kissatScalarBytesEq {w₁ w₂ : List UInt8}
    {d₁ d₂ : KissatDimacs} (h3456 : 3456 ≤ w₁.length)
    (hscal : kissatScalarBytesEq w₁ w₂)
    (hd_eq : d₁.mv = d₂.mv ∧ d₁.nc = d₂.nc ∧ d₁.val = d₂.val) :
    kissatScalarBytesEq (spliceBytes w₁ 2304 d₁.toBytes) (spliceBytes w₂ 2304 d₂.toBytes) := by
  have hw_len := hscal.1
  have hl1 : (spliceBytes w₁ 2304 d₁.toBytes).length = w₁.length :=
    spliceBytes_length (by rw [KissatDimacs.toBytes_length]; omega)
  have hl2 : (spliceBytes w₂ 2304 d₂.toBytes).length = w₂.length :=
    spliceBytes_length (by rw [KissatDimacs.toBytes_length]; omega)
  refine ⟨by rw [hl1, hl2, hw_len], fun off hoff hsc => ?_⟩
  rw [hl1] at hoff
  by_cases hlt : off < 2304
  · rw [spliceBytes_get?_lt (by omega) hlt, spliceBytes_get?_lt (by omega) hlt]
    exact hscal.2 off hoff hsc
  · by_cases hge : 2336 ≤ off
    · have hge' : 2304 + d₁.toBytes.length ≤ off := by rw [KissatDimacs.toBytes_length]; exact hge
      have hge2 : 2304 + d₂.toBytes.length ≤ off := by rw [KissatDimacs.toBytes_length]; exact hge
      rw [spliceBytes_get?_ge (by rw [KissatDimacs.toBytes_length]; omega) hge',
        spliceBytes_get?_ge (by rw [KissatDimacs.toBytes_length]; omega) hge2]
      exact hscal.2 off hoff hsc
    · have h2d₁ : off < 2304 + d₁.toBytes.length := by rw [KissatDimacs.toBytes_length]; omega
      have h2d₂ : off < 2304 + d₂.toBytes.length := by rw [KissatDimacs.toBytes_length]; omega
      rw [spliceBytes_get?_mid (by omega) (by omega) h2d₁,
        spliceBytes_get?_mid (by omega) (by omega) h2d₂]
      exact kissatDimacs_hdr_scalar_eq hd_eq (by omega) (by omega) hsc

private theorem split_at_d_ext {inPtr workPtr : BitVec 64} {cnfBytes wa : List UInt8}
    (hfit_c : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : workPtr.toNat + wa.length < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wa.length) (hw3456 : 3456 ≤ wa.length) :
    ∃ (d : KissatDimacs),
      ((cnfBytes.At inPtr).union (wa.At workPtr)) =
        ((cnfBytes.At inPtr).union (d.At (workPtr + 2304#64))).union
          ((wa.take 2304).At workPtr |>.union ((wa.drop 2336).At (workPtr + 2336#64))) ∧
      ((cnfBytes.At inPtr).union (d.At (workPtr + 2304#64))).inter
        ((wa.take 2304).At workPtr |>.union ((wa.drop 2336).At (workPtr + 2336#64))) = ∅ ∧
      (bytes inPtr cnfBytes ⋆ Eq (d.At (workPtr + 2304#64)) ⋆
        (bytes workPtr (wa.take 2304) ⋆ bytes (workPtr + 2336#64) (wa.drop 2336)))
        ((cnfBytes.At inPtr).union (wa.At workPtr)) ∧
      (∀ off < 32, d.toBytes[off]? = wa[2304 + off]?) := by
  let wPre := wa.take 2304; let wD := (wa.drop 2304).take 32; let wRest := wa.drop 2336
  have hpre_l : wPre.length = 2304 := List.length_take_of_le (by omega)
  have hwd_l : wD.length = 32 := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hre_l : wRest.length = wa.length - 2336 := List.length_drop
  have hw_app : wPre ++ wD ++ wRest = wa := by
    have h1 := List.take_append_drop 2304 wa
    have h2 := List.take_append_drop 32 (wa.drop 2304)
    rw [List.drop_drop] at h2; dsimp only [wPre, wD, wRest]; rw [List.append_assoc, h2, h1]
  have hdj_cw : (cnfBytes.At inPtr).inter (wa.At workPtr) = ∅ :=
    bytes_At_inter_empty hfit_c hfit_w hdj
  have hm_sep : (bytes inPtr cnfBytes ⋆ bytes workPtr wa)
      ((cnfBytes.At inPtr).union (wa.At workPtr)) :=
    sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
  have hm_sp : (bytes inPtr cnfBytes ⋆ bytes workPtr wPre ⋆ bytes (workPtr + 2304#64) wD ⋆
      bytes (workPtr + 2336#64) wRest) ((cnfBytes.At inPtr).union (wa.At workPtr)) := by
    conv at hm_sep => lhs; rhs; rw [← hw_app]
    rw [bytes_append_sep_bnd (by rw [List.length_append, hpre_l, hwd_l])
        (by simp only [List.length_append, hpre_l, hwd_l, hre_l]; omega),
      bytes_append_sep_bnd hpre_l (by omega)] at hm_sep
    simpa only [show BitVec.ofNat 64 2304 = 2304#64 from rfl,
      show BitVec.ofNat 64 (2304 + 32) = 2336#64 from rfl, sep_assoc] using hm_sep
  obtain ⟨d, hd_eq⟩ := KissatDimacs.of_region (⟨wD, hwd_l, rfl⟩ : region (workPtr + 2304#64) 32 _)
  have hd_eq' : Eq (d.At (workPtr + 2304#64)) = bytes (workPtr + 2304#64) wD := by
    change Eq (d.toBytes.At _) = Eq (wD.At _); congr 1
  have hm_d_out : ((bytes inPtr cnfBytes ⋆ Eq (d.At (workPtr + 2304#64))) ⋆
      (bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wRest))
      ((cnfBytes.At inPtr).union (wa.At workPtr)) := by
    rw [hd_eq']; exact sep_cast hm_sp (by ac_rfl)
  rcases sep_iff.mp hm_d_out with ⟨ma, mb, hu, hdj_ab, hma, hmb⟩
  rcases sep_iff.mp hma with ⟨_, _, hu_a, _, rfl, rfl⟩
  rcases sep_iff.mp hmb with ⟨_, _, hu_b, _, rfl, rfl⟩
  refine ⟨d, by rw [← hu_a, ← hu_b] at hu; exact hu.symm,
    by rw [← hu_a, ← hu_b] at hdj_ab; exact hdj_ab,
    sep_cast hm_d_out (by ac_rfl), fun off hoff => ?_⟩
  have h1 := congrArg (fun m : Mem 64 => m.get? (workPtr + 2304#64 + BitVec.ofNat 64 off)) hd_eq
  have hwd_fit : (workPtr + 2304#64).toNat + wD.length < 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2304 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hd_fit : (workPtr + 2304#64).toNat + d.toBytes.length < 2 ^ 64 := by
    rw [KissatDimacs.toBytes_length, ← hwd_l]; exact hwd_fit
  change (d.toBytes.At _).get? _ = (wD.At _).get? _ at h1
  rw [get?_At_idx d.toBytes _ off (by omega) (by rw [KissatDimacs.toBytes_length]; omega),
    get?_At_idx wD _ off (by omega) (by omega)] at h1
  rw [h1]; dsimp only [wD]
  rw [List.getElem?_take_of_lt hoff, List.getElem?_drop]

private theorem parseHeader_cur_lockstep_false {inPtr workPtr : BitVec 64}
    {cnfBytes : List UInt8} {d0 : KissatDimacs} {ok : Bool} {ma' : Mem 64} {f1 : Nat}
    (hfit_c : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_d : (workPtr + 2304#64).toNat + 32 < 2 ^ 64)
    (hdj_d : DisjointBytes inPtr cnfBytes.length (workPtr + 2304#64) 32)
    (hph : Ref.parseHeader cnfBytes = none)
    (h1 : interpFn kissatModule f1 Src.Dimacs.fns[5]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ())
      ((cnfBytes.At inPtr).union (d0.At (workPtr + 2304#64))) = .ok (ok, ()) ma') :
    ok = false := by
  have hwp : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ())
      ((cnfBytes.At inPtr).union (d0.At (workPtr + 2304#64)))
      (fun r _ => r = (false, ())) (fun _ _ _ _ => False) := by
    refine fullEnv_has_parse_header _ _ _ _ ⟨d0, cnfBytes, emp, rfl, hfit_c, ?_, ?_⟩
    · have hdj0 := bytes_At_inter_empty hfit_c (by rw [KissatDimacs.toBytes_length]; exact hfit_d)
        (KissatDimacs.toBytes_length d0 ▸ hdj_d)
      rw [sep_emp]; exact sep_iff.mpr ⟨_, _, rfl, hdj0, rfl, rfl⟩
    · rw [hph]; exact fun _ _ _ => rfl
  obtain ⟨hok, _, hrun_w⟩ := detOutcome_spec full_moduleOk rfl fnMem_parseHeader hwp
  exact congrArg Prod.fst ((interpFn_ok_eq h1 hrun_w).1.trans hok)

private theorem interpFn_frame {M : Module} {fn : Fn}
    {fuel : Nat} {args : Tup Val fn.as} {m F m' : Mem 64} {r : Tup Val fn.rs}
    (hdj : m.inter F = ∅) (hrun : interpFn M fuel fn args m = .ok r m') :
    m'.inter F = ∅ ∧ interpFn M fuel fn args (m.union F) = .ok r (m'.union F) :=
  interpFlat_frame hdj hrun

private theorem interpFn_congr_m {M : Module} {f : Nat} {fn : Fn} {args : Tup Val fn.as}
    {m₁ m₁' m₂ m₂' : Mem 64} {r : Tup Val fn.rs}
    (hm1 : m₁ = m₁') (hm2 : m₂ = m₂') (h : interpFn M f fn args m₁ = .ok r m₂) :
    interpFn M f fn args m₁' = .ok r m₂' := by subst hm1; subst hm2; exact h

private theorem parseHeader_none_splice {inPtr workPtr : BitVec 64}
    {cnfBytes wa : List UInt8} {wlen : Nat} {d' : KissatDimacs}
    (hfit_c : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : workPtr.toNat + wlen < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hwal : wa.length = wlen) (hw3456 : 3456 ≤ wlen) :
    ((cnfBytes.At inPtr).union (d'.At (workPtr + 2304#64))).union
      ((wa.take 2304).At workPtr |>.union ((wa.drop 2336).At (workPtr + 2336#64))) =
    (cnfBytes.At inPtr).union ((spliceBytes wa 2304 d'.toBytes).At workPtr) := by
  let ws := spliceBytes wa 2304 d'.toBytes
  have hws_l : ws.length = wlen := by
    rw [spliceBytes_length (by rw [KissatDimacs.toBytes_length]; omega), hwal]
  have hsp_ws : bytes workPtr ws =
      (bytes workPtr (wa.take 2304) ⋆ Eq (d'.At (workPtr + 2304#64)) ⋆
        bytes (workPtr + 2336#64) (wa.drop 2336)) := by
    rw [spliceBytes_sep (hwal ▸ hfit_w) (by rw [KissatDimacs.toBytes_length]; omega),
      KissatDimacs.toBytes_length]; rfl
  have hdj_ws := bytes_At_inter_empty hfit_c (hws_l ▸ hfit_w) (hws_l ▸ hdj)
  have hsep_ws : ((bytes inPtr cnfBytes ⋆ Eq (d'.At (workPtr + 2304#64))) ⋆
      (bytes workPtr (wa.take 2304) ⋆ bytes (workPtr + 2336#64) (wa.drop 2336)))
      ((cnfBytes.At inPtr).union (ws.At workPtr)) := by
    have hm0 : (bytes inPtr cnfBytes ⋆ bytes workPtr ws)
        ((cnfBytes.At inPtr).union (ws.At workPtr)) :=
      sep_iff.mpr ⟨_, _, rfl, hdj_ws, rfl, rfl⟩
    rw [hsp_ws] at hm0; exact sep_cast hm0 (by ac_rfl)
  rcases sep_iff.mp hsep_ws with ⟨_, _, hu_x, _, hma_x, hmb_x⟩
  rcases sep_iff.mp hma_x with ⟨_, _, hu_a, _, rfl, rfl⟩
  rcases sep_iff.mp hmb_x with ⟨_, _, hu_b, _, rfl, rfl⟩
  rw [hu_a, hu_b, hu_x]

private theorem parseHeader_none_hdr_eq {w wC : List UInt8}
    (hw3456 : 3456 ≤ w.length)
    (hsc_c : kissatScalarBytesEq w wC) {d0 dC : KissatDimacs}
    (hd0_bytes : ∀ off < 32, d0.toBytes[off]? = w[2304 + off]?)
    (hdC_bytes : ∀ off < 32, dC.toBytes[off]? = wC[2304 + off]?) :
    d0.mv = dC.mv ∧ d0.nc = dC.nc ∧ d0.val = dC.val := by
  have hsc_off : ∀ q, q ∉ kissatHdrPtrSlots → ∀ i < 8,
      isKissatScalarOff (2304 + (8 * q + i)) = true := fun q hnq i hi => by
    unfold isKissatScalarOff
    have hlt : 2304 + (8 * q + i) < 3456 ↔ q < 144 := by omega
    by_cases hq144 : q < 144
    · simp only [show 2304 ≤ 2304 + (8 * q + i) from by omega, hlt.mpr hq144, decide_true,
        Bool.and_self, ↓reduceIte, show (2304 + (8 * q + i) - 2304) / 8 = q by omega]
      simp [hnq]
    · simp [show ¬(2304 + (8 * q + i) < 3456) by omega]
  refine dimacs_eq_mv_nc_val_of_bytes ?_ ?_ ?_ <;> apply List.ext_getElem? <;> intro i
  · by_cases hi : i < 8
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, hd0_bytes i (by omega),
        hdC_bytes i (by omega)]
      exact hsc_c.2 (2304 + i) (by omega) (by simpa using hsc_off 0 (by decide) i hi)
    · rw [List.getElem?_eq_none (by rw [List.length_take, KissatDimacs.toBytes_length]; omega),
        List.getElem?_eq_none (by rw [List.length_take, KissatDimacs.toBytes_length]; omega)]
  · by_cases hi : i < 8
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop,
        List.getElem?_drop, hd0_bytes (8 + i) (by omega), hdC_bytes (8 + i) (by omega)]
      exact hsc_c.2 (2304 + (8 + i)) (by omega) (hsc_off 1 (by decide) i hi)
    · rw [List.getElem?_eq_none
          (by rw [List.length_take, List.length_drop, KissatDimacs.toBytes_length]; omega),
        List.getElem?_eq_none
          (by rw [List.length_take, List.length_drop, KissatDimacs.toBytes_length]; omega)]
  · by_cases hi : i < 8
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop,
        List.getElem?_drop, hd0_bytes (24 + i) (by omega), hdC_bytes (24 + i) (by omega)]
      exact hsc_c.2 (2304 + (24 + i)) (by omega) (hsc_off 3 (by decide) i hi)
    · rw [List.getElem?_eq_none
          (by rw [List.length_take, List.length_drop, KissatDimacs.toBytes_length]; omega),
        List.getElem?_eq_none
          (by rw [List.length_take, List.length_drop, KissatDimacs.toBytes_length]; omega)]

private theorem parseHeader_none_one_side {inPtr workPtr : BitVec 64}
    {cnfBytes w : List UInt8} (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length w.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr w.length) (hw3456 : 3456 ≤ w.length)
    (hph : Ref.parseHeader cnfBytes = none) :
    let m := (cnfBytes.At inPtr).union (w.At workPtr)
    let wC := canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length w.length) w
    let mC := (cnfBytes.At inPtr).union (wC.At workPtr)
    ∃ (f fC : Nat) (wAfter wAfterC : List UInt8),
      wAfter.length = w.length ∧ wAfterC.length = w.length ∧
      kissatScalarBytesEq wAfter wAfterC ∧
      interpFn kissatModule f Src.Dimacs.fns[5]
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m =
        .ok (false, ()) ((cnfBytes.At inPtr).union (wAfter.At workPtr)) ∧
      interpFn kissatModule fC Src.Dimacs.fns[5]
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) mC =
        .ok (false, ()) ((cnfBytes.At inPtr).union (wAfterC.At workPtr)) := by
  intro m wC mC
  let ρ := placementOfBuffers inPtr workPtr cnfBytes.length w.length
  have hwc_l : wC.length = w.length := canonWorkInit_length _ _
  have hsc_c : kissatScalarBytesEq w wC :=
    ⟨hwc_l.symm, fun _ _ hsc => (canonWorkInit_scalar ρ w hsc).symm⟩
  obtain ⟨d0, hm0_sp, hdj0_sp, _, hd0_bytes⟩ :=
    split_at_d_ext hbuf.in_fit hbuf.work_fit hdj hw3456
  have hwc_fit : workPtr.toNat + wC.length < 2 ^ 64 := by rw [hwc_l]; exact hbuf.work_fit
  have hwc_dj : DisjointBytes inPtr cnfBytes.length workPtr wC.length := by rw [hwc_l]; exact hdj
  have hwc_3456 : 3456 ≤ wC.length := by rw [hwc_l]; exact hw3456
  obtain ⟨dC, hmC_sp, hdjC_sp, _, hdC_bytes⟩ :=
    split_at_d_ext hbuf.in_fit hwc_fit hwc_dj hwc_3456
  have hd_mv_eq := parseHeader_none_hdr_eq hw3456 hsc_c hd0_bytes hdC_bytes
  have h2304 : (2304#64 : BitVec 64).toNat = 2304 := rfl
  have hfit_d : (workPtr + 2304#64).toNat + 32 < 2 ^ 64 := by
    rw [BitVec.toNat_add, h2304, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)]
    have := hbuf.work_fit; omega
  have hdj_d : DisjointBytes inPtr cnfBytes.length (workPtr + 2304#64) 32 := by
    have hwn : (workPtr + 2304#64).toNat = workPtr.toNat + 2304 := by
      rw [BitVec.toNat_add, h2304, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)]
    rcases hdj with h | h | h | h
    · exact .inl h
    · exact False.elim (by omega)
    · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr (by omega)))
  obtain ⟨ok, ma', mb', ⟨f1, h1⟩, ⟨f2, h2⟩, hcases⟩ :=
    parseHeader_cur_lockstep hbuf.in_fit hfit_d hdj_d hd_mv_eq.1 hd_mv_eq.2.1 hd_mv_eq.2.2
  have hok_f : ok = false := parseHeader_cur_lockstep_false hbuf.in_fit hfit_d hdj_d hph h1
  rw [hok_f] at h1 h2
  obtain ⟨_, h1_f⟩ := interpFlat_frame hdj0_sp h1
  obtain ⟨_, h2_f⟩ := interpFlat_frame hdjC_sp h2
  rcases hcases with ⟨_, rfl, rfl⟩ | ⟨hma_mb, d', hmb', _⟩
  · exact ⟨f1, f2, w, wC, rfl, hwc_l, hsc_c,
      interpFn_congr_m hm0_sp.symm hm0_sp.symm h1_f,
      interpFn_congr_m hmC_sp.symm hmC_sp.symm h2_f⟩
  · have hma'_eq : ma' = (cnfBytes.At inPtr).union (d'.At (workPtr + 2304#64)) := by
      rcases sep_iff.mp hmb' with ⟨_, _, hu', _, rfl, rfl⟩; exact hu'.symm
    have hsp1 := parseHeader_none_splice (d' := d') hbuf.in_fit hbuf.work_fit hdj rfl hw3456
    have hsp2 := parseHeader_none_splice (d' := d') hbuf.in_fit hbuf.work_fit hdj hwc_l hw3456
    rw [← hma'_eq] at hsp1
    rw [← hma'_eq, hma_mb] at hsp2
    exact ⟨f1, f2, spliceBytes w 2304 d'.toBytes, spliceBytes wC 2304 d'.toBytes,
      spliceBytes_length (by rw [KissatDimacs.toBytes_length]; omega),
      by rw [spliceBytes_length (by rw [KissatDimacs.toBytes_length]; omega), hwc_l],
      spliceBytes_eq_of_kissatScalarBytesEq hw3456 hsc_c ⟨rfl, rfl, rfl⟩,
      interpFn_congr_m hm0_sp.symm hsp1 h1_f,
      interpFn_congr_m hmC_sp.symm hsp2 h2_f⟩

private theorem parseHeader_lockstep :
    FnRelocLockstep kissatRelocCfg kissatModule Src.Dimacs.fns[5]
      (mkSig [kInPtr, kInPtr, kHdr] [kScal]) :=
  kissat_fnRelocLockstep fnMem_parseHeader (by t_kernel_rfl)

private theorem parseHeader_none_kissatScalarBytesEq
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hw3456 : 3456 ≤ wInit₁.length) (hscal : kissatScalarBytesEq wInit₁ wInit₂)
    (hph : Ref.parseHeader cnfBytes = none) :
    ∃ (f₁ f₂ : Nat) (wAfter₁ wAfter₂ : List UInt8),
      wAfter₁.length = wInit₁.length ∧ wAfter₂.length = wInit₂.length ∧
      kissatScalarBytesEq wAfter₁ wAfter₂ ∧
      interpFn kissatModule f₁ Src.Dimacs.fns[5]
        (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length, workPtr₁ + 2304#64, ())
        ((cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁)) =
        .ok (false, ()) ((cnfBytes.At inPtr₁).union (wAfter₁.At workPtr₁)) ∧
      interpFn kissatModule f₂ Src.Dimacs.fns[5]
        (inPtr₂, inPtr₂ + BitVec.ofNat 64 cnfBytes.length, workPtr₂ + 2304#64, ())
        ((cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂)) =
        .ok (false, ()) ((cnfBytes.At inPtr₂).union (wAfter₂.At workPtr₂)) := by
  have hw_len := hscal.1
  have hw2_3456 : 3456 ≤ wInit₂.length := by rw [← hw_len]; exact hw3456
  obtain ⟨f₁, fC₁, wA₁, wAC₁, hwA1_l, hwAC1_l, hsc1, h1, hC1⟩ :=
    parseHeader_none_one_side hbuf₁ hdj₁ hw3456 hph
  obtain ⟨f₂, fC₂, wA₂, wAC₂, hwA2_l, hwAC2_l, hsc2, h2, hC2⟩ :=
    parseHeader_none_one_side hbuf₂ hdj₂ hw2_3456 hph
  let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wInit₁.length
  let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₂.length
  have hV₁ := placementOfBuffers_valid hbuf₁ hdj₁ hw3456
  have hV₂ := placementOfBuffers_valid hbuf₂ hdj₂ hw2_3456
  have hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r := fun r hr =>
    match r with
    | 0 | 1 => rfl
    | 2 => congrArg (· - 3456) hw_len
    | n + 3 => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n))
  have hrel := memRel_canonWorkInit hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456 hscal
  let wC₁ := canonWorkInit ρ₁ wInit₁
  have hwc1_l : wC₁.length = wInit₁.length := canonWorkInit_length _ _
  have hwc1_fit : workPtr₁.toNat + wC₁.length < 2 ^ 64 := by rw [hwc1_l]; exact hbuf₁.work_fit
  have hwc1_dj : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wC₁.length := by
    rw [hwc1_l]; exact hdj₁
  have hwc1_3456 : 3456 ≤ wC₁.length := by rw [hwc1_l]; exact hw3456
  obtain ⟨dC₁, _, _, hsepC1, _⟩ :=
    split_at_d_ext hbuf₁.in_fit hwc1_fit hwc1_dj hwc1_3456
  have hc0₁ : ValRel kissatRelocCfg ρ₁ ρ₂ kInPtr i64 inPtr₁ inPtr₂ :=
    ⟨by decide, by decide, 0, Nat.zero_le _, Nat.zero_le _,
      (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
  have hce₁ : ValRel kissatRelocCfg ρ₁ ρ₂ kInPtr i64
      (inPtr₁ + BitVec.ofNat 64 cnfBytes.length) (inPtr₂ + BitVec.ofNat 64 cnfBytes.length) :=
    ⟨by decide, by decide, cnfBytes.length, Nat.zero_le _, by simp [ρ₁, placementOfBuffers],
      rfl, rfl⟩
  have hhdr₁ : ValRel kissatRelocCfg ρ₁ ρ₂ kHdr i64 (workPtr₁ + 2304#64) (workPtr₂ + 2304#64) :=
    ⟨by decide, 2304, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl _,
      by change 2304 ≤ 3456 + relocSlack; omega, rfl, rfl⟩
  have hargs : TupValRel kissatRelocCfg ρ₁ ρ₂ [kInPtr, kInPtr, kHdr] [i64, i64, i64]
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length, workPtr₁ + 2304#64, ())
      (inPtr₂, inPtr₂ + BitVec.ofNat 64 cnfBytes.length, workPtr₂ + 2304#64, ()) :=
    ⟨hc0₁, hce₁, hhdr₁, trivial⟩
  obtain ⟨r₂_ph, m₂_ph, hrun2_fn, _, _, _, hmem_ph⟩ :=
    Fn.detOutcome_reloc_any_valid parseHeader_lockstep hV₁ hV₂ hsz
      (placementOfBuffers_relocMidFit hbuf₁ hw3456) kissatRelocCfg_fieldRangesScalar
      (by decide) (by decide) hargs hrel hC1
      (fun ρ xs m hV hsz' ha' hm' => by
        rcases xs with ⟨c, e, d, ⟨⟩⟩
        rcases ha' with ⟨hc, he, hd, _⟩
        rcases hd with ⟨_, o, hlo, hhi, _, _, _, hd_eq⟩
        have ho : o = 2304 := by omega
        subst ho
        rcases hc with ⟨_, _, offc, _, hoffc2, hc1, hc2⟩
        rcases he with ⟨_, _, offe, _, hoffe2, he1, he2⟩
        have hfit0 := hV₁.fits 0 (by decide)
        change (ρ₁.base 0).toNat + ρ₁.size 0 + relocSlack < 2 ^ 64 at hfit0
        have hoffc0 : offc = 0 := by
          have hrc : offc ≤ cnfBytes.length := hoffc2
          have hin_f := hbuf₁.in_fit
          have := congrArg BitVec.toNat hc1
          rw [show ρ₁.base 0 = inPtr₁ from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          omega
        subst hoffc0
        have hc_eq : c = inPtr₁ + ρ₁.delta ρ 0 := by
          rw [hc2, BitVec.add_zero]; exact (Placement.base_add_delta ρ₁ ρ 0).symm
        have hsz0 : ρ₁.size 0 = ρ.size 0 := hsz' 0 (by decide)
        have hc_base : c = ρ.base 0 := by rw [hc2, BitVec.add_zero]
        have hce_fit : c.toNat + cnfBytes.length < 2 ^ 64 := by
          rw [hc_base]
          have hfr := hV.fits 0 (by decide)
          change (ρ.base 0).toNat + ρ.size 0 + relocSlack < 2 ^ 64 at hfr
          have : ρ.size 0 = cnfBytes.length := hsz0.symm; omega
        have hoffc_e : offe = cnfBytes.length := by
          have hre : offe ≤ cnfBytes.length := hoffe2
          have hin_f := hbuf₁.in_fit
          have := congrArg BitVec.toNat he1
          rw [show ρ₁.base 0 = inPtr₁ from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
            BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
          omega
        subst hoffc_e
        have he_eq : e = c + BitVec.ofNat 64 cnfBytes.length := by rw [he2, hc_base]
        have hm1' : (bytes inPtr₁ cnfBytes ⋆ (Eq (dC₁.At (workPtr₁ + 2304#64)) ⋆
            (bytes workPtr₁ (wC₁.take 2304) ⋆ bytes (workPtr₁ + 2336#64) (wC₁.drop 2336))))
            ((cnfBytes.At inPtr₁).union (wC₁.At workPtr₁)) := by
          rw [sep_assoc] at hsepC1; exact hsepC1
        obtain ⟨_, rf2a, hr_a, hm2a, hmrel⟩ :=
          memRel_bytes_in_strip ⟨hV₁, hV, hsz'⟩ hm' (Nat.le_refl _) (Nat.le_refl _) hm1'
        rw [Placement.base_add_delta, ← hc_base] at hm2a
        obtain ⟨_, _, rf2b, _, hm2b, _⟩ :=
          memRel_dimacs_strip ⟨hV₁, hV, hsz'⟩ hmrel (d₁ := dC₁) hr_a
        rw [← hd_eq] at hm2b
        have hm2_comb : (bytes c cnfBytes ⋆
            Eq ({ dC₁ with cur := dC₁.cur + ρ₁.delta ρ 0 }.At d) ⋆ Eq rf2b) m :=
          sep_cast (by
            have := sep_mono_r (fun _ hx => hx ▸ hm2b) hm2a
            exact this) (by ac_rfl)
        have hwp_ρ : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool] (c, e, d, ()) m
            (fun _ _ => True) (fun _ _ _ _ => False) :=
          fullEnv_has_parse_header _ _ _ _
            ⟨{ dC₁ with cur := dC₁.cur + ρ₁.delta ρ 0 }, cnfBytes, Eq rf2b,
              he_eq, hce_fit, hm2_comb, by rw [hph]; exact fun _ _ _ => trivial⟩
        exact full_moduleOk.interpFn_not_ub rfl fnMem_parseHeader hwp_ρ fC₁)
  have hm_eq_C : m₂_ph = (cnfBytes.At inPtr₂).union (wAC₂.At workPtr₂) :=
    (interpFn_ok_eq hrun2_fn hC2).2
  rw [hm_eq_C] at hmem_ph
  have hdj_C1 : (cnfBytes.At inPtr₁).inter (wAC₁.At workPtr₁) = ∅ :=
    bytes_At_inter_empty hbuf₁.in_fit (by rw [hwAC1_l]; exact hbuf₁.work_fit)
      (by rw [hwAC1_l]; exact hdj₁)
  have hdj_C2 : (cnfBytes.At inPtr₂).inter (wAC₂.At workPtr₂) = ∅ :=
    bytes_At_inter_empty hbuf₂.in_fit (by rw [hwAC2_l]; exact hbuf₂.work_fit)
      (by rw [hwAC2_l]; exact hdj₂)
  have hm1_w : (bytes workPtr₁ wAC₁ ⋆ bytes inPtr₁ cnfBytes)
      ((cnfBytes.At inPtr₁).union (wAC₁.At workPtr₁)) := by
    rw [sep_comm]; exact sep_iff.mpr ⟨_, _, rfl, hdj_C1, rfl, rfl⟩
  have hm2_w : (bytes workPtr₂ wAC₂ ⋆ bytes inPtr₂ cnfBytes)
      ((cnfBytes.At inPtr₂).union (wAC₂.At workPtr₂)) := by
    rw [sep_comm]; exact sep_iff.mpr ⟨_, _, rfl, hdj_C2, rfl, rfl⟩
  have hwAC2_l' : wAC₂.length = wInit₁.length := hwAC2_l.trans hw_len.symm
  have hmem_ph' : MemRel kissatRelocCfg ρ₁
      (placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₁.length)
      ((cnfBytes.At inPtr₁).union (wAC₁.At workPtr₁))
      ((cnfBytes.At inPtr₂).union (wAC₂.At workPtr₂)) := by
    rw [← hw_len] at hmem_ph; exact hmem_ph
  have hscC := kissatScalarBytesEq_of_memRel hbuf₁ (hw_len ▸ hbuf₂) hw3456 hwAC1_l hwAC2_l'
    hmem_ph' hm1_w hm2_w
  exact ⟨f₁, f₂, wA₁, wA₂, hwA1_l, hwA2_l,
    kissatScalarBytesEq_trans hsc1 (kissatScalarBytesEq_trans hscC (kissatScalarBytesEq_symm hsc2)),
    h1, h2⟩

/-! ## 3. Full Top-Level `vibesat_solve_bytes_reloc` -/

public theorem vibesat_solve_bytes_reloc {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hv : validateModule wm = true) (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hscal_in : kissatScalarBytesEq wInit₁ wInit₂) :
    let m₁ := (cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂)
    let res₁ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₁.length,
        fuel, ()) m₁
    let res₂ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wInit₂.length,
        fuel, ()) m₂
    res₁.1 = res₂.1 ∧
    ∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wInit₁.length ∧ wOut₂.length = wInit₂.length ∧
      (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 ∧
      (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 ∧
      vibesatScalarBytesEq wOut₁ wOut₂ ∧
      (res₁.1.1 = 10#64 →
        extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂) := by
  intro m₁ m₂ res₁ res₂
  have hw_len := hscal_in.1
  by_cases hearly : fuel = 0#64 ∨ wInit₁.length < 3456
  · have hm8 : ∀ p : BitVec 64, p.toNat % 64 = 0 → p.toNat % 8 = 0 := fun _ h =>
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 64) (Nat.dvd_of_mod_eq_zero h))
    have hr1 := vibesat_solve_bytes_early_eq (cnfPtr := inPtr₁) (workPtr := workPtr₁)
      (cnfLen := cnfBytes.length) (wlen := wInit₁.length) (m := m₁) hv hsub hacyc hext hexits
      hwf hnm hmem hty hfEntry hnd (hearly.elim .inl fun h => .inr ⟨hm8 _ hbuf₁.2.2.1, h⟩)
    have hr2 := vibesat_solve_bytes_early_eq (cnfPtr := inPtr₂) (workPtr := workPtr₂)
      (cnfLen := cnfBytes.length) (wlen := wInit₂.length) (m := m₂) hv hsub hacyc hext hexits
      hwf hnm hmem hty hfEntry hnd (hearly.elim .inl fun h => .inr ⟨hm8 _ hbuf₂.2.2.1, hw_len ▸ h⟩)
    have hdj1 := bytes_At_inter_empty hbuf₁.in_fit hbuf₁.work_fit hdj₁
    have hdj2 := bytes_At_inter_empty hbuf₂.in_fit hbuf₂.work_fit hdj₂
    dsimp only [res₁, res₂]; rw [hr1, hr2]
    refine ⟨rfl, wInit₁, wInit₂, rfl, rfl,
      sep_iff.mpr ⟨_, _, rfl, hdj1, rfl, rfl⟩, sep_iff.mpr ⟨_, _, rfl, hdj2, rfl, rfl⟩,
      vibesatScalarBytesEq_of_kissatScalarBytesEq hscal_in, fun h10 => by
        dsimp only at h10; exact absurd h10 (by decide)⟩
  · have hfl0 : fuel ≠ 0#64 := fun h => hearly (.inl h)
    have hw_ge : 3456 ≤ wInit₁.length := Nat.le_of_not_lt fun h => hearly (.inr h)
    have finish_false : ∀ {wA₁ wA₂ : List UInt8}
        (hw1 : wA₁.length = wInit₁.length) (hw2 : wA₂.length = wInit₂.length)
        (hs1 : res₁ = detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wA₁.length,
            fuel, 0#64, ()) ((cnfBytes.At inPtr₁).union (wA₁.At workPtr₁)))
        (hs2 : res₂ = detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wA₂.length,
            fuel, 0#64, ()) ((cnfBytes.At inPtr₂).union (wA₂.At workPtr₂)))
        (hscA : kissatScalarBytesEq wA₁ wA₂),
        res₁.1 = res₂.1 ∧ ∃ wOut₁ wOut₂ : List UInt8,
          wOut₁.length = wInit₁.length ∧ wOut₂.length = wInit₂.length ∧
          (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 ∧
          (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 ∧
          vibesatScalarBytesEq wOut₁ wOut₂ ∧
          (res₁.1.1 = 10#64 →
            extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂) := by
      intro wA₁ wA₂ hw1 hw2 hs1 hs2 hscA
      obtain ⟨hr_rel, wO₁, wO₂, hl1, hl2, hm1, hm2, hsc, hmod⟩ :=
        vibesat_solve_bytes_wasm_false_of_kissatScalar hv hsub hacyc hext hexits hwf hnm hmem hty
          hfEntry hnd hops_g hg_tbl_dom hg_disj_tbl hGuestChk
          (hw1 ▸ hbuf₁) (hw1 ▸ hdj₁) (hw2 ▸ hbuf₂) (hw2 ▸ hdj₂) (hw1 ▸ hw_ge) hfl0 hscA
      refine ⟨by rw [hs1, hs2]; exact hr_rel, wO₁, wO₂, hl1.trans hw1, hl2.trans hw2,
        by rw [hs1]; exact hm1, by rw [hs2]; exact hm2, hsc,
        fun h10 => hmod (by rw [← hs1]; exact h10)⟩
    have mk_inv_false : ∀ (inPtr workPtr : BitVec 64) {w : List UInt8}
        (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length w.length)
        (hdj : DisjointBytes inPtr cnfBytes.length workPtr w.length) (hw3 : 3456 ≤ w.length),
        ∃ f_w, interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 w.length,
            fuel, 0#64, ()) ((cnfBytes.At inPtr).union (w.At workPtr)) =
          .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
            (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 w.length,
              fuel, 0#64, ()) ((cnfBytes.At inPtr).union (w.At workPtr))).1
            (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
              (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 w.length,
                fuel, 0#64, ()) ((cnfBytes.At inPtr).union (w.At workPtr))).2 := by
      intro inPtr workPtr w hbuf hdj hw3
      have hinv := vibesat_wasmMemInv_of_prefix (inPtr := inPtr) (workPtr := workPtr)
        (cnfBytes := cnfBytes) (wInit := w) (wPre := w) (ka := w.length) hbuf hdj hw3
        (Nat.le_refl _) rfl (fun hc => False.elim ((Nat.lt_irrefl _) hc))
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, List.drop_length,
        List.append_nil] at hinv
      exact (vibesat_wasm_run_of_inv hv hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
        hbuf ⟨hw3, fun h => Bool.noConfusion h⟩ (carve := false) (fuel := fuel) hinv).1
    by_cases hlt1m : wInit₁.length < 1048576
    · obtain ⟨_, hrun1⟩ := mk_inv_false inPtr₁ workPtr₁ hbuf₁ hdj₁ hw_ge
      obtain ⟨_, hrun2⟩ := mk_inv_false inPtr₂ workPtr₂ hbuf₂ hdj₂ (hw_len ▸ hw_ge)
      exact finish_false rfl rfl
        (vibesat_solve_bytes_step_lt1m_eq hv hsub hacyc hext hexits hwf hnm hmem hty
          hfEntry hnd hops_g hbuf₁ hw_ge hlt1m hfl0 hrun1)
        (vibesat_solve_bytes_step_lt1m_eq hv hsub hacyc hext hexits hwf hnm hmem hty
          hfEntry hnd hops_g hbuf₂ (hw_len ▸ hw_ge) (hw_len ▸ hlt1m) hfl0 hrun2)
        hscal_in
    · have h1m : 1048576 ≤ wInit₁.length := Nat.le_of_not_lt hlt1m
      cases hph : Ref.parseHeader cnfBytes with
      | none =>
        obtain ⟨_, _, wA₁, wA₂, hwA1_l, hwA2_l, hscA, hph1, hph2⟩ :=
          parseHeader_none_kissatScalarBytesEq hbuf₁ hdj₁ hbuf₂ hdj₂ hw_ge hscal_in hph
        obtain ⟨_, hrun1⟩ := mk_inv_false inPtr₁ workPtr₁ (hwA1_l ▸ hbuf₁) (hwA1_l ▸ hdj₁)
          (hwA1_l ▸ hw_ge)
        obtain ⟨_, hrun2⟩ := mk_inv_false inPtr₂ workPtr₂ (hwA2_l ▸ hbuf₂) (hwA2_l ▸ hdj₂)
          (hwA2_l ▸ hw_len ▸ hw_ge)
        have hsp1 := vibesat_solve_bytes_step_parseHeader_false hv hsub hacyc hext hexits hwf hnm
          hmem hty hfEntry hnd hops_g hbuf₁ h1m hfl0 hph1 (by simpa only [hwA1_l] using hrun1)
        have hsp2 := vibesat_solve_bytes_step_parseHeader_false hv hsub hacyc hext hexits hwf hnm
          hmem hty hfEntry hnd hops_g hbuf₂ (hw_len ▸ h1m) hfl0 hph2
          (by simpa only [hwA2_l] using hrun2)
        conv at hsp1 => rhs; rw [← hwA1_l]
        conv at hsp2 => rhs; rw [← hwA2_l]
        exact finish_false hwA1_l hwA2_l hsp1 hsp2 hscA
      | some t =>
        rcases t with ⟨mv, nc, rest⟩
        obtain ⟨d'₁, wPost₁, _, _, hdmv1, hdnc1, hdval1, hwPost1_l, hkeep1, hhdr1, hvm1, hs1⟩ :=
          vibesat_solve_bytes_step_parseHeader_some hv hsub hacyc hext hexits hwf hnm hmem hty
            hfEntry hnd hops_g hbuf₁ hdj₁ h1m hfl0 hph
        obtain ⟨d'₂, wPost₂, _, _, hdmv2, hdnc2, hdval2, hwPost2_l, hkeep2, hhdr2, hvm2, hs2⟩ :=
          vibesat_solve_bytes_step_parseHeader_some hv hsub hacyc hext hexits hwf hnm hmem hty
            hfEntry hnd hops_g hbuf₂ hdj₂ (hw_len ▸ h1m) hfl0 hph
        have hhdr_sc : ∀ off, 2304 ≤ off → off < 2336 → isKissatScalarOff off = true →
            wPost₁[off]? = wPost₂[off]? := fun off hlo hhi hsc => by
          rw [hhdr1 off hlo hhi, hhdr2 off hlo hhi]
          exact kissatDimacs_hdr_scalar_eq
            ⟨hdmv1.trans hdmv2.symm, hdnc1.trans hdnc2.symm, hdval1.trans hdval2.symm⟩
            hlo hhi hsc
        cases hcarve : vibesatCarveCondBool cnfBytes wInit₁.length
        · have hcarve2 : vibesatCarveCondBool cnfBytes wInit₂.length = false :=
            hw_len ▸ hcarve
          rw [hcarve] at hs1; rw [hcarve2] at hs2
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2
          conv at hs1 => rhs; rw [← hwPost1_l]
          conv at hs2 => rhs; rw [← hwPost2_l]
          refine finish_false hwPost1_l hwPost2_l hs1 hs2
            ⟨by rw [hwPost1_l, hwPost2_l, hw_len], fun off hoff hsc => ?_⟩
          rw [hwPost1_l] at hoff
          by_cases h2304 : off < 2304
          · rw [hkeep1 off hoff (.inl h2304), hkeep2 off (hw_len ▸ hoff) (.inl h2304)]
            exact hscal_in.2 off hoff hsc
          · by_cases h2336 : off < 2336
            · exact hhdr_sc off (by omega) h2336 hsc
            · rw [hkeep1 off hoff (.inr ⟨by omega, .inl hcarve⟩),
                hkeep2 off (hw_len ▸ hoff) (.inr ⟨by omega, .inl hcarve2⟩)]
              exact hscal_in.2 off hoff hsc
        · have hcarve2 : vibesatCarveCondBool cnfBytes wInit₂.length = true := hw_len ▸ hcarve
          obtain ⟨hzero1, hvm_1⟩ := hvm1 hcarve; obtain ⟨hzero2, hvm_2⟩ := hvm2 hcarve2
          rw [hcarve] at hs1; rw [hcarve2] at hs2; simp only [↓reduceIte] at hs1 hs2
          have hsh : VibesatCarveShape true wPost₁.length := by
            rw [hwPost1_l]; exact hcarve ▸ vibesatCarveShape_of_condBool hw_ge
          have h1m_p1 : 1048576 ≤ wPost₁.length := hwPost1_l ▸ h1m
          have hvm_b := vibesatVmBaseOff_bounds h1m_p1
          have hg := vibesatCarveGeom_of_ge h1m_p1
          have hsc_p : vibesatScalarBytesEq wPost₁ wPost₂ := by
            refine ⟨by rw [hwPost1_l, hwPost2_l, hw_len], fun off hoff hsc => ?_⟩
            rw [hwPost1_l] at hoff
            have hno_vm0 : ¬(vibesatVmBaseOff wInit₁.length ≤ off ∧
                off < vibesatVmBaseOff wInit₁.length + 8) := fun ⟨ha, hb⟩ => by
              unfold isVibesatScalarOff at hsc; rw [hwPost1_l] at hsc
              have : (1048576 ≤ wInit₁.length && vibesatVmBaseOff wInit₁.length ≤ off &&
                  off < vibesatVmBaseOff wInit₁.length + 8) = true := by simp [h1m, ha, hb]
              rw [this, Bool.not_true, Bool.and_false] at hsc; cases hsc
            by_cases h2304 : off < 2304
            · rw [hkeep1 off hoff (.inl h2304), hkeep2 off (hw_len ▸ hoff) (.inl h2304)]
              exact hscal_in.2 off hoff ((Bool.and_eq_true _ _).mp hsc).1
            · by_cases h2336 : off < 2336
              · exact hhdr_sc off (by omega) h2336 ((Bool.and_eq_true _ _).mp hsc).1
              · by_cases hzw : vibesatWasmMemOff wInit₁.length ≤ off ∧
                    off < vibesatWasmMemOff wInit₁.length + 16384
                · have hiw : off - vibesatWasmMemOff wInit₁.length < 16384 := by omega
                  have h1 := congrArg (fun xs : List UInt8 =>
                      xs[off - vibesatWasmMemOff wInit₁.length]?) hzero1
                  rw [← hw_len] at hzero2
                  have h2 := congrArg (fun xs : List UInt8 =>
                      xs[off - vibesatWasmMemOff wInit₁.length]?) hzero2
                  rw [List.getElem?_take_of_lt hiw, List.getElem?_drop,
                    show vibesatWasmMemOff wInit₁.length +
                      (off - vibesatWasmMemOff wInit₁.length) = off by omega] at h1 h2
                  exact h1.trans h2.symm
                · by_cases hvmr : vibesatVmBaseOff wInit₁.length ≤ off ∧
                      off < vibesatVmBaseOff wInit₁.length + 24
                  · have hi : 8 ≤ off - vibesatVmBaseOff wInit₁.length ∧
                        off - vibesatVmBaseOff wInit₁.length < 24 := by omega
                    let iVm := off - vibesatVmBaseOff wInit₁.length
                    have hvm_2' := hvm_2; rw [← hw_len] at hvm_2'
                    have hvm_eq_tail :
                        ((wPost₁.drop (vibesatVmBaseOff wInit₁.length)).take 24)[iVm]? =
                        ((wPost₂.drop (vibesatVmBaseOff wInit₁.length)).take 24)[iVm]? := by
                      rw [hvm_1, hvm_2', List.append_assoc, List.append_assoc,
                        List.getElem?_append_right (by rw [Int.toBytes_length]; omega)]
                      symm
                      rw [List.getElem?_append_right (by rw [Int.toBytes_length]; omega),
                        Int.toBytes_length, Int.toBytes_length]
                    rw [List.getElem?_take_of_lt hi.2, List.getElem?_take_of_lt hi.2,
                      List.getElem?_drop, List.getElem?_drop,
                      show vibesatVmBaseOff wInit₁.length + iVm = off by omega] at hvm_eq_tail
                    exact hvm_eq_tail
                  · rw [hkeep1 off hoff (.inr ⟨by omega, .inr ⟨hzw, hvmr⟩⟩),
                      hkeep2 off (hw_len ▸ hoff) (.inr ⟨by omega,
                        .inr ⟨by rw [← hw_len]; exact hzw,
                          by rw [← hw_len]; exact hvmr⟩⟩)]
                    exact hscal_in.2 off hoff ((Bool.and_eq_true _ _).mp hsc).1
          have hrel_t := memRel_vibesat_true_of_post (hwPost1_l ▸ hbuf₁) (hwPost1_l ▸ hdj₁)
            (hwPost2_l ▸ hbuf₂) (hwPost2_l ▸ hdj₂) (by omega) h1m_p1 hsh hsc_p
            (by simpa only [hwPost1_l] using hvm_1) (by simpa only [hwPost2_l] using hvm_2)
          rw [hwPost1_l, hwPost2_l, ← hw_len] at hrel_t
          let ka := vibesatWasmMemOff wInit₁.length
          have hsh_i : VibesatCarveShape true wInit₁.length :=
            hcarve ▸ vibesatCarveShape_of_condBool hw_ge
          have hvm_b1 := vibesatVmBaseOff_bounds h1m; have hg1 := vibesatCarveGeom_of_ge h1m
          have mk_c_inv : ∀ (inPtr workPtr : BitVec 64) {wP : List UInt8}
              (hwP_l : wP.length = wInit₁.length)
              (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit₁.length)
              (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit₁.length)
              (hzm : (wP.drop ka).take 16384 = List.replicate 16384 0)
              (hvmm : (wP.drop (vibesatVmBaseOff wInit₁.length)).take 24 =
                Int.toBytes 8 (workPtr + BitVec.ofNat 64 ka).toInt ++
                Int.toBytes 8 (vibesatWasmBytes wInit₁.length) ++
                Int.toBytes 8 (vibesatWasmBytes wInit₁.length)),
              let wC := canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka)
                (wP.take ka) ++ wP.drop ka
              WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit₁.length))
                (workPtr + BitVec.ofNat 64 ka)
                (BitVec.ofNat 64 (vibesatWasmBytes wInit₁.length))
                (BitVec.ofNat 64 (vibesatWasmBytes wInit₁.length))
                (fun hm => (solveBytesMem inPtr workPtr cnfBytes ka ⋆
                  (region (workPtr + BitVec.ofNat 64 ka +
                    BitVec.ofNat 64 (vibesatWasmBytes wInit₁.length))
                    (vibesatVmBaseOff wInit₁.length - (ka + vibesatWasmBytes wInit₁.length)) ⋆
                  region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit₁.length)) + 24#64)
                    (wInit₁.length - (vibesatVmBaseOff wInit₁.length + 24)))) hm)
                ((cnfBytes.At inPtr).union (wC.At workPtr)) := by
            intro inPtr workPtr wP hwP_l hbuf hdj hzm hvmm wC
            have hcl : (canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka)
                (wP.take ka)).length = ka := by
              rw [canonWorkInit_length, List.length_take_of_le (by rw [hwP_l]; omega)]
            have hinv := vibesat_wasmMemInv_of_prefix (inPtr := inPtr) (workPtr := workPtr)
              (cnfBytes := cnfBytes) (wInit := wP)
              (wPre := canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka)
                (wP.take ka))
              (ka := ka) (hwP_l ▸ hbuf) (hwP_l ▸ hdj)
              (Nat.le_trans (by decide : 3456 ≤ 68992) hg1.2.1) (by rw [hwP_l]; omega) hcl
              (fun _ => ⟨hwP_l ▸ hsh_i, hwP_l ▸ rfl, hzm, by simpa only [hwP_l] using hvmm⟩)
            have hklt : decide (ka < wP.length) = true := decide_eq_true (by rw [hwP_l]; omega)
            simp only [hklt, ↓reduceIte] at hinv; simpa only [hwP_l] using hinv
          have hsh₂ : VibesatCarveShape true wPost₂.length := by
            rw [hwPost2_l, ← hw_len, ← hwPost1_l]; exact hsh
          have hinv₁ := mk_c_inv inPtr₁ workPtr₁ (wP := wPost₁) hwPost1_l hbuf₁ hdj₁ hzero1 hvm_1
          have hinv₂ := mk_c_inv inPtr₂ workPtr₂ (wP := wPost₂) (hwPost2_l.trans hw_len.symm)
            (hw_len ▸ hbuf₂) (hw_len ▸ hdj₂) (by dsimp only [ka]; rw [hw_len]; exact hzero2)
            (by dsimp only [ka]; rw [hw_len]; exact hvm_2)
          have hs1_c := same_placement_wasm_scalar_eq (carve := true) hv hsub hacyc hext hexits
            hwf hnm hmem hty hfEntry hnd hops_g (hwPost1_l ▸ hbuf₁) (hwPost1_l ▸ hdj₁) hsh
            hfl0 (by simp only [↓reduceIte]; rw [hwPost1_l]; exact hinv₁)
          have hs2_c := same_placement_wasm_scalar_eq (carve := true) hv hsub hacyc hext hexits
            hwf hnm hmem hty hfEntry hnd hops_g (hwPost2_l ▸ hbuf₂) (hwPost2_l ▸ hdj₂) hsh₂
            hfl0 (by simp only [↓reduceIte]; rw [hwPost2_l, ← hw_len]; exact hinv₂)
          have hrel_c := vibesat_solve_bytes_wasm_reloc_canon (carve := true) (fuel := fuel) hv
            hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd hg_tbl_dom hg_disj_tbl hGuestChk
            hbuf₁ hdj₁ (hw_len ▸ hbuf₂) (hw_len ▸ hdj₂) hsh_i hrel_t
            (by simp only [↓reduceIte]; exact hinv₁) (by simp only [↓reduceIte]; exact hinv₂)
          dsimp only at hs1_c hs2_c hrel_c hrel_t
          rw [hwPost1_l] at hs1_c; rw [hwPost2_l, ← hw_len] at hs2_c
          rcases hs1_c with ⟨hr1, hm1_iw, wA1, wC1_o, hwA1_l, hwC1_l, hmA1, hmC1, hsc1⟩
          rcases hs2_c with ⟨hr2, hm2_iw, wA2, wC2_o, hwA2_l, hwC2_l, hmA2, hmC2, hsc2⟩
          rcases hrel_c with ⟨hrc, _, wD1, wD2, hwD1_l, hwD2_l, hmD1, hmD2, hscD, hmodD⟩
          have hs2' : detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
              (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wInit₂.length,
                fuel, ()) m₂ =
              detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
                (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
                  BitVec.ofNat 64 ka, fuel,
                  workPtr₂ + BitVec.ofNat 64 (vibesatVmBaseOff wInit₁.length), ())
                ((cnfBytes.At inPtr₂).union (wPost₂.At workPtr₂)) := by
            dsimp only [ka]; rw [hw_len]; exact hs2
          have hres_eq : res₁.1 = res₂.1 := by
            dsimp only [res₁, res₂]; rw [hs1, hs2']; exact hr1.trans (hrc.trans hr2.symm)
          refine ⟨hres_eq, ?_⟩
          by_cases h10 : res₁.1.1 = 10#64
          · have h10_1 : (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
                (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁,
                  BitVec.ofNat 64 (vibesatWasmMemOff wInit₁.length), fuel,
                  workPtr₁ + BitVec.ofNat 64 (vibesatVmBaseOff wInit₁.length), ())
                ((cnfBytes.At inPtr₁).union (wPost₁.At workPtr₁))).1.1 = 10#64 := by
              dsimp only [res₁] at h10; rw [← hs1]; exact h10
            have hbuf_ka1 : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length ka :=
              ⟨hbuf₁.1, hbuf₁.2.1, hbuf₁.2.2.1, hbuf₁.2.2.2.1,
                by have := hbuf₁.2.2.2.2.1; dsimp only [ka]; omega,
                by have := hbuf₁.2.2.2.2.2; dsimp only [ka]; omega⟩
            have hbuf_ka2 : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length ka :=
              ⟨hbuf₂.1, hbuf₂.2.1, hbuf₂.2.2.1, hbuf₂.2.2.2.1,
                by have := hbuf₂.2.2.2.2.1; dsimp only [ka]; omega,
                by have := hbuf₂.2.2.2.2.2; dsimp only [ka]; omega⟩
            have hiw1 := vibesat_solve_bytes_wasm_ne0_implies_init_ne0 hv hsub hacyc hext hexits
              hwf hnm hmem hty hfEntry hnd hops_g hbuf_ka1 (hsh_i.2 rfl).2.1 hfl0
              (fun h => by rw [h10_1] at h; exact absurd h (by decide))
            have hiw2 := vibesat_solve_bytes_wasm_ne0_implies_init_ne0 hv hsub hacyc hext hexits
              hwf hnm hmem hty hfEntry hnd hops_g hbuf_ka2 (hsh_i.2 rfl).2.1 hfl0
              (fun h => by
                dsimp only [res₁, res₂] at hres_eq
                have heq_f := (congrArg Prod.fst hs1).symm.trans
                  (hres_eq.trans (congrArg Prod.fst hs2'))
                rw [← heq_f, h10_1] at h; exact absurd h (by decide))
            simp only [↓reduceIte] at hm1_iw hm2_iw
            have hm1_eq := hm1_iw hiw1; have hm2_eq := hm2_iw hiw2
            have h10_c := (congrArg Prod.fst hr1).symm.trans h10_1
            refine ⟨wD1, wD2, hwD1_l, hw_len ▸ hwD2_l,
              by dsimp only [res₁]; rw [hs1, hm1_eq]; exact hmD1,
              by dsimp only [res₂]; rw [hs2', hm2_eq]; exact hmD2, hscD, fun _ => hmodD h10_c⟩
          · have hwCD1 : wC1_o = wD1 :=
              bytes_work_uniq_of_sep (by rw [hwC1_l]; exact hbuf₁.work_fit)
                (hwC1_l.trans hwD1_l.symm) hmC1 hmD1
            have hwCD2 : wC2_o = wD2 :=
              bytes_work_uniq_of_sep (by rw [hwC2_l, hw_len]; exact hbuf₂.work_fit)
                (hwC2_l.trans hwD2_l.symm) hmC2 hmD2
            rw [hwCD1] at hsc1; rw [hwCD2] at hsc2
            have hsc12 : vibesatScalarBytesEq wA1 wA2 :=
              vibesatScalarBytesEq_trans hsc1
                (vibesatScalarBytesEq_trans hscD (vibesatScalarBytesEq_symm hsc2))
            exact ⟨wA1, wA2, hwA1_l, hwA2_l.trans hw_len,
              by dsimp only [res₁]; rw [hs1]; exact hmA1,
              by dsimp only [res₂]; rw [hs2']; exact hmA2, hsc12, fun h => absurd h h10⟩
