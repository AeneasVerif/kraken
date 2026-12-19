/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryMem
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Examples.Kissat.Spec.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Full
import Kraken.Mem
import Kraken.Separation

/-!
# Vibesat Full `vibesat_solve_bytes` Boundary Relocation (`Vibesat.DetReloc.Boundary`)
Combines `BoundaryMem` + `BoundaryWasm` to establish `vibesat_solve_bytes_reloc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Solver LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Search LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Spec LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full

/-! ## 1. Private Arithmetic, BitVec & Separation Helpers -/

private theorem lt_of_add_lt_left {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
private theorem lt_of_add_lt_right {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h
private theorem add_lt_of_le {a b c d : Nat} (h : a + c < d) (hle : b ≤ c) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hle a) h
private theorem sub_lt_of_lt_add {a b c : Nat} (hlo : a ≤ b) (hhi : b < a + c) : b - a < c :=
  Nat.sub_lt_left_of_lt_add hlo (Nat.add_comm a c ▸ hhi)
private theorem le_2304 {n : Nat} (h : 3456 ≤ n) : 2304 ≤ n := Nat.le_trans (by decide) h
private theorem le_2336 {n : Nat} (h : 3456 ≤ n) : 2336 ≤ n := Nat.le_trans (by decide) h

private theorem eq_of_lt3 {α : Type} {f g : Nat → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : ∀ r < 3, f r = g r
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2
  | _ + 3, hr => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 _))

private theorem bv64_toNat_add_ofNat {b : BitVec 64} {n : Nat} (h : b.toNat + n < 2 ^ 64) :
    (b + BitVec.ofNat 64 n).toNat = b.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_add_lt_right h),
    Nat.mod_eq_of_lt h]

private theorem workPtr_add_2304_toNat {w : BitVec 64} {n : Nat}
    (hfit : w.toNat + n < 2 ^ 64) (h3456 : 3456 ≤ n) : (w + 2304#64).toNat = w.toNat + 2304 :=
  bv64_toNat_add_ofNat (add_lt_of_le hfit (le_2304 h3456))

private theorem workPtr_add_2304_fit32 {w : BitVec 64} {n : Nat}
    (hfit : w.toNat + n < 2 ^ 64) (h3456 : 3456 ≤ n) : (w + 2304#64).toNat + 32 < 2 ^ 64 := by
  rw [workPtr_add_2304_toNat hfit h3456, Nat.add_assoc]; exact add_lt_of_le hfit (le_2336 h3456)

private theorem disjointBytes_sub_hdr {a b : BitVec 64} {la lb : Nat}
    (hdj : DisjointBytes a la b lb) (h3456 : 3456 ≤ lb) (hfit : b.toNat + lb < 2 ^ 64) :
    DisjointBytes a la (b + 2304#64) 32 := by
  have hwn := workPtr_add_2304_toNat hfit h3456
  rcases hdj with h | h | h | h
  · exact .inl h
  · exact absurd h (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3456) h3456))
  · exact .inr (.inr (.inl (by rw [hwn]; exact Nat.le_trans h (Nat.le_add_right _ _))))
  · exact .inr (.inr (.inr (by
      rw [hwn, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (le_2336 h3456) _) h)))

private theorem div8_add_lt {q k : Nat} (hk : k < 8) : (8 * q + k) / 8 = q := by
  rw [Nat.mul_add_div (by decide : 0 < 8), Nat.div_eq_of_lt hk, Nat.add_zero]

private theorem sep_mid_out {A B C D : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D) = ((A ⋆ C) ⋆ (B ⋆ D)) := by
  rw [sep_assoc A B C, sep_comm B C, ← sep_assoc A C B, sep_assoc (A ⋆ C) B D]

private theorem detBuffersFit_shrink {inPtr workPtr : BitVec 64} {inLen wlen ka : Nat}
    (hb : DetBuffersFit inPtr workPtr inLen wlen) (hle : ka ≤ wlen) :
    DetBuffersFit inPtr workPtr inLen ka :=
  ⟨hb.inNe0, hb.workNe0, hb.workAlign64, hb.inHeadroom,
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hle _) _) hb.workHeadroom,
    add_lt_of_le hb.tot56 hle⟩

private theorem bytes_work_uniq_of_sep {inPtr workPtr : BitVec 64} {cnfBytes wA wB : List UInt8}
    {m : Mem 64} (hfit : workPtr.toNat + wA.length < 2 ^ 64) (hlen : wA.length = wB.length)
    (hA : (bytes inPtr cnfBytes ⋆ bytes workPtr wA) m)
    (hB : (bytes inPtr cnfBytes ⋆ bytes workPtr wB) m) : wA = wB := by
  have hget : ∀ {w : List UInt8}, workPtr.toNat + w.length < 2 ^ 64 →
      (bytes inPtr cnfBytes ⋆ bytes workPtr w) m →
      ∀ off, off < w.length → m.get? (workPtr + BitVec.ofNat 64 off) = w[off]? := by
    intro w hwfit hsep off hoff
    have hw_lt : w.length < 2 ^ 64 := lt_of_add_lt_right hwfit
    rcases sep_iff.mp hsep with ⟨m1, m2, rfl, _, rfl, rfl⟩
    rw [Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      get?_At_idx w workPtr off (Nat.lt_trans hoff hw_lt) (Nat.le_of_lt hw_lt),
      List.getElem?_eq_getElem hoff]; rfl
  apply List.ext_getElem?; intro off
  by_cases hoff : off < wA.length
  · rw [← hget hfit hA off hoff, hget (hlen ▸ hfit) hB off (hlen ▸ hoff)]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hoff),
      List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hoff)]

/-! ## 2. Shared Wasm Memory-Invariant & Outcome-Combination Helpers -/

private theorem vibesat_wasmMemInv_false {inPtr workPtr : BitVec 64} {cnfBytes w wPre : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length w.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr w.length)
    (hw3 : 3456 ≤ w.length) (hwl : wPre.length = w.length) :
    WasmMemInv false 0#64 0#64 0#64 0#64
      (fun hm => (solveBytesMem inPtr workPtr cnfBytes w.length ⋆ emp) hm)
      ((cnfBytes.At inPtr).union (wPre.At workPtr)) := by
  have hinv := vibesat_wasmMemInv_of_prefix (inPtr := inPtr) (workPtr := workPtr)
    (cnfBytes := cnfBytes) (wInit := w) (wPre := wPre) (ka := w.length) hbuf hdj hw3
    (Nat.le_refl _) hwl (fun hc => False.elim (Nat.lt_irrefl _ hc))
  simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, List.drop_length,
    List.append_nil] at hinv
  exact hinv

private theorem vibesat_wasmMemInv_carve {inPtr workPtr : BitVec 64} {cnfBytes wP : List UInt8}
    {wlen : Nat} (hwP_l : wP.length = wlen) (h1m : 1048576 ≤ wlen)
    (hsh_i : VibesatCarveShape true wlen)
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hzm : (wP.drop (vibesatWasmMemOff wlen)).take 16384 = List.replicate 16384 0)
    (hvmm : (wP.drop (vibesatVmBaseOff wlen)).take 24 =
      Int.toBytes 8 (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)).toInt ++
      Int.toBytes 8 (vibesatWasmBytes wlen) ++ Int.toBytes 8 (vibesatWasmBytes wlen)) :
    let ka := vibesatWasmMemOff wlen; let offV := vibesatVmBaseOff wlen
    let wb := vibesatWasmBytes wlen
    let wC := canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka)
      (wP.take ka) ++ wP.drop ka
    WasmMemInv true (workPtr + BitVec.ofNat 64 offV) (workPtr + BitVec.ofNat 64 ka)
      (BitVec.ofNat 64 wb) (BitVec.ofNat 64 wb)
      (fun hm => (solveBytesMem inPtr workPtr cnfBytes ka ⋆
        (region (workPtr + BitVec.ofNat 64 ka + BitVec.ofNat 64 wb) (offV - (ka + wb)) ⋆
        region ((workPtr + BitVec.ofNat 64 offV) + 24#64) (wlen - (offV + 24)))) hm)
      ((cnfBytes.At inPtr).union (wC.At workPtr)) := by
  subst hwP_l
  have hg := vibesatCarveGeom_of_ge h1m
  have hka_lt : vibesatWasmMemOff wP.length < wP.length :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hg.2.2)
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 32))
        (vibesatVmBaseOff_bounds h1m).2.2.1)
  have hinv := vibesat_wasmMemInv_of_prefix (inPtr := inPtr) (workPtr := workPtr)
    (cnfBytes := cnfBytes) (wInit := wP)
    (wPre := canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length
      (vibesatWasmMemOff wP.length)) (wP.take (vibesatWasmMemOff wP.length)))
    (ka := vibesatWasmMemOff wP.length) hbuf hdj (Nat.le_trans (by decide : 3456 ≤ 68992) hg.2.1)
    (Nat.le_of_lt hka_lt)
    (by rw [canonWorkInit_length, List.length_take_of_le (Nat.le_of_lt hka_lt)])
    (fun _ => ⟨hsh_i, rfl, hzm, hvmm⟩)
  simp only [decide_eq_true hka_lt, ↓reduceIte] at hinv; exact hinv

private theorem vibesat_combine_wasm_reloc {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    {cnfBytes wA1 wC1 wA2 wC2 wD1 wD2 : List UInt8} {n1 n2 : Nat}
    {r1 r2 rc1 rc2 : Tup Val [i64]} {m1 m2 mc1 mc2 : Mem 64}
    (hn : n1 = n2) (hfit1 : workPtr₁.toNat + n1 < 2 ^ 64) (hfit2 : workPtr₂.toNat + n2 < 2 ^ 64)
    (hr1 : r1 = rc1) (hr2 : r2 = rc2) (hrc : rc1 = rc2)
    (hm1_eq : r1.1 = 10#64 → m1 = mc1) (hm2_eq : r1.1 = 10#64 → m2 = mc2)
    (hwA1 : wA1.length = n1) (hwC1 : wC1.length = n1) (hwA2 : wA2.length = n2)
    (hwC2 : wC2.length = n2) (hwD1 : wD1.length = n1) (hwD2 : wD2.length = n1)
    (hmA1 : (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wA1) m1)
    (hmC1 : (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wC1) mc1)
    (hmA2 : (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wA2) m2)
    (hmC2 : (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wC2) mc2)
    (hmD1 : (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wD1) mc1)
    (hmD2 : (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wD2) mc2)
    (hsc1 : vibesatScalarBytesEq wA1 wC1) (hsc2 : vibesatScalarBytesEq wA2 wC2)
    (hscD : vibesatScalarBytesEq wD1 wD2)
    (hmodD : rc1.1 = 10#64 → extractSolverModel workPtr₁ wD1 = extractSolverModel workPtr₂ wD2) :
    r1 = r2 ∧ ∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = n1 ∧ wOut₂.length = n2 ∧
      (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) m1 ∧
      (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) m2 ∧ vibesatScalarBytesEq wOut₁ wOut₂ ∧
      (r1.1 = 10#64 → extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂) := by
  refine ⟨hr1.trans (hrc.trans hr2.symm), ?_⟩
  by_cases h10 : r1.1 = 10#64
  · exact ⟨wD1, wD2, hwD1, hwD2.trans hn, hm1_eq h10 ▸ hmD1, hm2_eq h10 ▸ hmD2, hscD,
      fun _ => hmodD ((congrArg Prod.fst hr1).symm.trans h10)⟩
  · rw [bytes_work_uniq_of_sep (hwC1.symm ▸ hfit1) (hwC1.trans hwD1.symm) hmC1 hmD1] at hsc1
    rw [bytes_work_uniq_of_sep (hwC2.symm ▸ hfit2) (hwC2.trans (hn ▸ hwD2).symm) hmC2 hmD2] at hsc2
    exact ⟨wA1, wA2, hwA1, hwA2, hmA1, hmA2,
      vibesatScalarBytesEq_trans hsc1 (vibesatScalarBytesEq_trans hscD
        (vibesatScalarBytesEq_symm hsc2)), fun h => absurd h h10⟩

/-! ## 3. Non-Carved Wasm Helper & `parseHeader = none` Scalar Step -/

private theorem vibesat_solve_bytes_wasm_false_of_kissatScalar
    {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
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
  let wC₁ := canonWorkInit ρ₁ w₁; let wC₂ := canonWorkInit ρ₂ w₂
  have hinv₁ := vibesat_wasmMemInv_false hbuf₁ hdj₁ hw3456 (canonWorkInit_length ρ₁ w₁)
  have hinv₂ := vibesat_wasmMemInv_false hbuf₂ hdj₂ (hw_len ▸ hw3456) (canonWorkInit_length ρ₂ w₂)
  have hs1 := same_placement_wasm_scalar_eq (carve := false) hv haux hsub hacyc hext hexits hwf
    hnm hmem hty hfEntry hnd hops_g hbuf₁ hdj₁ hsh hfl0
    (by simp only [Bool.false_eq_true, ↓reduceIte, List.take_length, List.drop_length,
          List.append_nil]; exact hinv₁)
  have hs2 := same_placement_wasm_scalar_eq (carve := false) hv haux hsub hacyc hext hexits hwf
    hnm hmem hty hfEntry hnd hops_g hbuf₂ hdj₂ (hw_len ▸ hsh) hfl0
    (by simp only [Bool.false_eq_true, ↓reduceIte, List.take_length, List.drop_length,
          List.append_nil]; exact hinv₂)
  simp only [↓reduceIte, Bool.false_eq_true, List.take_length, List.drop_length,
    List.append_nil] at hs1 hs2
  have hrel0_raw := memRel_canonWorkInit hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456 hscal
  have hrel0 : MemRel kissatRelocCfg
      (vibesatPlacementOfBuffers false inPtr₁ workPtr₁ cnfBytes.length w₁.length)
      (vibesatPlacementOfBuffers false inPtr₂ workPtr₂ cnfBytes.length w₁.length)
      ((cnfBytes.At inPtr₁).union (wC₁.At workPtr₁))
      ((cnfBytes.At inPtr₂).union (wC₂.At workPtr₂)) :=
    memRel_kissat_lift_012 (p₁ := ρ₁) (p₂ := ρ₂)
      (eq_of_lt3 rfl rfl rfl) (eq_of_lt3 rfl rfl rfl) (eq_of_lt3 rfl rfl rfl)
      (eq_of_lt3 rfl rfl (congrArg (· - 3456) hw_len.symm)) hrel0_raw
  have hrel_v := memRel_vibesat_false_of_kissat hbuf₁ hdj₁ (hw_len ▸ hbuf₂) (hw_len ▸ hdj₂)
    hw3456 hrel0
  have hc_rel := vibesat_solve_bytes_wasm_reloc_canon (carve := false) (fuel := fuel) hv haux hsub
    hacyc hext hexits hwf hnm hmem hty hfEntry hnd hg_tbl_dom hg_disj_tbl hGuestChk hbuf₁ hdj₁
    (hw_len ▸ hbuf₂) (hw_len ▸ hdj₂) hsh hrel_v hinv₁ (by rw [hw_len]; exact hinv₂)
  simp only [↓reduceIte, Bool.false_eq_true] at hc_rel
  rcases hs1 with ⟨hr1, hm1_iw, wA1, wC1_o, hwA1_l, hwC1_l, hmA1, hmC1, hsc1⟩
  rcases hs2 with ⟨hr2, hm2_iw, wA2, wC2_o, hwA2_l, hwC2_l, hmA2, hmC2, hsc2⟩
  rcases hc_rel with ⟨hrc, _, wD1, wD2, hwD1_l, hwD2_l, hmD1, hmD2, hscD, hmodD⟩
  have hresC2 : detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 w₁.length,
        fuel, 0#64, ()) ((cnfBytes.At inPtr₂).union (wC₂.At workPtr₂)) =
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 w₂.length,
        fuel, 0#64, ()) ((cnfBytes.At inPtr₂).union (wC₂.At workPtr₂)) :=
    congrArg (fun n => detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 n, fuel, 0#64, ())
      ((cnfBytes.At inPtr₂).union (wC₂.At workPtr₂))) hw_len
  have hrc' : _ = _ := hrc.trans (congrArg Prod.fst hresC2)
  have hmD2' : (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wD2) _ :=
    (congrArg Prod.snd hresC2) ▸ hmD2
  exact vibesat_combine_wasm_reloc hw_len hbuf₁.work_fit hbuf₂.work_fit hr1 hr2 hrc'
    (fun h10 => hm1_iw (vibesat_solve_bytes_wasm_ne0_implies_init_ne0 hv haux hsub hacyc hext
      hexits hwf hnm hmem hty hfEntry hnd hops_g hbuf₁ hw3456 hfl0 (by rw [h10]; decide)))
    (fun h10 => hm2_iw (vibesat_solve_bytes_wasm_ne0_implies_init_ne0 hv haux hsub hacyc hext
      hexits hwf hnm hmem hty hfEntry hnd hops_g hbuf₂ (hw_len ▸ hw3456) hfl0
      (by rw [← congrArg Prod.fst (hr1.trans (hrc'.trans hr2.symm)), h10]; decide)))
    hwA1_l hwC1_l hwA2_l hwC2_l hwD1_l hwD2_l hmA1 hmC1 hmA2 hmC2 hmD1 hmD2' hsc1 hsc2 hscD hmodD

private theorem kissatDimacs_hdr_scalar_eq {d₁ d₂ : KissatDimacs} {off : Nat}
    (hd_eq : d₁.mv = d₂.mv ∧ d₁.nc = d₂.nc ∧ d₁.val = d₂.val)
    (hlo : 2304 ≤ off) (hhi : off < 2336) (hsc : isKissatScalarOff off = true) :
    d₁.toBytes[off - 2304]? = d₂.toBytes[off - 2304]? := by
  have hno2320 : ¬(2320 ≤ off ∧ off < 2328) := fun ⟨h1, h2⟩ => by
    have h16 : 16 ≤ off - 2304 := Nat.le_sub_of_add_le' h1
    have hq : (off - 2304) / 8 = 2 := by
      rw [← Nat.add_sub_of_le h16]
      exact div8_add_lt (q := 2) (sub_lt_of_lt_add h16 (sub_lt_of_lt_add hlo h2))
    have hb : (2304 ≤ off && off < 3456) = true := by
      rw [decide_eq_true hlo, decide_eq_true (Nat.lt_trans hhi (by decide : 2336 < 3456))]; rfl
    simp only [isKissatScalarOff, hb, ↓reduceIte, hq] at hsc
    exact Bool.noConfusion ((by decide : (!kissatHdrPtrSlots.contains 2) = false) ▸ hsc)
  have hslice_eq : ∀ base (hs : (d₁.toBytes.drop base).take 8 = (d₂.toBytes.drop base).take 8),
      2304 + base ≤ off → off < 2304 + base + 8 →
      d₁.toBytes[off - 2304]? = d₂.toBytes[off - 2304]? := fun base hs hb1 hb2 => by
    have hi : off - (2304 + base) < 8 := sub_lt_of_lt_add hb1 hb2
    have hgt := congrArg (fun xs : List UInt8 => xs[off - (2304 + base)]?) hs
    rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop,
      List.getElem?_drop, ← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' hb1)] at hgt
    exact hgt
  rcases (Nat.lt_or_ge off 2320).elim Or.inl
      fun h1 => Or.inr (Nat.le_of_not_lt fun h2 => hno2320 ⟨h1, h2⟩) with hlo' | hhi'
  · by_cases h8 : off < 2312
    · exact hslice_eq 0 (by
        rw [List.drop_zero, List.drop_zero, KissatDimacs.slice_mv d₁, KissatDimacs.slice_mv d₂,
          hd_eq.1]) hlo h8
    · exact hslice_eq 8 ((KissatDimacs.slice_nc d₁).trans (congrArg (fun x : BitVec 64 =>
        Int.toBytes 8 x.toInt) hd_eq.2.1 |>.trans (KissatDimacs.slice_nc d₂).symm))
        (Nat.le_of_not_lt h8) hlo'
  · exact hslice_eq 24 ((KissatDimacs.slice_val d₁).trans (congrArg (fun x : BitVec 64 =>
      Int.toBytes 8 x.toInt) hd_eq.2.2 |>.trans (KissatDimacs.slice_val d₂).symm)) hhi' hhi

private theorem vibesat_post_carve_scalar_eq {workPtr₁ workPtr₂ : BitVec 64}
    {wInit₁ wInit₂ wPost₁ wPost₂ : List UInt8}
    (hw_len : wInit₁.length = wInit₂.length) (h1m : 1048576 ≤ wInit₁.length)
    (hwPost1_l : wPost₁.length = wInit₁.length) (hwPost2_l : wPost₂.length = wInit₂.length)
    (hscal_in : kissatScalarBytesEq wInit₁ wInit₂)
    (hhdr_sc : ∀ off, 2304 ≤ off → off < 2336 → isKissatScalarOff off = true →
      wPost₁[off]? = wPost₂[off]?)
    (hkeep1 : ∀ off, off < wInit₁.length →
      (off < 2304 ∨ 2336 ≤ off ∧
        (¬(vibesatWasmMemOff wInit₁.length ≤ off ∧ off < vibesatWasmMemOff wInit₁.length + 16384) ∧
         ¬(vibesatVmBaseOff wInit₁.length ≤ off ∧ off < vibesatVmBaseOff wInit₁.length + 24))) →
      wPost₁[off]? = wInit₁[off]?)
    (hkeep2 : ∀ off, off < wInit₂.length →
      (off < 2304 ∨ 2336 ≤ off ∧
        (¬(vibesatWasmMemOff wInit₂.length ≤ off ∧ off < vibesatWasmMemOff wInit₂.length + 16384) ∧
         ¬(vibesatVmBaseOff wInit₂.length ≤ off ∧ off < vibesatVmBaseOff wInit₂.length + 24))) →
      wPost₂[off]? = wInit₂[off]?)
    (hzero1 : (wPost₁.drop (vibesatWasmMemOff wInit₁.length)).take 16384 = List.replicate 16384 0)
    (hzero2 : (wPost₂.drop (vibesatWasmMemOff wInit₂.length)).take 16384 = List.replicate 16384 0)
    (hvm_1 : (wPost₁.drop (vibesatVmBaseOff wInit₁.length)).take 24 =
      Int.toBytes 8 (workPtr₁ + BitVec.ofNat 64 (vibesatWasmMemOff wInit₁.length)).toInt ++
      Int.toBytes 8 (vibesatWasmBytes wInit₁.length) ++
      Int.toBytes 8 (vibesatWasmBytes wInit₁.length))
    (hvm_2 : (wPost₂.drop (vibesatVmBaseOff wInit₂.length)).take 24 =
      Int.toBytes 8 (workPtr₂ + BitVec.ofNat 64 (vibesatWasmMemOff wInit₂.length)).toInt ++
      Int.toBytes 8 (vibesatWasmBytes wInit₂.length) ++
      Int.toBytes 8 (vibesatWasmBytes wInit₂.length)) :
    vibesatScalarBytesEq wPost₁ wPost₂ := by
  let ka := vibesatWasmMemOff wInit₁.length; let offV := vibesatVmBaseOff wInit₁.length
  refine ⟨by rw [hwPost1_l, hwPost2_l, hw_len], fun off hoff hsc => ?_⟩
  rw [hwPost1_l] at hoff
  have hno_vm0 : ¬(offV ≤ off ∧ off < offV + 8) := fun ⟨ha, hb⟩ => by
    unfold isVibesatScalarOff at hsc; rw [hwPost1_l] at hsc
    rw [decide_eq_true h1m, decide_eq_true ha, decide_eq_true hb,
      Bool.and_self, Bool.and_self, Bool.not_true, Bool.and_false] at hsc
    cases hsc
  by_cases h2304 : off < 2304
  · rw [hkeep1 off hoff (.inl h2304), hkeep2 off (hw_len ▸ hoff) (.inl h2304)]
    exact hscal_in.2 off hoff ((Bool.and_eq_true _ _).mp hsc).1
  · by_cases h2336 : off < 2336
    · exact hhdr_sc off (Nat.le_of_not_lt h2304) h2336 ((Bool.and_eq_true _ _).mp hsc).1
    · by_cases hzw : ka ≤ off ∧ off < ka + 16384
      · have hiw : off - ka < 16384 := sub_lt_of_lt_add hzw.1 hzw.2
        have h1 := congrArg (fun xs : List UInt8 => xs[off - ka]?) hzero1
        rw [← hw_len] at hzero2
        have h2 := congrArg (fun xs : List UInt8 => xs[off - ka]?) hzero2
        rw [List.getElem?_take_of_lt hiw, List.getElem?_drop, Nat.add_sub_of_le hzw.1] at h1 h2
        exact h1.trans h2.symm
      · by_cases hvmr : offV ≤ off ∧ off < offV + 24
        · have hi1 : 8 ≤ off - offV :=
            Nat.le_sub_of_add_le' (Nat.le_of_not_lt fun h => hno_vm0 ⟨hvmr.1, h⟩)
          have hi2 : off - offV < 24 := sub_lt_of_lt_add hvmr.1 hvmr.2
          let iVm := off - offV
          rw [← hw_len] at hvm_2
          have hvm_eq_tail :
              ((wPost₁.drop offV).take 24)[iVm]? = ((wPost₂.drop offV).take 24)[iVm]? := by
            rw [hvm_1, hvm_2, List.append_assoc, List.append_assoc,
              List.getElem?_append_right (by rw [Int.toBytes_length]; exact hi1)]
            symm
            rw [List.getElem?_append_right (by rw [Int.toBytes_length]; exact hi1),
              Int.toBytes_length, Int.toBytes_length]
          rw [List.getElem?_take_of_lt hi2, List.getElem?_take_of_lt hi2,
            List.getElem?_drop, List.getElem?_drop, Nat.add_sub_of_le hvmr.1] at hvm_eq_tail
          exact hvm_eq_tail
        · have hge := Nat.le_of_not_lt h2336
          rw [hkeep1 off hoff (.inr ⟨hge, hzw, hvmr⟩),
            hkeep2 off (hw_len ▸ hoff) (.inr ⟨hge, by rw [← hw_len]; exact hzw,
              by rw [← hw_len]; exact hvmr⟩)]
          exact hscal_in.2 off hoff ((Bool.and_eq_true _ _).mp hsc).1

private theorem spliceBytes_eq_of_kissatScalarBytesEq {w₁ w₂ : List UInt8}
    {d₁ d₂ : KissatDimacs} (h3456 : 3456 ≤ w₁.length) (hscal : kissatScalarBytesEq w₁ w₂)
    (hd_eq : d₁.mv = d₂.mv ∧ d₁.nc = d₂.nc ∧ d₁.val = d₂.val) :
    kissatScalarBytesEq (spliceBytes w₁ 2304 d₁.toBytes) (spliceBytes w₂ 2304 d₂.toBytes) := by
  have hw_len := hscal.1
  have h2304₁ := le_2304 h3456; have h2304₂ : 2304 ≤ w₂.length := hw_len ▸ h2304₁
  have h2336₁ : 2304 + d₁.toBytes.length ≤ w₁.length := by
    rw [KissatDimacs.toBytes_length]; exact le_2336 h3456
  have h2336₂ : 2304 + d₂.toBytes.length ≤ w₂.length := by
    rw [KissatDimacs.toBytes_length, ← hw_len]; exact le_2336 h3456
  have hl1 := spliceBytes_length h2336₁; have hl2 := spliceBytes_length h2336₂
  refine ⟨by rw [hl1, hl2, hw_len], fun off hoff hsc => ?_⟩
  rw [hl1] at hoff
  by_cases hlt : off < 2304
  · rw [spliceBytes_get?_lt h2304₁ hlt, spliceBytes_get?_lt h2304₂ hlt]; exact hscal.2 off hoff hsc
  · by_cases hge : 2336 ≤ off
    · rw [spliceBytes_get?_ge h2336₁ (by rw [KissatDimacs.toBytes_length]; exact hge),
        spliceBytes_get?_ge h2336₂ (by rw [KissatDimacs.toBytes_length]; exact hge)]
      exact hscal.2 off hoff hsc
    · have hlo := Nat.le_of_not_lt hlt; have hhi := Nat.lt_of_not_le hge
      rw [spliceBytes_get?_mid h2304₁ hlo (by rw [KissatDimacs.toBytes_length]; exact hhi),
        spliceBytes_get?_mid h2304₂ hlo (by rw [KissatDimacs.toBytes_length]; exact hhi)]
      exact kissatDimacs_hdr_scalar_eq hd_eq hlo hhi hsc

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
  have h2336 := le_2336 hw3456
  have hpre_l : wPre.length = 2304 := List.length_take_of_le (le_2304 hw3456)
  have hwd_l : wD.length = 32 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h2336)
  have hre_l : wRest.length = wa.length - 2336 := List.length_drop
  have hw_app : wPre ++ wD ++ wRest = wa := by
    have h1 := List.take_append_drop 2304 wa
    have h2 := List.take_append_drop 32 (wa.drop 2304)
    rw [List.drop_drop] at h2; dsimp only [wPre, wD, wRest]; rw [List.append_assoc, h2, h1]
  have hwa_le64 : wa.length ≤ 2 ^ 64 := Nat.le_of_lt (lt_of_add_lt_right hfit_w)
  have hdj_cw : (cnfBytes.At inPtr).inter (wa.At workPtr) = ∅ :=
    bytes_At_inter_empty hfit_c hfit_w hdj
  have hm_sep : (bytes inPtr cnfBytes ⋆ bytes workPtr wa)
      ((cnfBytes.At inPtr).union (wa.At workPtr)) :=
    sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
  have hm_sp : (bytes inPtr cnfBytes ⋆ bytes workPtr wPre ⋆ bytes (workPtr + 2304#64) wD ⋆
      bytes (workPtr + 2336#64) wRest) ((cnfBytes.At inPtr).union (wa.At workPtr)) := by
    conv at hm_sep => lhs; rhs; rw [← hw_app]
    rw [bytes_append_sep_bnd (by rw [List.length_append, hpre_l, hwd_l])
        (by rw [List.length_append, hpre_l, hwd_l, hre_l, Nat.add_sub_of_le h2336]; exact hwa_le64),
      bytes_append_sep_bnd hpre_l
        (by rw [hpre_l, hwd_l]; exact Nat.le_trans h2336 hwa_le64)] at hm_sep
    rw [show BitVec.ofNat 64 2304 = 2304#64 from rfl,
      show BitVec.ofNat 64 (2304 + 32) = 2336#64 from rfl, ← sep_assoc, ← sep_assoc] at hm_sep
    exact hm_sep
  obtain ⟨d, hd_eq⟩ := KissatDimacs.of_region (⟨wD, hwd_l, rfl⟩ : region (workPtr + 2304#64) 32 _)
  have hd_eq' : Eq (d.At (workPtr + 2304#64)) = bytes (workPtr + 2304#64) wD := by
    change Eq (d.toBytes.At _) = Eq (wD.At _); congr 1
  have hm_d_out : ((bytes inPtr cnfBytes ⋆ Eq (d.At (workPtr + 2304#64))) ⋆
      (bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wRest))
      ((cnfBytes.At inPtr).union (wa.At workPtr)) := by
    rw [hd_eq', ← sep_mid_out]; exact hm_sp
  rcases sep_iff.mp hm_d_out with ⟨ma, mb, hu, hdj_ab, hma, hmb⟩
  rcases sep_iff.mp hma with ⟨_, _, hu_a, _, rfl, rfl⟩
  rcases sep_iff.mp hmb with ⟨_, _, hu_b, _, rfl, rfl⟩
  refine ⟨d, by rw [← hu_a, ← hu_b] at hu; exact hu.symm,
    by rw [← hu_a, ← hu_b] at hdj_ab; exact hdj_ab, hm_d_out, fun off hoff => ?_⟩
  have h1 := congrArg (fun m : Mem 64 => m.get? (workPtr + 2304#64 + BitVec.ofNat 64 off)) hd_eq
  have hoff64 : off < 2 ^ 64 := Nat.lt_trans hoff (by decide : 32 < 2 ^ 64)
  change (d.toBytes.At _).get? _ = (wD.At _).get? _ at h1
  rw [get?_At_idx d.toBytes _ off hoff64 (by rw [KissatDimacs.toBytes_length]; decide),
    get?_At_idx wD _ off hoff64 (by rw [hwd_l]; decide)] at h1
  rw [h1]; dsimp only [wD]; rw [List.getElem?_take_of_lt hoff, List.getElem?_drop]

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
  have h2336 : 2304 + d'.toBytes.length ≤ wa.length := by
    rw [KissatDimacs.toBytes_length, hwal]; exact le_2336 hw3456
  have hws_l : ws.length = wlen := by rw [spliceBytes_length h2336, hwal]
  have hsp_ws : bytes workPtr ws =
      (bytes workPtr (wa.take 2304) ⋆ Eq (d'.At (workPtr + 2304#64)) ⋆
        bytes (workPtr + 2336#64) (wa.drop 2336)) := by
    rw [spliceBytes_sep (hwal ▸ hfit_w) h2336, KissatDimacs.toBytes_length]; rfl
  have hdj_ws := bytes_At_inter_empty hfit_c (hws_l ▸ hfit_w) (hws_l ▸ hdj)
  have hsep_ws : ((bytes inPtr cnfBytes ⋆ Eq (d'.At (workPtr + 2304#64))) ⋆
      (bytes workPtr (wa.take 2304) ⋆ bytes (workPtr + 2336#64) (wa.drop 2336)))
      ((cnfBytes.At inPtr).union (ws.At workPtr)) := by
    have hm0 : (bytes inPtr cnfBytes ⋆ bytes workPtr ws)
        ((cnfBytes.At inPtr).union (ws.At workPtr)) :=
      sep_iff.mpr ⟨_, _, rfl, hdj_ws, rfl, rfl⟩
    rw [hsp_ws, ← sep_assoc, ← sep_assoc, sep_mid_out] at hm0; exact hm0
  rcases sep_iff.mp hsep_ws with ⟨_, _, hu_x, _, hma_x, hmb_x⟩
  rcases sep_iff.mp hma_x with ⟨_, _, hu_a, _, rfl, rfl⟩
  rcases sep_iff.mp hmb_x with ⟨_, _, hu_b, _, rfl, rfl⟩
  rw [hu_a, hu_b, hu_x]

private theorem parseHeader_none_hdr_eq {w wC : List UInt8}
    (hw3456 : 3456 ≤ w.length) (hsc_c : kissatScalarBytesEq w wC) {d0 dC : KissatDimacs}
    (hd0_bytes : ∀ off < 32, d0.toBytes[off]? = w[2304 + off]?)
    (hdC_bytes : ∀ off < 32, dC.toBytes[off]? = wC[2304 + off]?) :
    d0.mv = dC.mv ∧ d0.nc = dC.nc ∧ d0.val = dC.val := by
  have hslice : ∀ q, q < 4 → (!kissatHdrPtrSlots.contains q) = true →
      (d0.toBytes.drop (8 * q)).take 8 = (dC.toBytes.drop (8 * q)).take 8 := fun q hq4 hnq => by
    apply List.ext_getElem?; intro i
    by_cases hi : i < 8
    · have hqi32 : 8 * q + i < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (8 * q))
        (Nat.mul_succ 8 q ▸ Nat.mul_le_mul_left 8 hq4)
      have hoff_lt : 2304 + (8 * q + i) < w.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi32 2304) (le_2336 hw3456)
      rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop,
        List.getElem?_drop, hd0_bytes _ hqi32, hdC_bytes _ hqi32]
      apply hsc_c.2 _ hoff_lt
      unfold isKissatScalarOff
      have hb : (2304 ≤ 2304 + (8 * q + i) && 2304 + (8 * q + i) < 3456) = true := by
        rw [decide_eq_true (Nat.le_add_right 2304 _),
          decide_eq_true (Nat.lt_trans (Nat.add_lt_add_left hqi32 2304) (by decide : 2336 < 3456))]
        rfl
      simp only [hb, ↓reduceIte, Nat.add_sub_cancel_left, div8_add_lt hi]; exact hnq
    · have hle : ∀ d : KissatDimacs, ((d.toBytes.drop (8 * q)).take 8).length ≤ i := fun _ =>
        Nat.le_trans (List.length_take_le _ _) (Nat.le_of_not_lt hi)
      rw [List.getElem?_eq_none (hle d0), List.getElem?_eq_none (hle dC)]
  exact dimacs_eq_mv_nc_val_of_bytes
    (by have h0 := hslice 0 (by decide) (by decide)
        rw [Nat.mul_zero, List.drop_zero, List.drop_zero] at h0; exact h0)
    (hslice 1 (by decide) (by decide)) (hslice 3 (by decide) (by decide))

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
  obtain ⟨dC, hmC_sp, hdjC_sp, _, hdC_bytes⟩ := split_at_d_ext hbuf.in_fit
    (by rw [hwc_l]; exact hbuf.work_fit) (by rw [hwc_l]; exact hdj) (by rw [hwc_l]; exact hw3456)
  have hd_mv_eq := parseHeader_none_hdr_eq hw3456 hsc_c hd0_bytes hdC_bytes
  have hfit_d := workPtr_add_2304_fit32 hbuf.work_fit hw3456
  have hdj_d := disjointBytes_sub_hdr hdj hw3456 hbuf.work_fit
  obtain ⟨ok, ma', mb', ⟨f1, h1⟩, ⟨f2, h2⟩, hcases⟩ :=
    parseHeader_cur_lockstep hbuf.in_fit hfit_d hdj_d hd_mv_eq.1 hd_mv_eq.2.1 hd_mv_eq.2.2
  have hok_f := parseHeader_cur_lockstep_false hbuf.in_fit hfit_d hdj_d hph h1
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
    rw [← hma'_eq] at hsp1; rw [← hma'_eq, hma_mb] at hsp2
    have h2336 : 2304 + d'.toBytes.length ≤ w.length := by
      rw [KissatDimacs.toBytes_length]; exact le_2336 hw3456
    exact ⟨f1, f2, spliceBytes w 2304 d'.toBytes, spliceBytes wC 2304 d'.toBytes,
      spliceBytes_length h2336, by rw [spliceBytes_length (by rw [hwc_l]; exact h2336), hwc_l],
      spliceBytes_eq_of_kissatScalarBytesEq hw3456 hsc_c ⟨rfl, rfl, rfl⟩,
      interpFn_congr_m hm0_sp.symm hsp1 h1_f, interpFn_congr_m hmC_sp.symm hsp2 h2_f⟩

private theorem parseHeader_lockstep :
    FnRelocLockstep kissatRelocCfg kissatModule Src.Dimacs.fns[5]
      (mkSig [kInPtr, kInPtr, kHdr] [kScal]) :=
  kissat_fnRelocLockstep fnMem_parseHeader (by t_kernel_rfl)

private theorem parseHeader_reloc_no_ub {inPtr₁ workPtr₁ : BitVec 64}
    {cnfBytes wC₁ : List UInt8} {wlen fC₁ : Nat} {dC₁ : KissatDimacs}
    (hin_fit : inPtr₁.toNat + cnfBytes.length < 2 ^ 64)
    (hV₁ : ValidPlacement kissatRelocCfg (placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wlen))
    (hsepC1 : (bytes inPtr₁ cnfBytes ⋆ Eq (dC₁.At (workPtr₁ + 2304#64)) ⋆
      (bytes workPtr₁ (wC₁.take 2304) ⋆ bytes (workPtr₁ + 2336#64) (wC₁.drop 2336)))
      ((cnfBytes.At inPtr₁).union (wC₁.At workPtr₁)))
    (hph : Ref.parseHeader cnfBytes = none)
    {ρ : Placement} {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    (hV : ValidPlacement kissatRelocCfg ρ)
    (hsz' : ∀ r < kissatRelocCfg.numRegions,
      (placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wlen).size r = ρ.size r)
    (ha' : TupValRel kissatRelocCfg (placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wlen) ρ
      [kInPtr, kInPtr, kHdr] [i64, i64, i64]
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length, workPtr₁ + 2304#64, ()) xs)
    (hm' : MemRel kissatRelocCfg (placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wlen) ρ
      ((cnfBytes.At inPtr₁).union (wC₁.At workPtr₁)) m) :
    interpFn kissatModule fC₁ Src.Dimacs.fns[5] xs m ≠ .ub := by
  let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wlen
  rcases xs with ⟨c, e, d, ⟨⟩⟩
  rcases ha' with ⟨⟨_, _, offc, _, hoffc2, hc1, hc2⟩, ⟨_, _, offe, _, hoffe2, he1, he2⟩,
    ⟨_, o, hlo, hhi, _, _, _, hd_eq⟩, _⟩
  have ho : o = 2304 := Nat.le_antisymm hhi hlo; subst ho
  have hoffc0 : offc = 0 := by
    have hn := congrArg BitVec.toNat hc1
    rw [show ρ₁.base 0 = inPtr₁ from rfl,
      bv64_toNat_add_ofNat (add_lt_of_le hin_fit hoffc2)] at hn
    exact Nat.add_left_cancel (Nat.add_zero inPtr₁.toNat ▸ hn.symm)
  subst hoffc0
  have hsz0 : ρ₁.size 0 = ρ.size 0 := hsz' 0 (by decide)
  have hc_base : c = ρ.base 0 := by rw [hc2, BitVec.add_zero]
  have hce_fit : c.toNat + cnfBytes.length < 2 ^ 64 := by
    rw [hc_base, show cnfBytes.length = ρ.size 0 from hsz0]
    exact lt_of_add_lt_left (hV.fits 0 (by decide))
  have hoffc_e : offe = cnfBytes.length := by
    have hn := congrArg BitVec.toNat he1
    rw [show ρ₁.base 0 = inPtr₁ from rfl, bv64_toNat_add_ofNat hin_fit,
      bv64_toNat_add_ofNat (add_lt_of_le hin_fit hoffe2)] at hn
    exact (Nat.add_left_cancel hn).symm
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
      Eq ({ dC₁ with cur := dC₁.cur + ρ₁.delta ρ 0 }.At d) ⋆ Eq rf2b) m := by
    rw [sep_assoc]; exact sep_mono_r (fun _ hx => hx ▸ hm2b) hm2a
  have hwp_ρ : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool] (c, e, d, ()) m
      (fun _ _ => True) (fun _ _ _ _ => False) :=
    fullEnv_has_parse_header _ _ _ _
      ⟨{ dC₁ with cur := dC₁.cur + ρ₁.delta ρ 0 }, cnfBytes, Eq rf2b,
        he_eq, hce_fit, hm2_comb, by rw [hph]; exact fun _ _ _ => trivial⟩
  exact full_moduleOk.interpFn_not_ub rfl fnMem_parseHeader hwp_ρ fC₁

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
  have hw2_3456 : 3456 ≤ wInit₂.length := hw_len ▸ hw3456
  obtain ⟨f₁, fC₁, wA₁, wAC₁, hwA1_l, hwAC1_l, hsc1, h1, hC1⟩ :=
    parseHeader_none_one_side hbuf₁ hdj₁ hw3456 hph
  obtain ⟨f₂, fC₂, wA₂, wAC₂, hwA2_l, hwAC2_l, hsc2, h2, hC2⟩ :=
    parseHeader_none_one_side hbuf₂ hdj₂ hw2_3456 hph
  let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wInit₁.length
  let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₂.length
  have hV₁ := placementOfBuffers_valid hbuf₁ hdj₁ hw3456
  have hV₂ := placementOfBuffers_valid hbuf₂ hdj₂ hw2_3456
  have hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r :=
    eq_of_lt3 rfl rfl (congrArg (· - 3456) hw_len)
  have hrel := memRel_canonWorkInit hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456 hscal
  let wC₁ := canonWorkInit ρ₁ wInit₁
  have hwc1_l : wC₁.length = wInit₁.length := canonWorkInit_length _ _
  obtain ⟨dC₁, _, _, hsepC1, _⟩ := split_at_d_ext hbuf₁.in_fit
    (by rw [hwc1_l]; exact hbuf₁.work_fit) (by rw [hwc1_l]; exact hdj₁)
    (by rw [hwc1_l]; exact hw3456)
  have hargs : TupValRel kissatRelocCfg ρ₁ ρ₂ [kInPtr, kInPtr, kHdr] [i64, i64, i64]
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length, workPtr₁ + 2304#64, ())
      (inPtr₂, inPtr₂ + BitVec.ofNat 64 cnfBytes.length, workPtr₂ + 2304#64, ()) :=
    ⟨⟨by decide, by decide, 0, Nat.zero_le _, Nat.zero_le _,
        (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩,
     ⟨by decide, by decide, cnfBytes.length, Nat.zero_le _, Nat.le_refl _, rfl, rfl⟩,
     ⟨by decide, 2304, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl _,
        Nat.le_trans (by decide : 2304 ≤ 3456) (Nat.le_add_right _ _), rfl, rfl⟩, trivial⟩
  obtain ⟨r₂_ph, m₂_ph, hrun2_fn, _, _, _, hmem_ph⟩ :=
    Fn.detOutcome_reloc_any_valid parseHeader_lockstep hV₁ hV₂ hsz
      (placementOfBuffers_relocMidFit hbuf₁ hw3456) kissatRelocCfg_fieldRangesScalar
      (by decide) (by decide) hargs hrel hC1
      (fun _ _ _ hV hsz' ha' hm' =>
        parseHeader_reloc_no_ub hbuf₁.in_fit hV₁ hsepC1 hph hV hsz' ha' hm')
  rw [(interpFn_ok_eq hrun2_fn hC2).2] at hmem_ph
  have mk_w : ∀ {ip wp : BitVec 64} {wA : List UInt8} {n : Nat},
      ip.toNat + cnfBytes.length < 2 ^ 64 → wp.toNat + n < 2 ^ 64 →
      DisjointBytes ip cnfBytes.length wp n → wA.length = n →
      (bytes wp wA ⋆ bytes ip cnfBytes) ((cnfBytes.At ip).union (wA.At wp)) :=
    fun h1 h2 h3 hl => sep_comm (bytes _ _) (bytes _ _) ▸
      sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty h1 (hl.symm ▸ h2) (hl.symm ▸ h3), rfl, rfl⟩
  have hscC := kissatScalarBytesEq_of_memRel hbuf₁ (hw_len ▸ hbuf₂) hw3456 hwAC1_l
    (hwAC2_l.trans hw_len.symm) (by rw [← hw_len] at hmem_ph; exact hmem_ph)
    (mk_w hbuf₁.in_fit hbuf₁.work_fit hdj₁ hwAC1_l) (mk_w hbuf₂.in_fit hbuf₂.work_fit hdj₂ hwAC2_l)
  exact ⟨f₁, f₂, wA₁, wA₂, hwA1_l, hwA2_l,
    kissatScalarBytesEq_trans hsc1 (kissatScalarBytesEq_trans hscC (kissatScalarBytesEq_symm hsc2)),
    h1, h2⟩

/-! ## 4. Full Top-Level `vibesat_solve_bytes_reloc` -/

public theorem vibesat_solve_bytes_reloc {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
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
      (cnfLen := cnfBytes.length) (wlen := wInit₁.length) (m := m₁) hv haux hsub hacyc hext
      hexits hwf hnm hmem hty hfEntry hnd hops_g
      (hearly.elim .inl fun h => .inr ⟨hm8 _ hbuf₁.workAlign64, h⟩)
    have hr2 := vibesat_solve_bytes_early_eq (cnfPtr := inPtr₂) (workPtr := workPtr₂)
      (cnfLen := cnfBytes.length) (wlen := wInit₂.length) (m := m₂) hv haux hsub hacyc hext
      hexits hwf hnm hmem hty hfEntry hnd hops_g
      (hearly.elim .inl fun h => .inr ⟨hm8 _ hbuf₂.workAlign64, hw_len ▸ h⟩)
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
        vibesat_solve_bytes_wasm_false_of_kissatScalar hv haux hsub hacyc hext hexits hwf hnm hmem
          hty hfEntry hnd hops_g hg_tbl_dom hg_disj_tbl hGuestChk
          (hw1 ▸ hbuf₁) (hw1 ▸ hdj₁) (hw2 ▸ hbuf₂) (hw2 ▸ hdj₂) (hw1 ▸ hw_ge) hfl0 hscA
      refine ⟨by rw [hs1, hs2]; exact hr_rel, wO₁, wO₂, hl1.trans hw1, hl2.trans hw2,
        by rw [hs1]; exact hm1, by rw [hs2]; exact hm2, hsc,
        fun h10 => hmod (by rw [← hs1]; exact h10)⟩
    have mk_inv_false : ∀ (inPtr workPtr : BitVec 64) {w : List UInt8}
        (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length w.length)
        (hdj : DisjointBytes inPtr cnfBytes.length workPtr w.length) (hw3 : 3456 ≤ w.length),
        let a := (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 w.length,
          fuel, 0#64, ())
        let m := (cnfBytes.At inPtr).union (w.At workPtr)
        let r := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm a m
        ∃ f_w, interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm a m =
          .ok r.1 r.2 := fun inPtr workPtr _ hbuf hdj hw3 =>
      (vibesat_wasm_run_of_inv hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
        hops_g hbuf ⟨hw3, fun h => Bool.noConfusion h⟩ (carve := false) (fuel := fuel)
        (vibesat_wasmMemInv_false hbuf hdj hw3 rfl)).1
    by_cases hlt1m : wInit₁.length < 1048576
    · obtain ⟨_, hrun1⟩ := mk_inv_false inPtr₁ workPtr₁ hbuf₁ hdj₁ hw_ge
      obtain ⟨_, hrun2⟩ := mk_inv_false inPtr₂ workPtr₂ hbuf₂ hdj₂ (hw_len ▸ hw_ge)
      exact finish_false rfl rfl
        (vibesat_solve_bytes_step_lt1m_eq hv haux hsub hacyc hext hexits hwf hnm hmem hty
          hfEntry hnd hops_g hbuf₁ hw_ge hlt1m hfl0 hrun1)
        (vibesat_solve_bytes_step_lt1m_eq hv haux hsub hacyc hext hexits hwf hnm hmem hty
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
        have hsp1 := vibesat_solve_bytes_step_parseHeader_false hv haux hsub hacyc hext hexits hwf
          hnm hmem hty hfEntry hnd hops_g hbuf₁ h1m hfl0 hph1
          (by rw [← hwA1_l]; exact hrun1)
        have hsp2 := vibesat_solve_bytes_step_parseHeader_false hv haux hsub hacyc hext hexits hwf
          hnm hmem hty hfEntry hnd hops_g hbuf₂ (hw_len ▸ h1m) hfl0 hph2
          (by rw [← hwA2_l]; exact hrun2)
        conv at hsp1 => rhs; rw [← hwA1_l]
        conv at hsp2 => rhs; rw [← hwA2_l]
        exact finish_false hwA1_l hwA2_l hsp1 hsp2 hscA
      | some t =>
        rcases t with ⟨mv, nc, rest⟩
        obtain ⟨d'₁, wPost₁, _, _, hdmv1, hdnc1, hdval1, hwPost1_l, hkeep1, hhdr1, hvm1, hs1⟩ :=
          vibesat_solve_bytes_step_parseHeader_some hv haux hsub hacyc hext hexits hwf hnm hmem hty
            hfEntry hnd hops_g hbuf₁ hdj₁ h1m hfl0 hph
        obtain ⟨d'₂, wPost₂, _, _, hdmv2, hdnc2, hdval2, hwPost2_l, hkeep2, hhdr2, hvm2, hs2⟩ :=
          vibesat_solve_bytes_step_parseHeader_some hv haux hsub hacyc hext hexits hwf hnm hmem hty
            hfEntry hnd hops_g hbuf₂ hdj₂ (hw_len ▸ h1m) hfl0 hph
        have hhdr_sc : ∀ off, 2304 ≤ off → off < 2336 → isKissatScalarOff off = true →
            wPost₁[off]? = wPost₂[off]? := fun off hlo hhi hsc => by
          rw [hhdr1 off hlo hhi, hhdr2 off hlo hhi]
          exact kissatDimacs_hdr_scalar_eq
            ⟨hdmv1.trans hdmv2.symm, hdnc1.trans hdnc2.symm, hdval1.trans hdval2.symm⟩
            hlo hhi hsc
        cases hcarve : vibesatCarveCondBool cnfBytes wInit₁.length
        · have hcarve2 : vibesatCarveCondBool cnfBytes wInit₂.length = false := hw_len ▸ hcarve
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
            · exact hhdr_sc off (Nat.le_of_not_lt h2304) h2336 hsc
            · have hge := Nat.le_of_not_lt h2336
              rw [hkeep1 off hoff (.inr ⟨hge, .inl hcarve⟩),
                hkeep2 off (hw_len ▸ hoff) (.inr ⟨hge, .inl hcarve2⟩)]
              exact hscal_in.2 off hoff hsc
        · have hcarve2 : vibesatCarveCondBool cnfBytes wInit₂.length = true := hw_len ▸ hcarve
          obtain ⟨hzero1, hvm_1⟩ := hvm1 hcarve; obtain ⟨hzero2, hvm_2⟩ := hvm2 hcarve2
          rw [hcarve] at hs1; rw [hcarve2] at hs2; simp only [↓reduceIte] at hs1 hs2
          have hsh_i : VibesatCarveShape true wInit₁.length :=
            hcarve ▸ vibesatCarveShape_of_condBool hw_ge
          have hsh : VibesatCarveShape true wPost₁.length := hwPost1_l.symm ▸ hsh_i
          have hsh₂ : VibesatCarveShape true wPost₂.length :=
            (hwPost2_l.trans hw_len.symm).symm ▸ hsh_i
          have hsc_p := vibesat_post_carve_scalar_eq hw_len h1m hwPost1_l hwPost2_l hscal_in hhdr_sc
            (fun off ho h => hkeep1 off ho (h.elim .inl fun ⟨h1, h2⟩ => .inr ⟨h1, .inr h2⟩))
            (fun off ho h => hkeep2 off ho (h.elim .inl fun ⟨h1, h2⟩ => .inr ⟨h1, .inr h2⟩))
            hzero1 hzero2 hvm_1 hvm_2
          have hrel_t := memRel_vibesat_true_of_post (hwPost1_l ▸ hbuf₁) (hwPost1_l ▸ hdj₁)
            (hwPost2_l ▸ hbuf₂) (hwPost2_l ▸ hdj₂) (hwPost1_l.trans (hw_len.trans hwPost2_l.symm))
            (hwPost1_l ▸ h1m) hsh hsc_p
            (by rw [hwPost1_l]; exact hvm_1) (by rw [hwPost2_l]; exact hvm_2)
          rw [hwPost1_l, hwPost2_l, ← hw_len] at hrel_t
          have hinv₁ := vibesat_wasmMemInv_carve hwPost1_l h1m hsh_i hbuf₁ hdj₁ hzero1 hvm_1
          have hinv₂ := vibesat_wasmMemInv_carve (hwPost2_l.trans hw_len.symm) h1m hsh_i
            (hw_len ▸ hbuf₂) (hw_len ▸ hdj₂) (by rw [hw_len]; exact hzero2)
            (by rw [hw_len]; exact hvm_2)
          have hs1_c := same_placement_wasm_scalar_eq (carve := true) hv haux hsub hacyc hext
            hexits hwf hnm hmem hty hfEntry hnd hops_g (hwPost1_l ▸ hbuf₁) (hwPost1_l ▸ hdj₁) hsh
            hfl0 (by simp only [↓reduceIte]; rw [hwPost1_l]; exact hinv₁)
          have hs2_c := same_placement_wasm_scalar_eq (carve := true) hv haux hsub hacyc hext
            hexits hwf hnm hmem hty hfEntry hnd hops_g (hwPost2_l ▸ hbuf₂) (hwPost2_l ▸ hdj₂) hsh₂
            hfl0 (by simp only [↓reduceIte]; rw [hwPost2_l, ← hw_len]; exact hinv₂)
          have hrel_c := vibesat_solve_bytes_wasm_reloc_canon (carve := true) (fuel := fuel) hv
            haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd hg_tbl_dom hg_disj_tbl
            hGuestChk hbuf₁ hdj₁ (hw_len ▸ hbuf₂) (hw_len ▸ hdj₂) hsh_i hrel_t hinv₁ hinv₂
          simp only [↓reduceIte] at hs1_c hs2_c hrel_c hrel_t
          rw [hwPost1_l] at hs1_c; rw [hwPost2_l, ← hw_len] at hs2_c
          rcases hs1_c with ⟨hr1, hm1_iw, wA1, wC1_o, hwA1_l, hwC1_l, hmA1, hmC1, hsc1⟩
          rcases hs2_c with ⟨hr2, hm2_iw, wA2, wC2_o, hwA2_l, hwC2_l, hmA2, hmC2, hsc2⟩
          rcases hrel_c with ⟨hrc, _, wD1, wD2, hwD1_l, hwD2_l, hmD1, hmD2, hscD, hmodD⟩
          have hs2' : res₂ = detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
              (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
                BitVec.ofNat 64 (vibesatWasmMemOff wInit₁.length), fuel,
                workPtr₂ + BitVec.ofNat 64 (vibesatVmBaseOff wInit₁.length), ())
              ((cnfBytes.At inPtr₂).union (wPost₂.At workPtr₂)) := by
            dsimp only [res₂]; rw [hw_len]; exact hs2
          have hka_le : vibesatWasmMemOff wInit₁.length ≤ wInit₁.length :=
            Nat.le_trans (hsh_i.2 rfl).2.2
              (Nat.le_trans (Nat.le_add_right _ 32) (vibesatVmBaseOff_bounds h1m).2.2.1)
          have hr1' : res₁.1 = _ := (congrArg Prod.fst hs1).trans hr1
          have hr2' : res₂.1 = _ := (congrArg Prod.fst hs2').trans hr2
          exact vibesat_combine_wasm_reloc hw_len hbuf₁.work_fit hbuf₂.work_fit hr1' hr2' hrc
            (fun h10 => (congrArg Prod.snd hs1).trans (hm1_iw
              (vibesat_solve_bytes_wasm_ne0_implies_init_ne0 hv haux hsub hacyc hext hexits hwf
                hnm hmem hty hfEntry hnd hops_g (detBuffersFit_shrink hbuf₁ hka_le)
                (hsh_i.2 rfl).2.1 hfl0
                (by rw [← congrArg Prod.fst hs1, h10]; decide))))
            (fun h10 => (congrArg Prod.snd hs2').trans (hm2_iw
              (vibesat_solve_bytes_wasm_ne0_implies_init_ne0 hv haux hsub hacyc hext hexits hwf
                hnm hmem hty hfEntry hnd hops_g
                (detBuffersFit_shrink hbuf₂ (hw_len ▸ hka_le)) (hsh_i.2 rfl).2.1 hfl0
                (by rw [← congrArg Prod.fst hs2',
                        ← congrArg Prod.fst (hr1'.trans (hrc.trans hr2'.symm)), h10]; decide))))
            hwA1_l hwC1_l (hwA2_l.trans hw_len) (hwC2_l.trans hw_len) hwD1_l hwD2_l
            (by dsimp only [res₁]; rw [hs1]; exact hmA1) hmC1
            (by rw [hs2']; exact hmA2) hmC2 hmD1 hmD2 hsc1 hsc2 hscD hmodD

end LeanQbe.T.Examples.Vibesat.DetReloc
