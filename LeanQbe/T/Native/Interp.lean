module

public import LeanQbe.T.Native.InterpVM
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Machine-Free Interpreter & Soundness Bridge (`LeanQbe.T.Native.Interp`)

Pure-Lean (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`) bridge between the fast VM
in `LeanQbe.T.Native.InterpVM` and the mechanism-agnostic specification layer
`LeanQbe.T.Native.Portable`:

- `interpFlatCall` / `interpFlatCallKernel`: spec & kernel-reduction entry points.
- `interpFlatCallBA_eq_interpFlatCall`: exact equivalence between the compiled `ByteArray` VM
  and `Kraken.Mem 64` spec semantics.
- `interpFlatCall_returns`: partial soundness directly into `NativeProc.Returns`.
- `interpModule_returns`: kernel-reduction (`rfl`) soundness for `.kernelOnly` proofs (`<= std3`).
- `interpModule_exists_returns` & `nativeProc_consistent_closed`: intrinsically machine-free
  totality & consistency for closed `NativeProc`s with zero native `Realization` required.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open LeanQbe.T

/-! ## 1. Spec-Level Call Execution & `Mem 64` Output Read-Back -/

@[expose] public def readOutsMemLoop (m : Mem 64)
    (scrBufs : List (BitVec 64 × List UInt8)) (outsSpec : Array (Nat × Nat))
    (i : Nat) (acc : NativeOutputs) : Option NativeOutputs :=
  if h : i < outsSpec.size then
    match m.loadBytes (scrBufs.getD outsSpec[i].1 (0#64, [])).1 outsSpec[i].2 with
    | some bs => readOutsMemLoop m scrBufs outsSpec (i + 1) (acc.push bs)
    | none => none
  else
    some acc
termination_by outsSpec.size - i

/-- Read back `outsSpec` byte slices from `Kraken.Mem 64`. -/
@[expose] public def readOutsMem (m : Mem 64)
    (scrBufs : List (BitVec 64 × List UInt8)) (outsSpec : Array (Nat × Nat)) :
    Option NativeOutputs :=
  readOutsMemLoop m scrBufs outsSpec 0 (Array.emptyWithCapacity outsSpec.size)

/-- Spec-level `Kraken.Mem 64` / `List`-stack module call interpreter. -/
@[expose] public def interpFlatCall (fm : FlatModule) (fn : Sym) (abi : NativeAbi)
    (ins : NativeInputs) (fuel : Nat) : InterpCallResult :=
  if abi.wellFormed ins.size && arenaFitsList ins abi.scratch then
    match lookupFnLinear fm fn (nativeSig abi.args.toList) [i64] with
    | some body =>
      let arena0 := ArenaMem.init (inputsToByteArrays ins) abi.scratch
      let inBufs := arena0.inBufs ins.size
      let scrBufs := arena0.scrBufs ins.size
      let args := nativeArgs inBufs scrBufs abi.args.toList
      match specInterpFlat fm fuel [] (pushTup args []) body arena0.toMem with
      | .ok rets m' =>
        match readOutsMem m' scrBufs abi.outs with
        | some outs => .ok ⟨rets.1, outs⟩
        | none => .badAbi
      | .outOfFuel => .outOfFuel
      | .ub => .ub
      | .exit _ _ _ => .ub
    | none => .badAbi
  else
    .badAbi

/-! ## 2. Output Read-Back Lemmas & `interpFlatCallBA_eq_interpFlatCall` -/

private theorem readOutsMemLoop_step (m : Mem 64)
    (scrBufs : List (BitVec 64 × List UInt8)) (outsSpec : Array (Nat × Nat))
    (i : Nat) (acc : NativeOutputs) :
    readOutsMemLoop m scrBufs outsSpec i acc =
      if h : i < outsSpec.size then
        match m.loadBytes (scrBufs.getD outsSpec[i].1 (0#64, [])).1 outsSpec[i].2 with
        | some bs => readOutsMemLoop m scrBufs outsSpec (i + 1) (acc.push bs)
        | none => none
      else some acc := by
  delta readOutsMemLoop readOutsMemLoop._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem readSlicesLoop_step (arena : ArenaMem) (numInputs : Nat)
    (reads : Array (Nat × Nat × Nat)) (i : Nat) (acc : Array ByteArray) :
    readSlicesLoop arena numInputs reads i acc =
      if h : i < reads.size then
        let (j, off, len) := reads[i]
        match arena.regions[numInputs + j]? with
        | none => none
        | some (_, ba) =>
          if _ : off + len ≤ ba.size then
            let slice := if len == 0 then ByteArray.empty else ba.extract off (off + len)
            readSlicesLoop arena numInputs reads (i + 1) (acc.push slice)
          else none
      else some acc := by
  delta readSlicesLoop readSlicesLoop._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem readOutsLoop_step (arena : ArenaMem) (numInputs : Nat)
    (outsSpec : Array (Nat × Nat)) (i : Nat) (acc : NativeOutputs) :
    readOutsLoop arena numInputs outsSpec i acc =
      if h : i < outsSpec.size then
        let (j, len) := outsSpec[i]
        match arena.regions[numInputs + j]? with
        | none => none
        | some (_, ba) =>
          if _ : len ≤ ba.size then
            let bs := if len == 0 then [] else (ba.extract 0 len).data.toList
            readOutsLoop arena numInputs outsSpec (i + 1) (acc.push bs)
          else none
      else some acc := by
  delta readOutsLoop readOutsLoop._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem readOutsMemLoop_eq_of_arenaReads (m : Mem 64)
    (scrBufs : List (BitVec 64 × List UInt8)) (outsSpec : Array (Nat × Nat))
    (outs : NativeOutputs) (hreads : ArenaReadsOuts m scrBufs outsSpec outs)
    (i : Nat) (hi : i ≤ outsSpec.size) (acc : NativeOutputs)
    (hacc_sz : acc.size = i)
    (hacc_eq : ∀ (k : Nat) (hk : k < i),
      acc[k]'(by omega) = outs[k]'(hreads.1 ▸ by omega)) :
    readOutsMemLoop m scrBufs outsSpec i acc = some outs := by
  by_cases hilt : i < outsSpec.size
  · rw [readOutsMemLoop_step, dite_true_of hilt]
    have hload := hreads.2 i hilt
    rw [hload]
    dsimp only
    refine readOutsMemLoop_eq_of_arenaReads m scrBufs outsSpec outs hreads (i + 1) (by omega)
      (acc.push (outs[i]'(hreads.1 ▸ hilt))) (by simp [hacc_sz]) (fun k hk => ?_)
    rw [Array.getElem_push]
    by_cases hki : k < i
    · rw [dite_true_of (by omega)]; exact hacc_eq k hki
    · have hkeq : k = i := by omega
      subst hkeq
      rw [dite_false_of (by omega)]
  · have heq : i = outsSpec.size := by omega
    subst heq
    rw [readOutsMemLoop_step, dite_false_of hilt, Option.some.injEq]
    apply Array.ext
    · rw [hacc_sz, hreads.1]
    · intro k hk1 _
      exact hacc_eq k (by omega)
termination_by outsSpec.size - i

public theorem readOutsMem_of_arenaReadsOuts {m : Mem 64}
    {scrBufs : List (BitVec 64 × List UInt8)} {outsSpec : Array (Nat × Nat)}
    {outs : NativeOutputs} (h : ArenaReadsOuts m scrBufs outsSpec outs) :
    readOutsMem m scrBufs outsSpec = some outs :=
  readOutsMemLoop_eq_of_arenaReads m scrBufs outsSpec outs h 0 (Nat.zero_le _) _ rfl
    (fun _ hk => nomatch hk)

private theorem readOutsMemLoop_spec (m : Mem 64)
    (scrBufs : List (BitVec 64 × List UInt8)) (outsSpec : Array (Nat × Nat))
    (i : Nat) (hi : i ≤ outsSpec.size) (acc outs : NativeOutputs) (hacc : acc.size = i)
    (hres : readOutsMemLoop m scrBufs outsSpec i acc = some outs) :
    ∃ hlen : outs.size = outsSpec.size,
      (∀ (k : Nat) (hk : k < i), outs[k]'(by omega) = acc[k]'(by omega)) ∧
      (∀ (k : Nat) (hk : k < outsSpec.size), i ≤ k →
        m.loadBytes (scrBufs.getD outsSpec[k].1 (0#64, [])).1 outsSpec[k].2 =
          some (outs[k]'(by omega))) := by
  by_cases hilt : i < outsSpec.size
  · have hstep := hres
    rw [readOutsMemLoop_step, dite_true_of hilt] at hstep
    cases hload : m.loadBytes (scrBufs.getD outsSpec[i].1 (0#64, [])).1 outsSpec[i].2 with
    | none => rw [hload] at hstep; cases hstep
    | some bs =>
      rw [hload] at hstep
      dsimp only at hstep
      obtain ⟨hlen, hpref, hsuff⟩ := readOutsMemLoop_spec m scrBufs outsSpec (i + 1) (by omega)
        (acc.push bs) outs (by simp [hacc]) hstep
      refine ⟨hlen, (fun k hk => ?_), (fun k hk hik => ?_)⟩
      · have hkacc : k < acc.size := by rw [hacc]; exact hk
        rw [hpref k (by omega), Array.getElem_push_lt hkacc]
      · by_cases hki : k = i
        · subst hki
          rw [hload, hpref k (Nat.lt_succ_self k), Array.getElem_push]
          rw [dite_false_of (by omega)]
        · exact hsuff k hk (by omega)
  · have heq : i = outsSpec.size := by omega
    subst heq
    rw [readOutsMemLoop_step, dite_false_of hilt, Option.some.injEq] at hres
    subst hres
    exact ⟨hacc, (fun _ _ => rfl), (fun _ _ _ => by omega)⟩
termination_by outsSpec.size - i

public theorem readOutsMem_spec {m : Mem 64}
    {scrBufs : List (BitVec 64 × List UInt8)} {outsSpec : Array (Nat × Nat)}
    {outs : NativeOutputs} (h : readOutsMem m scrBufs outsSpec = some outs) :
    ArenaReadsOuts m scrBufs outsSpec outs := by
  obtain ⟨hlen, _, hsuff⟩ := readOutsMemLoop_spec m scrBufs outsSpec 0 (Nat.zero_le _) _ outs
    rfl h
  exact ⟨hlen, fun k hk => hsuff k hk (Nat.zero_le _)⟩

private theorem byteArray_extract_toList_eq_extract_0 (ba : ByteArray) (len : Nat) :
    (ba.extract 0 (0 + len)).data.toList = (ba.extract 0 len).data.toList := by
  simp

private theorem readSlicesLoop_outs_eq_readOutsLoop (arena : ArenaMem) (numInputs : Nat)
    (outsSpec : Array (Nat × Nat)) (i : Nat) (hi : i ≤ outsSpec.size)
    (accSlices : Array ByteArray) (accOuts : NativeOutputs)
    (hacc : accSlices.map (·.data.toList) = accOuts) :
    (readSlicesLoop arena numInputs (outsSpec.map fun (j, len) => (j, 0, len)) i
        accSlices).map (·.map (·.data.toList)) =
      readOutsLoop arena numInputs outsSpec i accOuts := by
  let reads := outsSpec.map fun (j, len) => (j, 0, len)
  have hreads_sz : reads.size = outsSpec.size := Array.size_map ..
  by_cases hilt : i < outsSpec.size
  · have hilt' : i < reads.size := by omega
    have hget_r : reads[i] = (outsSpec[i].1, 0, outsSpec[i].2) := Array.getElem_map ..
    rw [readSlicesLoop_step, readOutsLoop_step]
    rw [dite_true_of hilt', dite_true_of hilt]
    dsimp only
    rw [hget_r]
    cases hreg : arena.regions[numInputs + outsSpec[i].1]? with
    | none => simp
    | some p =>
      rcases p with ⟨ptr, ba⟩
      dsimp only
      have hle_eq : (0 + outsSpec[i].2 ≤ ba.size) = (outsSpec[i].2 ≤ ba.size) := by
        rw [Nat.zero_add]
      by_cases hlen : outsSpec[i].2 ≤ ba.size
      · have hlen0 : 0 + outsSpec[i].2 ≤ ba.size := by omega
        rw [dite_true_of hlen0, dite_true_of hlen]
        have hel :
            (if outsSpec[i].2 == 0 then ByteArray.empty
              else ba.extract 0 (0 + outsSpec[i].2)).data.toList =
            (if outsSpec[i].2 == 0 then []
              else (ba.extract 0 outsSpec[i].2).data.toList) := by
          by_cases hz : (outsSpec[i].2 == 0) = true
          · simp only [hz, ↓reduceIte]; rfl
          · simp only [hz, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hpush : (accSlices.push (if outsSpec[i].2 == 0 then ByteArray.empty
            else ba.extract 0 (0 + outsSpec[i].2))).map (·.data.toList) =
            accOuts.push (if outsSpec[i].2 == 0 then []
              else (ba.extract 0 outsSpec[i].2).data.toList) := by
          rw [Array.map_push, hacc, hel]
        exact readSlicesLoop_outs_eq_readOutsLoop arena numInputs outsSpec (i + 1) (by omega)
          _ _ hpush
      · have hlen0 : ¬ (0 + outsSpec[i].2 ≤ ba.size) := by omega
        rw [dite_false_of hlen0, dite_false_of hlen]; rfl
  · have hilt' : ¬ i < reads.size := by omega
    rw [readSlicesLoop_step, readOutsLoop_step]
    rw [dite_false_of hilt', dite_false_of hilt]
    simp [hacc]
termination_by outsSpec.size - i

public theorem readSlices_outs_eq_readOuts (arena : ArenaMem) (numInputs : Nat)
    (outsSpec : Array (Nat × Nat)) :
    (arena.readSlices numInputs (outsSpec.map fun (j, len) => (j, 0, len))).map
      (·.map (·.data.toList)) = arena.readOuts numInputs outsSpec := by
  unfold ArenaMem.readSlices ArenaMem.readOuts
  exact readSlicesLoop_outs_eq_readOutsLoop arena numInputs outsSpec 0 (Nat.zero_le _) _ _
    (by simp [Array.emptyWithCapacity])

private theorem arenaReadsOuts_of_sameBases {arena0 arena' : ArenaMem} {m' : Mem 64}
    {numInputs : Nat} {outsSpec : Array (Nat × Nat)} {outs : NativeOutputs}
    (hsb : ArenaSameBases arena0 arena')
    (hreads : ArenaReadsOuts m' (arena'.scrBufs numInputs) outsSpec outs) :
    ArenaReadsOuts m' (arena0.scrBufs numInputs) outsSpec outs := by
  refine ⟨hreads.1, fun k hk => ?_⟩
  have hget := hreads.2 k hk
  let j := outsSpec[k].1
  by_cases hj : numInputs + j < arena0.regions.size
  · obtain ⟨hsz, hsame⟩ := hsb
    have hj' : numInputs + j < arena'.regions.size := hsz ▸ hj
    have hlen0 : j < (arena0.scrBufs numInputs).length := by
      simp [ArenaMem.scrBufs, arenaMemRegionList]; omega
    have hlen' : j < (arena'.scrBufs numInputs).length := by
      simp [ArenaMem.scrBufs, arenaMemRegionList]; omega
    have hfst_eq : ((arena'.scrBufs numInputs).getD j (0#64, [])).1 =
        ((arena0.scrBufs numInputs).getD j (0#64, [])).1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen', Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen0, Option.getD_some]
      simp only [ArenaMem.scrBufs, arenaMemRegionList, List.getElem_map, List.getElem_drop,
        Array.getElem_toList]
      rw [(hsame (numInputs + j) hj).1]
    rwa [hfst_eq] at hget
  · obtain ⟨hsz, _⟩ := hsb
    have hnone0 : (arena0.scrBufs numInputs)[j]? = none :=
      List.getElem?_eq_none (by simp [ArenaMem.scrBufs, arenaMemRegionList]; omega)
    have hnone' : (arena'.scrBufs numInputs)[j]? = none :=
      List.getElem?_eq_none (by simp [ArenaMem.scrBufs, arenaMemRegionList]; omega)
    have hfst_eq : ((arena'.scrBufs numInputs).getD j (0#64, [])).1 =
        ((arena0.scrBufs numInputs).getD j (0#64, [])).1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hnone', hnone0]
    rwa [hfst_eq] at hget

private theorem arenaHasSizes_of_sameBases {arena0 arena' : ArenaMem}
    {inputs : Array ByteArray} {scratch : ScratchSpec}
    (hs0 : ArenaHasSizes arena0 inputs scratch) (hsb : ArenaSameBases arena0 arena') :
    ArenaHasSizes arena' inputs scratch := by
  obtain ⟨hsz, hsame⟩ := hsb
  refine ⟨hsz.trans hs0.size_eq, fun i hi => ?_, fun j hj => ?_⟩
  · have hi0 : i < arena0.regions.size := hs0.size_eq ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
    rw [(hsame i hi0).2, hs0.in_size i hi]
  · have hj0 : inputs.size + j < arena0.regions.size := hs0.size_eq ▸ Nat.add_lt_add_left hj _
    rw [(hsame (inputs.size + j) hj0).2, hs0.scr_size j hj]

private theorem outsWellFormed_of_wellFormed {abi : NativeAbi} {n : Nat}
    (h : abi.wellFormed n = true) : abi.outsWellFormed = true := by
  unfold NativeAbi.wellFormed at h
  simp only [Bool.and_eq_true] at h
  exact h.2.2

/-- Core equivalence theorem relating `interpFlatCore` + `ArenaMem.readOuts` to `interpFlatCall`. -/
private theorem interpFlatCore_call_eq_interpFlatCall (fm : FlatModule)
    (lookup : Sym → (as bs : List Ty) → Option (TFlat bs))
    (hlook : ∀ f as bs, lookup f as bs = lookupFnLinear fm f as bs)
    (shrinkFn : Array ((t : Ty) × Val t) → Nat → Array ((t : Ty) × Val t))
    (hshrink : ∀ xs n, shrinkFn xs n = xs.shrink n)
    (fn : Sym) (abi : NativeAbi) (ins : NativeInputs) (fuel : Nat) :
    (let inputs := inputsToByteArrays ins
     if abi.wellFormed inputs.size && arenaFits inputs abi.scratch then
       match lookup fn (nativeSig abi.args.toList) [i64] with
       | some body =>
         let arena0 := ArenaMem.init inputs abi.scratch
         let args := evalNativeArgsArena arena0 inputs.size abi.args.toList
         match interpFlatCore lookup shrinkFn fuel [] (pushTupArray args #[]) body arena0 with
         | .ok rets arena' =>
           match arena'.readOuts inputs.size abi.outs with
           | some outs => InterpCallResult.ok ⟨rets.1, outs⟩
           | none => .badAbi
         | .outOfFuel => .outOfFuel
         | .ub => .ub
         | .exit _ _ _ => .ub
       | none => .badAbi
     else .badAbi) = interpFlatCall fm fn abi ins fuel := by
  dsimp only
  unfold interpFlatCall
  rw [inputsToByteArrays_size, arenaFits_inputsToByteArrays]
  by_cases hguard : (abi.wellFormed ins.size && arenaFitsList ins abi.scratch) = true
  · rw [ite_true_of hguard, ite_true_of hguard, hlook]
    cases hbody : lookupFnLinear fm fn (nativeSig abi.args.toList) [i64] with
    | none => rfl
    | some body =>
      dsimp only
      have hguard' : abi.wellFormed ins.size = true ∧ arenaFitsList ins abi.scratch = true := by
        simpa only [Bool.and_eq_true] using hguard
      have hwf_abi : abi.wellFormed ins.size = true := hguard'.1
      have hfit : arenaFits (inputsToByteArrays ins) abi.scratch = true := by
        rw [arenaFits_inputsToByteArrays]; exact hguard'.2
      have href0 := arenaInit_refines (inputsToByteArrays ins) abi.scratch hfit
      have hs0 := arenaInit_hasSizes (inputsToByteArrays ins) abi.scratch
      have hnum : (inputsToByteArrays ins).size ≤
          (ArenaMem.init (inputsToByteArrays ins) abi.scratch).regions.size := by
        rw [hs0.size_eq]; exact Nat.le_add_right _ _
      have hargs : evalNativeArgsArena (ArenaMem.init (inputsToByteArrays ins) abi.scratch)
          ins.size abi.args.toList =
          nativeArgs
            ((ArenaMem.init (inputsToByteArrays ins) abi.scratch).inBufs ins.size)
            ((ArenaMem.init (inputsToByteArrays ins) abi.scratch).scrBufs ins.size)
            abi.args.toList := by
        have heq := evalNativeArgsArena_eq (ArenaMem.init (inputsToByteArrays ins) abi.scratch)
          (inputsToByteArrays ins).size hnum abi.args.toList
        rwa [inputsToByteArrays_size] at heq
      rw [hargs]
      let arena0 := ArenaMem.init (inputsToByteArrays ins) abi.scratch
      let args0 := nativeArgs (arena0.inBufs ins.size) (arena0.scrBufs ins.size)
        abi.args.toList
      have hsim := interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink arena0 fuel
        [] [] (pushTupArray args0 #[]) body arena0 arena0.toMem
        ⟨href0, ArenaSameBases.refl arena0⟩ (.nil _)
      have hpush_rev : (pushTupArray args0 #[]).toList.reverse = pushTup args0 [] := by
        rw [pushTupArray_toList_reverse]; rfl
      rw [hpush_rev] at hsim
      cases h1 : interpFlatCore lookup shrinkFn fuel [] (pushTupArray args0 #[]) body arena0 with
      | outOfFuel =>
        cases h2 : specInterpFlat fm fuel [] (pushTup args0 []) body arena0.toMem <;>
          rw [h1, h2] at hsim <;> first | rfl | exact False.elim hsim
      | ub =>
        cases h2 : specInterpFlat fm fuel [] (pushTup args0 []) body arena0.toMem <;>
          rw [h1, h2] at hsim <;> first | rfl | exact False.elim hsim
      | exit _ _ _ =>
        cases h2 : specInterpFlat fm fuel [] (pushTup args0 []) body arena0.toMem <;>
          rw [h1, h2] at hsim <;> first | rfl | exact False.elim hsim
      | ok rets arena' =>
        cases h2 : specInterpFlat fm fuel [] (pushTup args0 []) body arena0.toMem with
        | outOfFuel => rw [h1, h2] at hsim; exact False.elim hsim
        | ub => rw [h1, h2] at hsim; exact False.elim hsim
        | exit _ _ _ => rw [h1, h2] at hsim; exact False.elim hsim
        | ok rets_s m' =>
          rw [h1, h2] at hsim
          rcases hsim with ⟨rfl, href', hsb'⟩
          dsimp only
          have houts_ex := arenaReadOuts_some_of_wf arena' (inputsToByteArrays ins) abi
            (arenaHasSizes_of_sameBases hs0 hsb') (outsWellFormed_of_wellFormed hwf_abi)
          rcases houts_ex with ⟨outs, houts⟩
          have houts' : arena'.readOuts ins.size abi.outs = some outs := by
            rwa [← inputsToByteArrays_size ins]
          have hreads' := arenaReadOuts_eq href' ins.size abi.outs houts'
          have hreads0 := arenaReadsOuts_of_sameBases hsb' hreads'
          rw [houts', readOutsMem_of_arenaReadsOuts hreads0]
  · rw [ite_false_of hguard, ite_false_of hguard]

public theorem interpFlatCallBA_eq_interpFlatCall
    (fm : FlatModule) (fn : Sym) (abi : NativeAbi) (ins : NativeInputs) (fuel : Nat) :
    (interpFlatCallBA fm fn abi (inputsToByteArrays ins) fuel).toCallResult =
      interpFlatCall fm fn abi ins fuel := by
  have hcore := interpFlatCore_call_eq_interpFlatCall fm (lookupFnFast fm)
    (lookupFnFast_eq_linear fm) Array.shrink (fun _ _ => rfl) fn abi ins fuel
  rw [← hcore]
  unfold interpFlatCallBA interpFlatFast
  dsimp only
  by_cases hguard : (abi.wellFormed (inputsToByteArrays ins).size &&
      arenaFits (inputsToByteArrays ins) abi.scratch) = true
  · rw [ite_true_of hguard, ite_true_of hguard]
    cases lookupFnFast fm fn (nativeSig abi.args.toList) [i64] with
    | none => rfl
    | some body =>
      dsimp only
      let arena0 := ArenaMem.init (inputsToByteArrays ins) abi.scratch
      let args := evalNativeArgsArena arena0 (inputsToByteArrays ins).size abi.args.toList
      cases interpFlatCore (lookupFnFast fm) Array.shrink fuel [] (pushTupArray args #[])
          body arena0 with
      | outOfFuel => rfl
      | ub => rfl
      | exit _ _ _ => rfl
      | ok rets arena' =>
        dsimp only
        have hmap := readSlices_outs_eq_readOuts arena' (inputsToByteArrays ins).size abi.outs
        rw [← hmap]
        cases arena'.readSlices (inputsToByteArrays ins).size
            (abi.outs.map fun (j, len) => (j, 0, len)) <;>
          simp [InterpBAResult.toCallResult]
  · rw [ite_false_of hguard, ite_false_of hguard]; rfl

public theorem interpFlatCallKernel_eq_interpFlatCall
    (fm : FlatModule) (fn : Sym) (abi : NativeAbi) (ins : NativeInputs) (fuel : Nat) :
    interpFlatCallKernel fm fn abi ins fuel = interpFlatCall fm fn abi ins fuel := by
  unfold interpFlatCallKernel interpFlatKernel
  exact interpFlatCore_call_eq_interpFlatCall fm (lookupFnLinear fm) (fun _ _ _ => rfl)
    shrinkArrayKernel shrinkArrayKernel_eq_shrink fn abi ins fuel

/-! ## 3. Direct Soundness of `specInterpFlat` & `interpFlatCall_returns` (`<= std3`) -/

/-- Soundness predicate over `InterpResult` (exposed for `specInterpFlat_sound`). -/
@[expose] public def SpecOk {rs : List Ty} (Q : Post rs) (X : XPost) : InterpResult rs → Prop
  | .ok res m' => Q res m'
  | .outOfFuel => True
  | .ub => False
  | .exit f args m' => X f _ args m'

/-- Environment soundness matching `FlatModuleEnvSound` directly over `FlatModule`. -/
@[expose] public def FlatModuleEnvSound (Γ : Env) (fm : FlatModule) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (xs : Tup Val as) (m : Mem 64)
    (P : Post bs) (E : XPost),
    Γ f as bs xs m P E →
    ∃ bodyTf, lookupFnLinear fm f as bs = some bodyTf ∧
      wp Γ P E (denote Val Cont bodyTf (pushTup xs []) []) m

public theorem flatEnv_sound_of_moduleOk {Γ : Env} {M : Module} {fm : FlatModule}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (href : fm.Refines M) :
    FlatModuleEnvSound (Env.ofModule M Γ) fm := by
  intro f as bs xs m P E hspec
  dsimp only [Env.ofModule, Env.restrict] at hspec
  obtain ⟨hsig, hG⟩ := hspec
  simp only [Module.sigs, hext, List.map_nil, List.append_nil, List.mem_map] at hsig
  rcases hsig with ⟨fn, hfn_mem, hsig_eq⟩
  have hname : fn.name = f := congrArg (·.1) hsig_eq
  have has : fn.as = as := congrArg (·.2.1) hsig_eq
  have hrs : fn.rs = bs := congrArg (·.2.2) hsig_eq
  subst hname has hrs
  have hlook := lookupFnLinear_of_mem href hM.nodup hfn_mem
  have hM_mod := hM.ofModule
  rcases List.mem_iff_append.mp hfn_mem with ⟨pre, post, hsplit⟩
  have ⟨hwf, _, hwp⟩ := hM_mod.fnsOk pre fn post hsplit
  have hwp_spec := hwp xs m P E ⟨by simp [Module.sigs, hsplit, Fn.sig], hG⟩
  have hrenorm := Func.renorm_spec hwf hwp_spec
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
  exact ⟨reifyFunc fn.body, hlook, hrenorm⟩

private theorem specEvalArg_eq_denoteArg (vs : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t) :
    specEvalArg vs a = (denoteArg vs a).map Arg.val := by
  cases a with
  | var i =>
    dsimp only [specEvalArg, denoteArg]
    cases lookupV vs t i <;> rfl
  | imm _ => rfl

private theorem specEvalArg_of_denoteArg {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {a' : Arg Val t} (h : denoteArg vs a = some a') :
    specEvalArg vs a = some a'.val := by
  rw [specEvalArg_eq_denoteArg vs a, h]; rfl

private theorem specEvalArgs_of_denoteArgs {vs : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {args' : Tup (Arg Val) ts} →
    denoteArgs vs args = some args' → specEvalArgs vs args = some (vals args')
  | [], (), (), _ => rfl
  | _ :: _, (a, as), (a', as'), h => by
    dsimp only [denoteArgs] at h
    revert h
    cases h1 : denoteArg vs a <;> cases h2 : denoteArgs vs as <;> intro h
    · contradiction
    · contradiction
    · contradiction
    · cases h
      dsimp only [specEvalArgs]
      rw [specEvalArg_of_denoteArg h1, specEvalArgs_of_denoteArgs h2]; rfl

private theorem specPushTBlocks_append {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ts : List Ty) × TFlat rs)) →
    specPushTBlocks bodies acc = specPushTBlocks bodies [] ++ acc
  | [], .nil, _ => rfl
  | _ :: _, .cons (ts := ts) b bs, acc => by
    change specPushTBlocks bs (⟨ts, b⟩ :: acc) = specPushTBlocks bs [⟨ts, b⟩] ++ acc
    rw [specPushTBlocks_append bs (⟨ts, b⟩ :: acc), specPushTBlocks_append bs [⟨ts, b⟩]]
    simp only [List.append_assoc, List.singleton_append]

private def mkFrameJs {rs : List Ty}
    (mkJ : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts)
    {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    Tup Cont sig :=
  match sig, bodies with
  | [], .nil => ()
  | ts :: _, .cons b bs => (mkJ frame_ls vs (ts := ts) b, mkFrameJs mkJ bs frame_ls vs)

public inductive FrameEntriesRelP {rs : List Ty}
    (Pred : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts → Prop)
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ts : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FrameEntriesRelP Pred ls_tgt vs_saved [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)} :
      Pred ls_tgt vs_saved b J →
      FrameEntriesRelP Pred ls_tgt vs_saved entries seg →
      FrameEntriesRelP Pred ls_tgt vs_saved (⟨ts, b⟩ :: entries) (⟨ts, J⟩ :: seg)

private theorem frameEntriesRelP_map {rs : List Ty}
    {P₁ P₂ : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts → Prop}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    (hmap : ∀ {ts : List Ty} (b : TFlat rs) (J : Cont ts),
      P₁ ls_tgt vs_saved b J → P₂ ls_tgt vs_saved b J)
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FrameEntriesRelP P₁ ls_tgt vs_saved entries seg) :
    FrameEntriesRelP P₂ ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (hmap b J hJ) ih

private theorem frameEntriesRelP_append {rs : List Ty}
    {Pred : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts → Prop}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : FrameEntriesRelP Pred ls_tgt vs_saved e1 s1)
    (h2 : FrameEntriesRelP Pred ls_tgt vs_saved e2 s2) :
    FrameEntriesRelP Pred ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem frameEntriesRelP_ofTBlocks {rs : List Ty}
    {Pred : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts → Prop}
    (mkJ : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts)
    (hmk : ∀ ls vs {ts : List Ty} (b : TFlat rs),
      Pred ls vs (ts := ts) b (mkJ ls vs (ts := ts) b))
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    FrameEntriesRelP Pred frame_ls vs
      (specPushTBlocks bodies []) (pushTup (mkFrameJs mkJ bodies frame_ls vs) [])
  | [], .nil => .nil
  | ts :: _, .cons b bs => by
    change FrameEntriesRelP Pred frame_ls vs
      (specPushTBlocks bs [⟨ts, b⟩]) (pushTup (mkFrameJs mkJ bs frame_ls vs) [⟨ts, _⟩])
    rw [specPushTBlocks_append bs [⟨ts, b⟩],
      pushTup_append (mkFrameJs mkJ bs frame_ls vs) [⟨ts, _⟩]]
    exact frameEntriesRelP_append
      (frameEntriesRelP_ofTBlocks mkJ hmk frame_ls vs bs)
      (.cons b (mkJ frame_ls vs (ts := ts) b) (hmk frame_ls vs (ts := ts) b) .nil)

private theorem frameEntriesRelP_length {rs : List Ty}
    {Pred : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts → Prop}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FrameEntriesRelP Pred ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with | nil => rfl | cons _ _ _ _ ih => simp [ih]

private theorem frameEntriesRelP_listGet? {rs : List Ty}
    {Pred : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts → Prop}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : FrameEntriesRelP Pred ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ => ∃ h : ts = ts', Pred ls_tgt vs_saved b (h ▸ J)
      | none, none => True
      | _, _ => False
  | 0 => by cases hrel with | nil => trivial | cons b J hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact frameEntriesRelP_listGet? hrest idx

public inductive FramesRelP {rs : List Ty}
    (Pred : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts → Prop) :
    List (GroupFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FramesRelP Pred [] []
  | cons (frame : GroupFrame rs) (rest : List (GroupFrame rs))
      (seg : List ((ts : List Ty) × Cont ts)) (ls_d' : List ((ts : List Ty) × Cont ts)) :
      FrameEntriesRelP Pred (frame :: rest) frame.vs frame.entries seg →
      FramesRelP Pred rest ls_d' →
      FramesRelP Pred (frame :: rest) (seg ++ ls_d')

private theorem framesRelP_map {rs : List Ty}
    {P₁ P₂ : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts → Prop}
    (hmap : ∀ ls vs {ts : List Ty} (b : TFlat rs) (J : Cont ts),
      P₁ ls vs b J → P₂ ls vs b J)
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : FramesRelP P₁ ls_i ls_d) : FramesRelP P₂ ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hEntries _ ih =>
    exact .cons frame rest seg ls_d' (frameEntriesRelP_map (hmap _ _) hEntries) ih

private theorem framesRelP_lookup {rs : List Ty}
    {Pred : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts → Prop}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : FramesRelP Pred ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (j' : Cont ts),
    lookupL ls_d ts j = some j' →
    ∃ b vs_tgt ls_tgt,
      specLookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧ Pred ls_tgt vs_tgt b j' := by
  induction hrel with
  | nil => intro ts j j' hj; dsimp only [lookupL] at hj; contradiction
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j j' hj
    have hlen : frame.entries.length = seg.length := frameEntriesRelP_length hEntries
    dsimp only [specLookupLabel]
    by_cases hj_lt : j < frame.entries.length
    · rw [ite_true_of hj_lt]
      have hj_lt_seg : j < seg.length := hlen ▸ hj_lt
      unfold lookupL at hj
      rw [listGet?_append_left seg ls_d' j hj_lt_seg] at hj
      have hget := frameEntriesRelP_listGet? hEntries j
      cases hg1 : listGet? frame.entries j with
      | none =>
        cases hg2 : listGet? seg j with
        | none => rw [hg2] at hj; contradiction
        | some _ => rw [hg1, hg2] at hget; contradiction
      | some entry =>
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2] at hget; contradiction
        | some entry' =>
          rcases entry with ⟨ts_e, b⟩
          rcases entry' with ⟨ts_s, J⟩
          rw [hg1, hg2] at hget
          rcases hget with ⟨rfl, hJ⟩
          rw [hg2] at hj
          dsimp only [castListTy] at hj
          revert hj
          cases listTyDecEq ts_e ts with
          | isTrue heq => intro hj; cases hj; cases heq; exact ⟨b, frame.vs, frame :: rest, rfl, hJ⟩
          | isFalse _ => intro hj; contradiction
    · rw [ite_false_of hj_lt]
      have hle_seg : seg.length ≤ j := by rw [← hlen]; exact Nat.le_of_not_lt hj_lt
      unfold lookupL at hj
      rw [listGet?_append_right seg ls_d' j hle_seg] at hj
      rw [hlen]
      exact ih ts (j - seg.length) j' hj

@[reducible] public def SpecPred (fm : FlatModule) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    {ts : List Ty} (b : TFlat rs) (J : Cont ts) : Prop :=
  ∀ f ≤ fuel, ∀ xs m', J xs m' → SpecOk Q X (specInterpFlat fm f ls (pushTup xs vs) b m')

private def specMkJ (fm : FlatModule) (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) {ts : List Ty}
    (b : TFlat rs) : Cont ts :=
  fun xs m' => ∀ f ≤ fuel, SpecOk Q X (specInterpFlat fm f frame_ls (pushTup xs vs) b m')

private def mkSpecJs (fm : FlatModule) (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
    {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    Tup Cont sig :=
  mkFrameJs (specMkJ fm fuel Q X) bodies frame_ls vs

public abbrev SpecFrameEntriesRel (fm : FlatModule) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) :=
  FrameEntriesRelP (SpecPred fm fuel Q X)

public abbrev SpecFramesRel (fm : FlatModule) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) :=
  FramesRelP (SpecPred fm fuel Q X)

private theorem specFramesRel_mono {fm : FlatModule} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : SpecFramesRel fm fuel' Q X ls_i ls_d) : SpecFramesRel fm fuel Q X ls_i ls_d :=
  framesRelP_map (fun _ _ {_} _ _ hJ f hf => hJ f (Nat.le_trans hf hle)) h

private theorem closed_of_mkFrameJs {rs : List Ty}
    (mkJ : List (GroupFrame rs) → List ((t : Ty) × Val t) → {ts : List Ty} →
      TFlat rs → Cont ts)
    (Γ : Env) (Q : Post rs) (X : XPost) (frame_ls : List (GroupFrame rs))
    (vs : List ((t : Ty) × Val t)) (ls_d' : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (∀ {ts : List Ty} (b : TFlat rs) (xs : Tup Val ts) (m' : Mem 64),
      wp Γ Q X (denote Val Cont b (pushTup xs vs) ls_d') m' →
      mkJ frame_ls vs b xs m') →
    Closed Γ Q X (denoteB Val Cont bodies vs ls_d') (mkFrameJs mkJ bodies frame_ls vs)
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, hIH =>
    ⟨fun xs m' hwp => hIH b xs m' hwp,
     closed_of_mkFrameJs mkJ Γ Q X frame_ls vs ls_d' bs hIH⟩

private meta def mkHypLoc (nm : Lean.Name) :
    Lean.TSyntax [`Lean.Parser.Tactic.locationWildcard, `Lean.Parser.Tactic.locationHyp] :=
  ⟨Lean.Syntax.node .none ``Lean.Parser.Tactic.locationHyp
    #[Lean.Syntax.node .none `null #[(Lean.mkIdent nm).raw]]⟩

local syntax "tflat_wp_arg " ident ident " : " term : tactic
macro_rules
  | `(tactic| tflat_wp_arg $h:ident $v:ident : $e:term) => do
    let hw := Lean.mkIdent `hwp
    let loc := mkHypLoc `hwp
    `(tactic| (
      cases $h:ident : $e
      · rw [$h:ident] at $loc; exact False.elim $hw
      rename_i $v:ident
      rw [$h:ident] at $loc
      try dsimp only [wp] at $loc))

local syntax "tflat_fuel_arg " ident ident " : " term : tactic
macro_rules
  | `(tactic| tflat_fuel_arg $h:ident $v:ident : $e:term) => do
    let htId := Lean.mkIdent `ht
    let loc := mkHypLoc `ht
    `(tactic| (
      cases $h:ident : $e
      · rfl
      rename_i $v:ident
      rw [$h:ident] at $loc
      try rw [$h:ident]
      try dsimp only at $htId ⊢))

public theorem specInterpFlat_sound (fm : FlatModule) (Γ : Env)
    (hEnv : FlatModuleEnvSound Γ fm) :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64),
      SpecFramesRel fm fuel Q X ls_i ls_d →
      wp Γ Q X (denote Val Cont tf vs ls_d) m →
      SpecOk Q X (specInterpFlat fm fuel ls_i vs tf m) := by
  intro fuel
  induction fuel using nat_strong_induction with
  | h fuel ih =>
    intro rs Q X ls_i ls_d vs tf m hrel hwp
    cases fuel with
    | zero => dsimp only [specInterpFlat, SpecOk]
    | succ fuel =>
      have hle_fuel : fuel ≤ fuel + 1 := Nat.le_succ fuel
      have hrel_fuel : SpecFramesRel fm fuel Q X ls_i ls_d := specFramesRel_mono hle_fuel hrel
      have hlt_fuel : fuel < fuel + 1 := Nat.lt_succ_self fuel
      cases tf with
      | let_ op k =>
        dsimp only [denote] at hwp
        tflat_wp_arg hargs dargs : denoteArgs vs op.args
        have heval_args := specEvalArgs_of_denoteArgs hargs
        rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r, heval_op, hwp_k⟩
        have heval : specEvalOp vs op = some r := by
          dsimp only [specEvalOp]; rw [heval_args]; exact heval_op
        dsimp only [specInterpFlat]; rw [heval]; dsimp only
        exact ih fuel hlt_fuel Q X ls_i ls_d (pushTup r vs) k m hrel_fuel hwp_k
      | load t a k =>
        dsimp only [denote] at hwp
        tflat_wp_arg ha da : denoteArg vs a
        rcases hwp with ⟨v, hload, hwp_k⟩
        dsimp only [specInterpFlat]; rw [specEvalArg_of_denoteArg ha]; dsimp only
        rw [hload]; dsimp only
        exact ih fuel hlt_fuel Q X ls_i ls_d (⟨t, v⟩ :: vs) k m hrel_fuel hwp_k
      | @store t v a k =>
        dsimp only [denote] at hwp
        tflat_wp_arg hv dv : denoteArg vs v
        tflat_wp_arg ha da : denoteArg vs a
        rcases hwp with ⟨⟨i, hload_int⟩, hwp_k⟩
        dsimp only [specInterpFlat]
        rw [specEvalArg_of_denoteArg hv, specEvalArg_of_denoteArg ha]; dsimp only
        rw [hload_int]; dsimp only
        exact ih fuel hlt_fuel Q X ls_i ls_d vs k (storeMem m t da.val dv.val) hrel_fuel hwp_k
      | call f bs args k =>
        dsimp only [denote] at hwp
        tflat_wp_arg hargs dargs : denoteArgs vs args
        rcases hwp with ⟨P, E, hΓ, hP, hE⟩
        rcases hEnv f _ bs (vals dargs) m P E hΓ with ⟨calleeTf, hlook, hwp_callee⟩
        have hcall_sound := ih fuel hlt_fuel P E [] [] (pushTup (vals dargs) [])
          calleeTf m .nil hwp_callee
        dsimp only [specInterpFlat]; rw [specEvalArgs_of_denoteArgs hargs, hlook]; dsimp only
        cases hres : specInterpFlat fm fuel [] (pushTup (vals dargs) []) calleeTf m with
        | ok rets m' =>
          rw [hres] at hcall_sound; dsimp only [SpecOk] at hcall_sound
          exact ih fuel hlt_fuel Q X ls_i ls_d (pushTup rets vs) k m' hrel_fuel
            (hP rets m' hcall_sound)
        | outOfFuel => dsimp only [SpecOk]
        | ub => rw [hres] at hcall_sound; exact False.elim hcall_sound
        | exit sym eargs m' =>
          rw [hres] at hcall_sound; dsimp only [SpecOk] at hcall_sound ⊢
          exact hE sym _ eargs m' hcall_sound
      | callTable tbl bs idx args k =>
        dsimp only [denote] at hwp
        tflat_wp_arg hidx didx : denoteArg vs idx
        tflat_wp_arg hargs dargs : denoteArgs vs args
        rcases hwp with ⟨f, hf, P, E, hΓ, hP, hE⟩
        rcases hEnv f _ bs (vals dargs) m P E hΓ with ⟨calleeTf, hlook, hwp_callee⟩
        have hcall_sound := ih fuel hlt_fuel P E [] [] (pushTup (vals dargs) [])
          calleeTf m .nil hwp_callee
        dsimp only [specInterpFlat]
        rw [specEvalArg_of_denoteArg hidx, specEvalArgs_of_denoteArgs hargs]; dsimp only
        rw [hf]; dsimp only
        rw [hlook]; dsimp only
        cases hres : specInterpFlat fm fuel [] (pushTup (vals dargs) []) calleeTf m with
        | ok rets m' =>
          rw [hres] at hcall_sound; dsimp only [SpecOk] at hcall_sound
          exact ih fuel hlt_fuel Q X ls_i ls_d (pushTup rets vs) k m' hrel_fuel
            (hP rets m' hcall_sound)
        | outOfFuel => dsimp only [SpecOk]
        | ub => rw [hres] at hcall_sound; exact False.elim hcall_sound
        | exit sym eargs m' =>
          rw [hres] at hcall_sound; dsimp only [SpecOk] at hcall_sound ⊢
          exact hE sym _ eargs m' hcall_sound
      | stackalloc _ _ _ _ _ => dsimp only [specInterpFlat, SpecOk]
      | jnz c t e =>
        dsimp only [denote] at hwp
        tflat_wp_arg hc dc : denoteArg vs c
        dsimp only [specInterpFlat]; rw [specEvalArg_of_denoteArg hc]
        cases hval : dc.val with
        | true => dsimp only; exact ih fuel hlt_fuel Q X ls_i ls_d vs t m hrel_fuel (hwp.1 hval)
        | false => dsimp only; exact ih fuel hlt_fuel Q X ls_i ls_d vs e m hrel_fuel (hwp.2 hval)
      | jump j args =>
        dsimp only [denote] at hwp
        tflat_wp_arg hj j' : lookupL ls_d _ j
        tflat_wp_arg hargs dargs : denoteArgs vs args
        rcases framesRelP_lookup hrel _ j j' hj with ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩
        dsimp only [specInterpFlat]; rw [specEvalArgs_of_denoteArgs hargs, hlook]; dsimp only
        cases listTyDecEq _ _ with
        | isTrue heq => cases heq; dsimp only; exact hcont fuel hle_fuel (vals dargs) m hwp
        | isFalse _ => contradiction
      | ret vs' =>
        dsimp only [denote] at hwp
        tflat_wp_arg hvs' dargs : denoteArgs vs vs'
        dsimp only [specInterpFlat]; rw [specEvalArgs_of_denoteArgs hvs']; dsimp only [SpecOk]
        exact hwp
      | exit f args =>
        dsimp only [denote] at hwp
        tflat_wp_arg hargs dargs : denoteArgs vs args
        dsimp only [specInterpFlat]; rw [specEvalArgs_of_denoteArgs hargs]; dsimp only [SpecOk]
        exact hwp
      | roAddr _ _ | fnAddr _ _ => exact False.elim hwp
      | callInd fn _ args _ =>
        dsimp only [denote] at hwp
        cases h1 : denoteArg vs fn <;> cases h2 : denoteArgs vs args <;>
          simp only [h1, h2] at hwp <;> exact False.elim hwp
      | hlt => exact False.elim hwp
      | group bodies k =>
        dsimp only [denote, wp] at hwp
        let frame := specGroupFrame bodies vs
        let Js := mkSpecJs fm fuel Q X bodies (frame :: ls_i) vs
        have hrel_frame : SpecFrameEntriesRel fm fuel Q X (frame :: ls_i) vs
            (specPushTBlocks bodies []) (pushTup Js []) :=
          frameEntriesRelP_ofTBlocks (specMkJ fm fuel Q X)
            (fun _ _ {_} _ f hf _ _ hj => hj f hf) (frame :: ls_i) vs bodies
        have hrel' : SpecFramesRel fm fuel Q X (frame :: ls_i) (pushTup Js ls_d) := by
          rw [pushTup_append Js ls_d]
          exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hrel_fuel
        have hclosed : Closed Γ Q X (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js := by
          apply closed_of_mkFrameJs (specMkJ fm fuel Q X) Γ Q X (frame :: ls_i) vs
            (pushTup Js ls_d) bodies
          intro ts b' xs' m' hwp_b f hf
          exact ih f (Nat.lt_succ_of_le (Nat.le_trans hf (Nat.le_refl fuel))) Q X (frame :: ls_i)
            (pushTup Js ls_d) (pushTup xs' vs) b' m' (specFramesRel_mono hf hrel') hwp_b
        dsimp only [specInterpFlat]
        exact ih fuel hlt_fuel Q X (frame :: ls_i) (pushTup Js ls_d) vs k m hrel' (hwp Js hclosed)

private theorem qbeCallSpec_wp_ofModule {U : QbeUnit} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (hspec : QbeCallSpec U fn abi dom post)
    (hext : U.mod.externs = []) {ins : NativeInputs} (hdom : dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs abi.scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ body : Func (nativeSig abi.args.toList) [i64],
      (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ U.mod.fns ∧
      body.Wf ∧
      Func.wp (Env.ofModule U.mod U.env) body (nativeArgs inBufs scrBufs abi.args.toList) m
        (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False) := by
  obtain ⟨body, hmem, _, _, hwp⟩ := hspec
  have hwp0 := hwp ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ := U.modOk.fnsOk pre ⟨fn, nativeSig abi.args.toList, [i64], body⟩ post'
    hsplit
  refine ⟨body, hmem, hwf, wp_env_agree_of_callsOk
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) (nativeArgs inBufs scrBufs abi.args.toList)
      (Tup.units _))
    hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) m hwp0⟩
  rcases List.mem_append.mp hmem_g with hp | he
  · exact List.mem_append_left _ (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
  · simp [hext] at he

public theorem interpFlatCall_returns {fm : FlatModule} {P : NativeProc}
    {ins : NativeInputs} {fuel : Nat} {obs : NativeObs}
    (hext : P.unit.mod.externs = []) (hdom : P.dom ins = true)
    (hrun : interpFlatCall fm P.fn P.abi ins fuel = .ok obs)
    (href : fm.Refines P.unit.mod) : P.Returns ins obs := by
  refine ⟨hdom, fun post' hspec => ?_⟩
  unfold interpFlatCall at hrun
  by_cases hguard : (P.abi.wellFormed ins.size && arenaFitsList ins P.abi.scratch) = true
  · rw [ite_true_of hguard] at hrun
    have hfit : arenaFits (inputsToByteArrays ins) P.abi.scratch = true := by
      rw [arenaFits_inputsToByteArrays]
      have hg : P.abi.wellFormed ins.size = true ∧ arenaFitsList ins P.abi.scratch = true := by
        simpa only [Bool.and_eq_true] using hguard
      exact hg.2
    let arena0 := ArenaMem.init (inputsToByteArrays ins) P.abi.scratch
    have hin := arenaInit_matchesInputs ins P.abi.scratch
    have hscr := arenaInit_matchesScratch (inputsToByteArrays ins) P.abi.scratch
    rw [inputsToByteArrays_size] at hscr
    obtain ⟨hnwi, hnws⟩ := arenaInit_noWrap (inputsToByteArrays ins) P.abi.scratch hfit
    rw [inputsToByteArrays_size] at hnwi hnws
    have hm := arenaInit_arenaMem (inputsToByteArrays ins) P.abi.scratch hfit
    rw [inputsToByteArrays_size] at hm
    obtain ⟨body, hmem, hwf, hwp_mod⟩ := qbeCallSpec_wp_ofModule hspec hext hdom hin hscr hnwi
      hnws hm
    have hlook := lookupFnLinear_of_mem href P.unit.modOk.nodup hmem
    rw [hlook] at hrun
    dsimp only at hrun
    have hrenorm := Func.renorm_spec hwf hwp_mod
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
    have hEnv := flatEnv_sound_of_moduleOk P.unit.modOk hext href
    have hok := specInterpFlat_sound fm (Env.ofModule P.unit.mod P.unit.env) hEnv fuel _ _ [] []
      (pushTup (nativeArgs (arena0.inBufs ins.size) (arena0.scrBufs ins.size)
        P.abi.args.toList) [])
      (reifyFunc body) arena0.toMem .nil hrenorm
    cases hres : specInterpFlat fm fuel [] (pushTup (nativeArgs (arena0.inBufs ins.size)
        (arena0.scrBufs ins.size) P.abi.args.toList) []) (reifyFunc body) arena0.toMem with
    | outOfFuel => rw [hres] at hrun; cases hrun
    | ub => rw [hres] at hrun; cases hrun
    | exit _ _ _ => rw [hres] at hrun; cases hrun
    | ok rets m' =>
      rw [hres] at hrun hok
      dsimp only [SpecOk] at hok
      dsimp only at hrun
      cases hro : readOutsMem m' (arena0.scrBufs ins.size) P.abi.outs with
      | none => rw [hro] at hrun; cases hrun
      | some outs_read =>
        rw [hro] at hrun
        cases hrun
        obtain ⟨outs_spec, hreads_spec, hpost⟩ := hok
        have hreads_read := readOutsMem_spec hro
        have heq := ArenaReadsOuts.unique hreads_spec hreads_read
        subst heq
        exact hpost
  · rw [ite_false_of hguard] at hrun; cases hrun

public theorem interpModule_returns {P : NativeProc} {ins : NativeInputs} {fuel : Nat}
    {obs : NativeObs} (hext : P.unit.mod.externs = []) (hdom : P.dom ins = true)
    (hrun : interpFlatCallKernel (FlatModule.ofModule P.unit.mod) P.fn P.abi ins fuel = .ok obs) :
    P.Returns ins obs := by
  rw [interpFlatCallKernel_eq_interpFlatCall] at hrun
  exact interpFlatCall_returns hext hdom hrun (FlatModule.ofModule_refines P.unit.mod)

/-! ## 4. Machine-Free Totality & Consistency (`<= std3`) -/

private def interpResultTerminates {rs : List Ty} : InterpResult rs → Prop
  | .outOfFuel => False
  | _ => True

private theorem specInterpFlat_fuel_mono (fm : FlatModule) :
    ∀ (f₁ f₂ : Nat), f₁ ≤ f₂ → ∀ {rs : List Ty}
      (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (m : Mem 64),
      interpResultTerminates (specInterpFlat fm f₁ ls vs tf m) →
      specInterpFlat fm f₂ ls vs tf m = specInterpFlat fm f₁ ls vs tf m
  | 0, _, _, _, _, _, _, _, ht => False.elim ht
  | f₁ + 1, f₂ + 1, hle, _, ls, vs, tf, m, ht => by
    have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
    cases tf with
    | let_ op k =>
      dsimp only [specInterpFlat] at ht ⊢
      tflat_fuel_arg hop r : specEvalOp vs op
      exact specInterpFlat_fuel_mono fm f₁ f₂ hle' ls (pushTup r vs) k m ht
    | load t a k =>
      dsimp only [specInterpFlat] at ht ⊢
      tflat_fuel_arg ha a_val : specEvalArg vs a
      tflat_fuel_arg hld v : loadVal m t a_val
      exact specInterpFlat_fuel_mono fm f₁ f₂ hle' ls (⟨t, v⟩ :: vs) k m ht
    | @store t v a k =>
      dsimp only [specInterpFlat] at ht ⊢
      tflat_fuel_arg hv v_val : specEvalArg vs v
      tflat_fuel_arg ha a_val : specEvalArg vs a
      tflat_fuel_arg hld u : m.loadInt a_val t.bytes
      exact specInterpFlat_fuel_mono fm f₁ f₂ hle' ls vs k _ ht
    | call f bs args k =>
      dsimp only [specInterpFlat] at ht ⊢
      tflat_fuel_arg hargs vargs : specEvalArgs vs args
      tflat_fuel_arg hlook calleeTf : lookupFnLinear fm f _ bs
      cases h1 : specInterpFlat fm f₁ [] (pushTup vargs []) calleeTf m with
      | outOfFuel => rw [h1] at ht; exact False.elim ht
      | ub =>
        rw [h1] at ht
        rw [specInterpFlat_fuel_mono fm f₁ f₂ hle' [] (pushTup vargs []) calleeTf m
          (by rw [h1]; trivial), h1]
      | exit sym eargs m' =>
        rw [h1] at ht
        rw [specInterpFlat_fuel_mono fm f₁ f₂ hle' [] (pushTup vargs []) calleeTf m
          (by rw [h1]; trivial), h1]
      | ok rets m' =>
        rw [h1] at ht
        rw [specInterpFlat_fuel_mono fm f₁ f₂ hle' [] (pushTup vargs []) calleeTf m
          (by rw [h1]; trivial), h1]
        dsimp only at ht ⊢
        exact specInterpFlat_fuel_mono fm f₁ f₂ hle' ls (pushTup rets vs) k m' ht
    | callTable tbl bs idx args k =>
      dsimp only [specInterpFlat] at ht ⊢
      tflat_fuel_arg hidx vidx : specEvalArg vs idx
      tflat_fuel_arg hargs vargs : specEvalArgs vs args
      tflat_fuel_arg htgt f : tbl.targets[vidx.toNat]?
      tflat_fuel_arg hlook calleeTf : lookupFnLinear fm f _ bs
      cases h1 : specInterpFlat fm f₁ [] (pushTup vargs []) calleeTf m with
      | outOfFuel => rw [h1] at ht; exact False.elim ht
      | ub =>
        rw [h1] at ht
        rw [specInterpFlat_fuel_mono fm f₁ f₂ hle' [] (pushTup vargs []) calleeTf m
          (by rw [h1]; trivial), h1]
      | exit sym eargs m' =>
        rw [h1] at ht
        rw [specInterpFlat_fuel_mono fm f₁ f₂ hle' [] (pushTup vargs []) calleeTf m
          (by rw [h1]; trivial), h1]
      | ok rets m' =>
        rw [h1] at ht
        rw [specInterpFlat_fuel_mono fm f₁ f₂ hle' [] (pushTup vargs []) calleeTf m
          (by rw [h1]; trivial), h1]
        dsimp only at ht ⊢
        exact specInterpFlat_fuel_mono fm f₁ f₂ hle' ls (pushTup rets vs) k m' ht
    | stackalloc _ _ _ _ _ =>
      dsimp only [specInterpFlat] at ht; exact False.elim ht
    | jnz c t e =>
      dsimp only [specInterpFlat] at ht ⊢
      tflat_fuel_arg hc b : specEvalArg vs c
      cases b <;> exact specInterpFlat_fuel_mono fm f₁ f₂ hle' ls vs _ m ht
    | jump j args =>
      dsimp only [specInterpFlat] at ht ⊢
      tflat_fuel_arg hargs vargs : specEvalArgs vs args
      tflat_fuel_arg hlook frame : specLookupLabel ls j
      rcases frame with ⟨ts', b, vs_tgt, ls_tgt⟩
      cases hdec : listTyDecEq ts' _ with
      | isTrue hts =>
        rw [hdec] at ht; dsimp only at ht ⊢
        exact specInterpFlat_fuel_mono fm f₁ f₂ hle' ls_tgt
          (pushTup (hts ▸ vargs) vs_tgt) b m ht
      | isFalse _ => rfl
    | ret _ => rfl
    | exit _ _ => rfl
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ => rfl
    | hlt => rfl
    | group bodies k =>
      dsimp only [specInterpFlat] at ht ⊢
      exact specInterpFlat_fuel_mono fm f₁ f₂ hle' (specGroupFrame bodies vs :: ls) vs k m ht
  | _ + 1, 0, hle, _, _, _, _, _, _ => by omega

private def TermOk {rs : List Ty} (Q : Post rs) (X : XPost) : InterpResult rs → Prop
  | .ok res m' => Q res m'
  | .outOfFuel => False
  | .ub => False
  | .exit f args m' => X f _ args m'

private theorem termOk_terminates {rs : List Ty} {Q : Post rs} {X : XPost}
    {r : InterpResult rs} (h : TermOk Q X r) : interpResultTerminates r := by
  cases r with
  | outOfFuel | ub => simp [TermOk] at h
  | ok _ _ | exit _ _ _ => trivial

private abbrev TermPred (fm : FlatModule) {rs : List Ty}
    (Q : Post rs) (X : XPost) (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    {ts : List Ty} (b : TFlat rs) (J : Cont ts) : Prop :=
  ∀ xs m', J xs m' → ∃ f res, specInterpFlat fm f ls (pushTup xs vs) b m' = res ∧ TermOk Q X res

private def termMkJ (fm : FlatModule) {rs : List Ty} (Q : Post rs) (X : XPost)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) {ts : List Ty}
    (b : TFlat rs) : Cont ts :=
  fun xs m' => ∃ f res, specInterpFlat fm f frame_ls (pushTup xs vs) b m' = res ∧ TermOk Q X res

private def mkTermJs (fm : FlatModule) {rs : List Ty} (Q : Post rs) (X : XPost)
    {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    Tup Cont sig :=
  mkFrameJs (termMkJ fm Q X) bodies frame_ls vs

private abbrev CallsTerm (fm : FlatModule) (Γ : Env) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (xs : Tup Val as) (m : Mem 64)
    (P : Post bs) (E : XPost),
    Γ f as bs xs m P E →
    ∃ bodyTf, lookupFnLinear fm f as bs = some bodyTf ∧
      ∃ fc res, specInterpFlat fm fc [] (pushTup xs []) bodyTf m = res ∧ TermOk P E res

mutual
private theorem specInterpFlat_exists_of_wp (fm : FlatModule) (Γ : Env)
    (hCalls : CallsTerm fm Γ) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
    (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (hno : tf.noStackAlloc = true) (m : Mem 64)
    (hrel : FramesRelP (TermPred fm Q X) ls_i ls_d)
    (hwp : wp Γ Q X (denote Val Cont tf vs ls_d) m) :
    ∃ fuel res, specInterpFlat fm fuel ls_i vs tf m = res ∧ TermOk Q X res := by
  cases tf with
  | let_ op k =>
    dsimp only [denote] at hwp
    tflat_wp_arg hargs dargs : denoteArgs vs op.args
    rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r, heval_op, hwp_k⟩
    obtain ⟨f, res, hrun, hok⟩ := specInterpFlat_exists_of_wp fm Γ hCalls Q X ls_i ls_d
      (pushTup r vs) k hno m hrel hwp_k
    have heval : specEvalOp vs op = some r := by
      dsimp only [specEvalOp]; rw [specEvalArgs_of_denoteArgs hargs]; exact heval_op
    refine ⟨f + 1, res, ?_, hok⟩
    dsimp only [specInterpFlat]; rw [heval]; exact hrun
  | roAddr _ _ | fnAddr _ _ => exact False.elim hwp
  | callInd fn _ args _ =>
    dsimp only [denote] at hwp
    cases h1 : denoteArg vs fn <;> cases h2 : denoteArgs vs args <;>
      simp only [h1, h2] at hwp <;> exact False.elim hwp
  | load t a k =>
    dsimp only [denote] at hwp
    tflat_wp_arg ha da : denoteArg vs a
    rcases hwp with ⟨v, hload, hwp_k⟩
    obtain ⟨f, res, hrun, hok⟩ := specInterpFlat_exists_of_wp fm Γ hCalls Q X ls_i ls_d
      (⟨t, v⟩ :: vs) k hno m hrel hwp_k
    refine ⟨f + 1, res, ?_, hok⟩
    dsimp only [specInterpFlat]
    rw [specEvalArg_of_denoteArg ha]; dsimp only
    rw [hload]; exact hrun
  | @store t v a k =>
    dsimp only [denote] at hwp
    tflat_wp_arg hv dv : denoteArg vs v
    tflat_wp_arg ha da : denoteArg vs a
    rcases hwp with ⟨⟨i, hload_int⟩, hwp_k⟩
    obtain ⟨f, res, hrun, hok⟩ := specInterpFlat_exists_of_wp fm Γ hCalls Q X ls_i ls_d vs k hno
      (storeMem m t da.val dv.val) hrel hwp_k
    refine ⟨f + 1, res, ?_, hok⟩
    dsimp only [specInterpFlat]
    rw [specEvalArg_of_denoteArg hv, specEvalArg_of_denoteArg ha]; dsimp only
    rw [hload_int]; exact hrun
  | call f bs args k =>
    dsimp only [denote] at hwp
    tflat_wp_arg hargs dargs : denoteArgs vs args
    rcases hwp with ⟨P, E, hΓ, hP, hE⟩
    rcases hCalls f _ bs (vals dargs) m P E hΓ with ⟨calleeTf, hlook, fc, resc, hrunc, hokc⟩
    cases resc with
    | outOfFuel => exact False.elim hokc
    | ub => exact False.elim hokc
    | exit g eargs m' =>
      refine ⟨fc + 1, .exit g eargs m', ?_, hE g _ eargs m' hokc⟩
      dsimp only [specInterpFlat]
      rw [specEvalArgs_of_denoteArgs hargs, hlook]; dsimp only
      rw [hrunc]
    | ok rets m' =>
      obtain ⟨fk, res, hrunk, hok⟩ := specInterpFlat_exists_of_wp fm Γ hCalls Q X ls_i ls_d
        (pushTup rets vs) k hno m' hrel (hP rets m' hokc)
      let fm_ := max fc fk
      have htc : interpResultTerminates
          (specInterpFlat fm fc [] (pushTup (vals dargs) []) calleeTf m) := by
        rw [hrunc]; trivial
      have htk :
          interpResultTerminates (specInterpFlat fm fk ls_i (pushTup rets vs) k m') := by
        rw [hrunk]; exact termOk_terminates hok
      have hcm := specInterpFlat_fuel_mono fm fc fm_ (Nat.le_max_left _ _) []
        (pushTup (vals dargs) []) calleeTf m htc
      have hkm := specInterpFlat_fuel_mono fm fk fm_ (Nat.le_max_right _ _) ls_i
        (pushTup rets vs) k m' htk
      refine ⟨fm_ + 1, res, ?_, hok⟩
      dsimp only [specInterpFlat]
      rw [specEvalArgs_of_denoteArgs hargs, hlook]; dsimp only
      rw [hcm, hrunc]; dsimp only
      rw [hkm, hrunk]
  | callTable tbl bs idx args k =>
    dsimp only [denote] at hwp
    tflat_wp_arg hidx didx : denoteArg vs idx
    tflat_wp_arg hargs dargs : denoteArgs vs args
    rcases hwp with ⟨f, hf, P, E, hΓ, hP, hE⟩
    rcases hCalls f _ bs (vals dargs) m P E hΓ with ⟨calleeTf, hlook, fc, resc, hrunc, hokc⟩
    cases resc with
    | outOfFuel => exact False.elim hokc
    | ub => exact False.elim hokc
    | exit g eargs m' =>
      refine ⟨fc + 1, .exit g eargs m', ?_, hE g _ eargs m' hokc⟩
      dsimp only [specInterpFlat]
      rw [specEvalArg_of_denoteArg hidx, specEvalArgs_of_denoteArgs hargs]; dsimp only
      rw [hf]; dsimp only
      rw [hlook]; dsimp only
      rw [hrunc]
    | ok rets m' =>
      obtain ⟨fk, res, hrunk, hok⟩ := specInterpFlat_exists_of_wp fm Γ hCalls Q X ls_i ls_d
        (pushTup rets vs) k hno m' hrel (hP rets m' hokc)
      let fm_ := max fc fk
      have htc : interpResultTerminates
          (specInterpFlat fm fc [] (pushTup (vals dargs) []) calleeTf m) := by
        rw [hrunc]; trivial
      have htk :
          interpResultTerminates (specInterpFlat fm fk ls_i (pushTup rets vs) k m') := by
        rw [hrunk]; exact termOk_terminates hok
      have hcm := specInterpFlat_fuel_mono fm fc fm_ (Nat.le_max_left _ _) []
        (pushTup (vals dargs) []) calleeTf m htc
      have hkm := specInterpFlat_fuel_mono fm fk fm_ (Nat.le_max_right _ _) ls_i
        (pushTup rets vs) k m' htk
      refine ⟨fm_ + 1, res, ?_, hok⟩
      dsimp only [specInterpFlat]
      rw [specEvalArg_of_denoteArg hidx, specEvalArgs_of_denoteArgs hargs]; dsimp only
      rw [hf]; dsimp only
      rw [hlook]; dsimp only
      rw [hcm, hrunc]; dsimp only
      rw [hkm, hrunk]
  | stackalloc _ _ _ _ _ => cases hno
  | jnz c t e =>
    dsimp only [TFlat.noStackAlloc] at hno; simp only [Bool.and_eq_true] at hno
    dsimp only [denote] at hwp
    tflat_wp_arg hc dc : denoteArg vs c
    cases hval : dc.val with
    | true =>
      obtain ⟨f, res, hrun, hok⟩ := specInterpFlat_exists_of_wp fm Γ hCalls Q X ls_i ls_d vs t
        hno.1 m hrel (hwp.1 hval)
      refine ⟨f + 1, res, ?_, hok⟩
      dsimp only [specInterpFlat]; rw [specEvalArg_of_denoteArg hc, hval]; exact hrun
    | false =>
      obtain ⟨f, res, hrun, hok⟩ := specInterpFlat_exists_of_wp fm Γ hCalls Q X ls_i ls_d vs e
        hno.2 m hrel (hwp.2 hval)
      refine ⟨f + 1, res, ?_, hok⟩
      dsimp only [specInterpFlat]; rw [specEvalArg_of_denoteArg hc, hval]; exact hrun
  | jump j args =>
    dsimp only [denote] at hwp
    tflat_wp_arg hj j' : lookupL ls_d _ j
    tflat_wp_arg hargs dargs : denoteArgs vs args
    rcases framesRelP_lookup hrel _ j j' hj with ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩
    obtain ⟨f, res, hrun, hok⟩ := hcont (vals dargs) m hwp
    refine ⟨f + 1, res, ?_, hok⟩
    dsimp only [specInterpFlat]; rw [specEvalArgs_of_denoteArgs hargs, hlook]; dsimp only
    cases listTyDecEq _ _ with
    | isTrue heq => cases heq; exact hrun
    | isFalse hne => exact absurd rfl hne
  | ret vs' =>
    dsimp only [denote] at hwp
    tflat_wp_arg hvs' dargs : denoteArgs vs vs'
    refine ⟨1, .ok (vals dargs) m, ?_, hwp⟩
    dsimp only [specInterpFlat]; rw [specEvalArgs_of_denoteArgs hvs']
  | exit f args =>
    dsimp only [denote] at hwp
    tflat_wp_arg hargs dargs : denoteArgs vs args
    refine ⟨1, .exit f (vals dargs) m, ?_, hwp⟩
    dsimp only [specInterpFlat]; rw [specEvalArgs_of_denoteArgs hargs]
  | hlt => exact False.elim hwp
  | group bodies k =>
    dsimp only [TFlat.noStackAlloc] at hno; simp only [Bool.and_eq_true] at hno
    dsimp only [denote, wp] at hwp
    let frame := specGroupFrame bodies vs
    let Js := mkTermJs fm Q X bodies (frame :: ls_i) vs
    have hrel_frame : FrameEntriesRelP (TermPred fm Q X) (frame :: ls_i) vs
        (specPushTBlocks bodies []) (pushTup Js []) :=
      frameEntriesRelP_ofTBlocks (termMkJ fm Q X) (fun _ _ {_} _ _ _ hj => hj) (frame :: ls_i) vs
        bodies
    have hrel' : FramesRelP (TermPred fm Q X) (frame :: ls_i) (pushTup Js ls_d) := by
      rw [pushTup_append Js ls_d]
      exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hrel
    have hclosed := closed_of_mkTermJs fm Γ hCalls Q X (frame :: ls_i) vs (pushTup Js ls_d)
      hrel' bodies hno.1
    obtain ⟨f, res, hrun, hok⟩ := specInterpFlat_exists_of_wp fm Γ hCalls Q X (frame :: ls_i)
      (pushTup Js ls_d) vs k hno.2 m hrel' (hwp Js hclosed)
    exact ⟨f + 1, res, hrun, hok⟩

private theorem closed_of_mkTermJs (fm : FlatModule) (Γ : Env) (hCalls : CallsTerm fm Γ)
    {rs : List Ty} (Q : Post rs) (X : XPost) (frame_ls : List (GroupFrame rs))
    (vs : List ((t : Ty) × Val t)) (ls_d' : List ((ts : List Ty) × Cont ts))
    (hrel : FramesRelP (TermPred fm Q X) frame_ls ls_d') :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → bodies.noStackAlloc = true →
    Closed Γ Q X (denoteB Val Cont bodies vs ls_d') (mkTermJs fm Q X bodies frame_ls vs)
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, hno => by
    dsimp only [TBlocks.noStackAlloc] at hno; simp only [Bool.and_eq_true] at hno
    dsimp only [denoteB, Closed, mkTermJs, mkFrameJs]
    refine ⟨fun xs m' hwp_b => ?_,
      closed_of_mkTermJs fm Γ hCalls Q X frame_ls vs ls_d' hrel bs hno.2⟩
    exact specInterpFlat_exists_of_wp fm Γ hCalls Q X frame_ls ls_d' (pushTup xs vs) b hno.1 m'
      hrel hwp_b
end

private theorem moduleOk_prefix_callsTerm {Γ : Env} {M : Module} [hnoM : ModuleNoStackAlloc M]
    {fm : FlatModule}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (href : fm.Refines M) :
    ∀ (k : Nat) (hk : k ≤ M.fns.length) (i : Nat) (hi : i < k)
      (xs : Tup Val (M.fns[i]'(by omega)).as) (m : Mem 64)
      (Q : Post (M.fns[i]'(by omega)).rs) (X : XPost),
      let fn := M.fns[i]'(by omega)
      Γ fn.name fn.as fn.rs xs m Q X →
      ∃ fc res, specInterpFlat fm fc [] (pushTup xs []) (reifyFunc fn.body) m = res ∧
        TermOk Q X res := by
  intro k
  induction k with
  | zero => intro _ _ hi; omega
  | succ k ih =>
    intro hk i hi xs m Q X fn hΓ
    have hsplit : M.fns = M.fns.take i ++ fn :: M.fns.drop (i + 1) := by
      have hi' : i < M.fns.length := by omega
      have hdrop := List.drop_eq_getElem_cons hi'
      change M.fns = M.fns.take i ++ M.fns[i] :: M.fns.drop (i + 1)
      rw [← hdrop, List.take_append_drop]
    have ⟨hwf, _, _⟩ := hM.fnsOk (M.fns.take i) fn (M.fns.drop (i + 1)) hsplit
    have hrenorm := Func.renorm_spec hwf (hM.wp_restrict hsplit hΓ)
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
    have hCalls : CallsTerm fm (Env.restrict Γ
        ((M.fns.take i).map Fn.sig ++ M.externs.map Extern.sig)) := by
      intro g as bs ys m' P E hg
      obtain ⟨hmem_sig, hg'⟩ := hg
      simp only [hext, List.map_nil, List.append_nil, List.mem_map] at hmem_sig
      rcases hmem_sig with ⟨fn', hfn'_mem, hsig⟩
      rw [List.mem_take_iff_getElem] at hfn'_mem
      rcases hfn'_mem with ⟨j, hj_lt, rfl⟩
      have hgn : M.fns[j].name = g := congrArg (·.1) hsig
      have hga : M.fns[j].as = as := congrArg (·.2.1) hsig
      have hgb : M.fns[j].rs = bs := congrArg (·.2.2) hsig
      have hj_i : j < i := Nat.lt_of_lt_of_le hj_lt (Nat.min_le_left ..)
      have hj_len : j < M.fns.length := Nat.lt_of_lt_of_le hj_lt (Nat.min_le_right ..)
      subst hgn hga hgb
      have hlook := lookupFnLinear_of_mem href hM.nodup (List.getElem_mem hj_len)
      obtain ⟨fc, res, hrunc, hokc⟩ := ih (by omega) j (by omega) ys m' P E hg'
      exact ⟨reifyFunc M.fns[j].body, hlook, fc, res, hrunc, hokc⟩
    exact specInterpFlat_exists_of_wp fm _ hCalls Q X [] [] (pushTup xs [])
      (reifyFunc fn.body) (hnoM.fn_noStackAlloc (List.getElem_mem (by omega))) m .nil hrenorm

private theorem fn_eq_of_name_eq : ∀ {fns : List Fn}, (fns.map Fn.name).Nodup →
    ∀ {f g : Fn}, f ∈ fns → g ∈ fns → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => nomatch hf
  | _ :: _, hnd, f, g, hf, hg, hnm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd hnm.symm (hnd.1 g hg')
    · exact absurd hnm (hnd.1 f hf')
    · exact fn_eq_of_name_eq hnd.2 hf' hg' hnm

private theorem qbeCallSpec_exists_specInterp_onArena {U : QbeUnit}
    [hnoU : ModuleNoStackAlloc U.mod]
    {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (hspec : QbeCallSpec U fn abi dom post)
    (hext : U.mod.externs = []) {ins : NativeInputs} (hdom : dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs abi.scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ (body : Func (nativeSig abi.args.toList) [i64]),
      (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ U.mod.fns ∧
      ∃ fuel rets m' outs,
        specInterpFlat (FlatModule.ofModule U.mod) fuel []
          (pushTup (nativeArgs inBufs scrBufs abi.args.toList) []) (reifyFunc body) m =
            .ok rets m' ∧
        ArenaReadsOuts m' scrBufs abi.outs outs ∧
        post ins ⟨rets.1, outs⟩ := by
  obtain ⟨body, hmem, _, _, hwp0⟩ := hspec
  have hwp_in := hwp0 ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have hwf := (U.modOk.fnsOk pre ⟨fn, nativeSig abi.args.toList, [i64], body⟩ post' hsplit).1
  have hcalls :=
    (U.modOk.fnsOk pre ⟨fn, nativeSig abi.args.toList, [i64], body⟩ post' hsplit).2.1
  let fm := FlatModule.ofModule U.mod
  have href := FlatModule.ofModule_refines U.mod
  let Γ_pre := Env.restrict U.env (pre.map Fn.sig ++ U.mod.externs.map Extern.sig)
  have hpre_calls : CallsTerm fm Γ_pre := by
    intro g as bs ys m' P E ⟨hmem_sig, hg⟩
    simp only [hext, List.map_nil, List.append_nil, List.mem_map] at hmem_sig
    rcases hmem_sig with ⟨fn', hfn'_mem, hsig⟩
    have hi_pre : fn' ∈ U.mod.fns.take pre.length := by
      have : U.mod.fns.take pre.length = pre := by simp [hsplit]
      rwa [this]
    rw [List.mem_take_iff_getElem] at hi_pre
    rcases hi_pre with ⟨j, hj_lt, rfl⟩
    have hj_len : j < U.mod.fns.length := Nat.lt_of_lt_of_le hj_lt (Nat.min_le_right ..)
    have hname : U.mod.fns[j].name = g := congrArg (·.1) hsig
    have has : U.mod.fns[j].as = as := congrArg (·.2.1) hsig
    have hrs : U.mod.fns[j].rs = bs := congrArg (·.2.2) hsig
    subst hname has hrs
    have hlook := lookupFnLinear_of_mem href U.modOk.nodup (List.getElem_mem hj_len)
    obtain ⟨fc, res, hrunc, hokc⟩ := moduleOk_prefix_callsTerm U.modOk hext href
      U.mod.fns.length (Nat.le_refl _) j hj_len ys m' P E hg
    exact ⟨reifyFunc U.mod.fns[j].body, hlook, fc, res, hrunc, hokc⟩
  have hwp_pre : Func.wp Γ_pre body (nativeArgs inBufs scrBufs abi.args.toList) m
      (fun rets m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
    wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) (nativeArgs inBufs scrBufs abi.args.toList)
        (Tup.units _))
      hcalls (fun _ _ _ hmem_g _ _ _ _ hg => ⟨hmem_g, hg⟩) m hwp_in
  have hrenorm := Func.renorm_spec hwf hwp_pre
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
  obtain ⟨fuel, res, hrun, hok⟩ := specInterpFlat_exists_of_wp fm _ hpre_calls _ _ [] []
    (pushTup (nativeArgs inBufs scrBufs abi.args.toList) []) (reifyFunc body)
    (hnoU.fn_noStackAlloc hmem) m .nil hrenorm
  cases res with
  | outOfFuel => exact False.elim hok
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok rets m' =>
    obtain ⟨outs, hreads, hpost⟩ := hok
    exact ⟨body, hmem, fuel, rets, m', outs, hrun, hreads, hpost⟩

private theorem qbeCallSpec_elim_on_dom {U : QbeUnit} [ModuleNoStackAlloc U.mod]
    {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (hspec : QbeCallSpec U fn abi dom post)
    (hext : U.mod.externs = []) {ins : NativeInputs} (hdom : dom ins = true) :
    ∃ obs, post ins obs := by
  have hndom := hspec.arenaDom_of_dom hdom
  obtain ⟨inBufs, scrBufs, m, hin, hscr, hnwi, hnws, hm⟩ :=
    exists_arena_of_nativeArenaDom (Nat.le_refl _) hndom
  obtain ⟨_, _, _, rets, _, outs, _, _, hpost⟩ :=
    qbeCallSpec_exists_specInterp_onArena hspec hext hdom hin hscr hnwi hnws hm
  exact ⟨⟨rets.1, outs⟩, hpost⟩

public theorem nativeProc_consistent_closed {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    {ins : NativeInputs}
    (hext : P.unit.mod.externs = []) (hdom : P.dom ins = true) :
    ¬ QbeCallSpec P.unit P.fn P.abi P.dom (fun _ _ => False) ∧
    ¬ QbeCallSpec P.unit P.fn P.abi P.dom (fun ins' _ => ins' ≠ ins) := by
  refine ⟨fun hfalse => ?_, fun hne => ?_⟩
  · obtain ⟨_, hf⟩ := qbeCallSpec_elim_on_dom hfalse hext hdom; exact hf
  · obtain ⟨_, hneq⟩ := qbeCallSpec_elim_on_dom hne hext hdom; exact hneq rfl

private theorem returns_of_specInterp_onArena {P : NativeProc} {ins : NativeInputs}
    (hext : P.unit.mod.externs = []) (hdom : P.dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs P.abi.scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m)
    {body : Func (nativeSig P.abi.args.toList) [i64]}
    (hmem : (⟨P.fn, nativeSig P.abi.args.toList, [i64], body⟩ : Fn) ∈ P.unit.mod.fns)
    {fuel : Nat} {rets : Tup Val [i64]} {m' : Mem 64} {outs : NativeOutputs}
    (hrun : specInterpFlat (FlatModule.ofModule P.unit.mod) fuel []
      (pushTup (nativeArgs inBufs scrBufs P.abi.args.toList) []) (reifyFunc body) m =
        .ok rets m')
    (hreads : ArenaReadsOuts m' scrBufs P.abi.outs outs) :
    P.Returns ins ⟨rets.1, outs⟩ := by
  refine ⟨hdom, fun post' hspec' => ?_⟩
  obtain ⟨body', hmem', hwf', hwp_mod'⟩ :=
    qbeCallSpec_wp_ofModule hspec' hext hdom hin hscr hnwi hnws hm
  have hnd : (P.unit.mod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp P.unit.modOk.nodup).1
  have hfn_eq := fn_eq_of_name_eq hnd hmem' hmem rfl
  cases hfn_eq
  have hrenorm' := Func.renorm_spec hwf' hwp_mod'
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm'
  let fm := FlatModule.ofModule P.unit.mod
  have hEnv := flatEnv_sound_of_moduleOk P.unit.modOk hext (FlatModule.ofModule_refines P.unit.mod)
  have hok := specInterpFlat_sound fm _ hEnv fuel _ _ [] []
    (pushTup (nativeArgs inBufs scrBufs P.abi.args.toList) []) (reifyFunc body) m .nil hrenorm'
  rw [hrun] at hok; dsimp only [SpecOk] at hok
  obtain ⟨outs', hreads', hpost'⟩ := hok
  rw [ArenaReadsOuts.unique hreads hreads']; exact hpost'

public theorem interpModule_exists_returns {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    {ins : NativeInputs}
    (hext : P.unit.mod.externs = []) (hdom : P.dom ins = true) :
    ∃ obs, P.Returns ins obs ∧ P.post ins obs := by
  obtain ⟨inBufs, scrBufs, m, hin, hscr, hnwi, hnws, hm⟩ :=
    exists_arena_of_nativeArenaDom (Nat.le_refl _) (P.spec.arenaDom_of_dom hdom)
  obtain ⟨_, hmem, fuel, rets, m', outs, hrun, hreads, _⟩ :=
    qbeCallSpec_exists_specInterp_onArena P.spec hext hdom hin hscr hnwi hnws hm
  have hret := returns_of_specInterp_onArena hext hdom hin hscr hnwi hnws hm hmem hrun hreads
  exact ⟨⟨rets.1, outs⟩, hret, NativeProc.post_of_returns hret⟩

public theorem interpFlatCall_exists_of_dom {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    {ins : NativeInputs}
    (hext : P.unit.mod.externs = []) (hdom : P.dom ins = true)
    (hfit : arenaFitsList ins P.abi.scratch = true) :
    ∃ fuel obs, interpFlatCall (FlatModule.ofModule P.unit.mod) P.fn P.abi ins fuel = .ok obs ∧
      P.Returns ins obs ∧ P.post ins obs := by
  have hwf_abi := P.spec.abi_wellFormed_of_dom hdom
  have hfit_ba : arenaFits (inputsToByteArrays ins) P.abi.scratch = true := by
    rw [arenaFits_inputsToByteArrays]; exact hfit
  have hin := arenaInit_matchesInputs ins P.abi.scratch
  have hscr := arenaInit_matchesScratch (inputsToByteArrays ins) P.abi.scratch
  rw [inputsToByteArrays_size] at hscr
  obtain ⟨hnwi, hnws⟩ := arenaInit_noWrap (inputsToByteArrays ins) P.abi.scratch hfit_ba
  rw [inputsToByteArrays_size] at hnwi hnws
  have hm := arenaInit_arenaMem (inputsToByteArrays ins) P.abi.scratch hfit_ba
  rw [inputsToByteArrays_size] at hm
  obtain ⟨_, hmem, fuel, rets, m', outs, hrun, hreads, _⟩ :=
    qbeCallSpec_exists_specInterp_onArena P.spec hext hdom hin hscr hnwi hnws hm
  have hret := returns_of_specInterp_onArena hext hdom hin hscr hnwi hnws hm hmem hrun hreads
  have hcall : interpFlatCall (FlatModule.ofModule P.unit.mod) P.fn P.abi ins fuel =
      .ok ⟨rets.1, outs⟩ := by
    unfold interpFlatCall
    rw [ite_true_of (by simp [hwf_abi, hfit] :
      (P.abi.wellFormed ins.size && arenaFitsList ins P.abi.scratch) = true)]
    rw [lookupFnLinear_of_mem (FlatModule.ofModule_refines P.unit.mod) P.unit.modOk.nodup hmem]
    dsimp only; rw [hrun]; dsimp only; rw [readOutsMem_of_arenaReadsOuts hreads]
  exact ⟨fuel, ⟨rets.1, outs⟩, hcall, hret, NativeProc.post_of_returns hret⟩

public theorem interpFlatCallBA_exists_of_dom {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    {ins : NativeInputs}
    (hext : P.unit.mod.externs = []) (hdom : P.dom ins = true)
    (hfit : arenaFitsList ins P.abi.scratch = true) :
    ∃ fuel obs,
      (interpFlatCallBA (FlatModule.ofModule P.unit.mod) P.fn P.abi
        (inputsToByteArrays ins) fuel).toCallResult = .ok obs ∧
      P.Returns ins obs ∧ P.post ins obs := by
  obtain ⟨fuel, obs, hcall, hret, hpost⟩ := interpFlatCall_exists_of_dom hext hdom hfit
  exact ⟨fuel, obs, by rw [interpFlatCallBA_eq_interpFlatCall, hcall], hret, hpost⟩

end LeanQbe.T.Native
