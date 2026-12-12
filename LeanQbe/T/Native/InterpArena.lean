module

public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas

/-!
# Fast Multi-Region `ByteArray` Arena (`LeanQbe.T.Native.InterpArena`)

ISA-independent, pure-Lean (`0` `@[extern]`, `0` `unsafe`, `<= std3`) concrete arena model using
multiple 4096-byte page-aligned `ByteArray` regions starting at `0x1000` (stride
`(len / 4096 + 1) * 4096`, matching `LeanQbe.Native.Code.call`). Inter-buffer gaps remain unmapped
so partial-overlap out-of-bounds loads/stores return `.ub` (`none`) identically to `Kraken.Mem 64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Arena Layout Geometry -/

/-- Fixed base virtual address of the first arena region. -/
@[expose] public def arenaBaseAddr : Nat := 0x1000

/-- 4096-byte page-aligned region stride matching `LeanQbe.Native.Code.call`. -/
@[expose] public def arenaStride (len : Nat) : Nat :=
  (len / 4096 + 1) * 4096

public theorem arenaStride_gt (len : Nat) : len < arenaStride len := by
  unfold arenaStride
  have hdm := Nat.div_add_mod len 4096
  have hmod := Nat.mod_lt len (by decide : 0 < 4096)
  omega

@[expose] public def arenaEndInputsLoop (inputs : Array ByteArray) (i cursor : Nat) : Nat :=
  if h : i < inputs.size then
    arenaEndInputsLoop inputs (i + 1) (cursor + arenaStride inputs[i].size)
  else
    cursor
termination_by inputs.size - i

@[expose] public def arenaEndScratchLoop (scratch : ScratchSpec) (j cursor : Nat) : Nat :=
  if h : j < scratch.size then
    arenaEndScratchLoop scratch (j + 1) (cursor + arenaStride scratch[j])
  else
    cursor
termination_by scratch.size - j

/-- End virtual address after laying out all input and scratch buffers at `arenaStride`. -/
@[expose] public def arenaEnd (inputs : Array ByteArray) (scratch : ScratchSpec) : Nat :=
  let c1 := arenaEndInputsLoop inputs 0 arenaBaseAddr
  arenaEndScratchLoop scratch 0 c1

@[expose] public def arenaEndInputsList (inputs : List (List UInt8)) (cursor : Nat) : Nat :=
  match inputs with
  | [] => cursor
  | bs :: rest => arenaEndInputsList rest (cursor + arenaStride bs.length)

@[expose] public def arenaEndScratchList (scratch : List Nat) (cursor : Nat) : Nat :=
  match scratch with
  | [] => cursor
  | sz :: rest => arenaEndScratchList rest (cursor + arenaStride sz)

/-- List-level version of `arenaEnd` over `NativeInputs` and `ScratchSpec`. -/
@[expose] public def arenaEndList (inputs : NativeInputs) (scratch : ScratchSpec) : Nat :=
  arenaEndScratchList scratch.toList (arenaEndInputsList inputs.toList arenaBaseAddr)

/-- Decidable check that the 4096B-strided multi-region layout fits strictly below `2^64`. -/
@[expose] public def arenaFits (inputs : Array ByteArray) (scratch : ScratchSpec) : Bool :=
  decide (arenaEnd inputs scratch < 2 ^ 64)

/-- List-level version of `arenaFits`. -/
@[expose] public def arenaFitsList (inputs : NativeInputs) (scratch : ScratchSpec) : Bool :=
  decide (arenaEndList inputs scratch < 2 ^ 64)

/-- Convert `NativeInputs` (`Array (List UInt8)`) to `Array ByteArray`. -/
@[expose] public def inputsToByteArrays (inputs : NativeInputs) : Array ByteArray :=
  inputs.map fun bs => ⟨bs.toArray⟩

public theorem inputsToByteArrays_size (inputs : NativeInputs) :
    (inputsToByteArrays inputs).size = inputs.size := by
  simp [inputsToByteArrays]

/-! ## 2. `ArenaMem` Representation & Initialization -/

/-- Multi-region linear-array memory: `(baseAddr, buffer)` pairs sorted with strict gaps. -/
public structure ArenaMem where
  regions : Array (UInt64 × ByteArray)
  deriving Inhabited

@[expose] public def initInputsLoop (inputs : Array ByteArray) (i cursor : Nat)
    (acc : Array (UInt64 × ByteArray)) : Nat × Array (UInt64 × ByteArray) :=
  if h : i < inputs.size then
    let ba := inputs[i]
    initInputsLoop inputs (i + 1) (cursor + arenaStride ba.size)
      (acc.push (UInt64.ofNat cursor, ba))
  else
    (cursor, acc)
termination_by inputs.size - i

@[expose] public def initScratchLoop (scratch : ScratchSpec) (j cursor : Nat)
    (acc : Array (UInt64 × ByteArray)) : Nat × Array (UInt64 × ByteArray) :=
  if h : j < scratch.size then
    let sz := scratch[j]
    let ba : ByteArray := ⟨Array.replicate sz 0⟩
    initScratchLoop scratch (j + 1) (cursor + arenaStride sz)
      (acc.push (UInt64.ofNat cursor, ba))
  else
    (cursor, acc)
termination_by scratch.size - j

/-- Initialize a page-strided multi-region arena holding `inputs` followed by zero-filled
`scratch` buffers, starting at `0x1000`. -/
@[expose] public def ArenaMem.init (inputs : Array ByteArray) (scratch : ScratchSpec) :
    ArenaMem :=
  let empty : Array (UInt64 × ByteArray) := Array.emptyWithCapacity (inputs.size + scratch.size)
  let (c1, rs1) := initInputsLoop inputs 0 arenaBaseAddr empty
  let (_, rs2) := initScratchLoop scratch 0 c1 rs1
  ⟨rs2⟩

@[expose] public def arenaMemRegionList (rs : List (UInt64 × ByteArray)) :
    List (BitVec 64 × List UInt8) :=
  rs.map fun p => (p.1.toBitVec, p.2.data.toList)

@[expose] public def ArenaMem.inBufs (arena : ArenaMem) (numInputs : Nat) :
    List (BitVec 64 × List UInt8) :=
  arenaMemRegionList (arena.regions.toList.take numInputs)

@[expose] public def ArenaMem.scrBufs (arena : ArenaMem) (numInputs : Nat) :
    List (BitVec 64 × List UInt8) :=
  arenaMemRegionList (arena.regions.toList.drop numInputs)

/-- Evaluate a C ABI argument against an `ArenaMem` holding `numInputs` input buffers followed by
scratch buffers. -/
@[expose] public def ArenaMem.evalNativeArg (arena : ArenaMem) (numInputs : Nat) :
    NativeArg → BitVec 64
  | .imm v => v.toBitVec
  | .ptr i =>
    if i < numInputs then
      match arena.regions[i]? with
      | some (p, _) => p.toBitVec
      | none => 0#64
    else 0#64
  | .len i =>
    if i < numInputs then
      match arena.regions[i]? with
      | some (_, ba) => BitVec.ofNat 64 ba.size
      | none => 0#64
    else 0#64
  | .scratchPtr j =>
    match arena.regions[numInputs + j]? with
    | some (p, _) => p.toBitVec
    | none => 0#64
  | .scratchLen j =>
    match arena.regions[numInputs + j]? with
    | some (_, ba) => BitVec.ofNat 64 ba.size
    | none => 0#64

/-! ## 3. Binary-Search Region Lookup, `O(1)` Load/Store, Output Read-Back -/

@[expose] public def findRegionAux (regions : Array (UInt64 × ByteArray))
    (addr : UInt64) (lo hi : Nat) (hhi : hi ≤ regions.size) : Option (Nat × Nat) :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    have hmid : mid < regions.size := by omega
    let p := regions[mid]
    if addr < p.1 then
      findRegionAux regions addr lo mid (by omega)
    else
      let off := (addr - p.1).toNat
      if off < p.2.size then
        some (mid, off)
      else
        findRegionAux regions addr (mid + 1) hi hhi
  else
    none
termination_by hi - lo

/-- Locate the unique region `(idx, off)` containing `addr`, if any. -/
@[expose] public def findRegion (regions : Array (UInt64 × ByteArray))
    (addr : UInt64) : Option (Nat × Nat) :=
  findRegionAux regions addr 0 regions.size (Nat.le_refl _)

/-- Fast typed load matching `LeanQbe.T.loadVal` over `ArenaMem`, using unboxed `UInt64` shifts
and `ByteArray.get!` on 1/2/4/8-byte scalar loads and `readNatLELoop` for wide/pair types. -/
@[expose] public def ArenaMem.loadVal (arena : ArenaMem) (t : Ty) (addr : BitVec 64) :
    Option (Val t) :=
  let nb := t.bytes
  if nb == 0 then
    match t with
    | .bool => none
    | .bits n => some (ofBits (.bits n) (BitVec.ofNat n 0))
    | .float f => some (ofBits (.float f) (BitVec.ofNat f.width 0))
    | .pair x y => some (ofBits (.pair x y) (BitVec.ofNat (x.size + y.size) 0))
  else
    match findRegion arena.regions (UInt64.ofBitVec addr) with
    | none => none
    | some (idx, off) =>
      let ba := arena.regions[idx]!.2
      if off + nb ≤ ba.size then
        match t with
        | .bool =>
          let b := ba.get! off
          if b == 0 then some false
          else if b == 1 then some true
          else none
        | .bits n => some (ofBits (.bits n) (BitVec.ofNat n (readBytesNatIn ba off nb)))
        | .float f => some (ofBits (.float f) (BitVec.ofNat f.width (readBytesNatIn ba off nb)))
        | .pair x y =>
          some (ofBits (.pair x y) (BitVec.ofNat (x.size + y.size) (readBytesNatIn ba off nb)))
      else
        none

/-- Fast in-place store matching `LeanQbe.T.storeMem` over `ArenaMem`, returning `none` if any byte
in `[addr, addr + t.bytes)` is unmapped. Uses `Array.swapAt` so the target `ByteArray` is updated
at reference count `1` in `O(1)`. -/
@[expose] public def ArenaMem.storeMem (arena : ArenaMem) (t : Ty) (addr : BitVec 64)
    (v : Val t) : Option ArenaMem :=
  let nb := t.bytes
  if nb == 0 then
    some arena
  else
    match findRegion arena.regions (UInt64.ofBitVec addr) with
    | none => none
    | some (idx, off) =>
      let rs := arena.regions
      if h : idx < rs.size then
        let baSize := rs[idx].2.size
        if off + nb ≤ baSize then
          have hrs1 : (rs.swapAt idx (0, ByteArray.empty)).2.size = rs.size :=
            Array.size_swapAt h
          let sw := rs.swapAt idx (0, ByteArray.empty)
          let base := sw.1.1
          let raw := (toBits t v).toNat
          let ba' := writeBytesNatIn sw.1.2 off nb raw
          some ⟨sw.2.set idx (base, ba') (hrs1 ▸ h)⟩
        else
          none
      else
        none

@[expose] public def readSlicesLoop (arena : ArenaMem) (numInputs : Nat)
    (reads : Array (Nat × Nat × Nat)) (i : Nat) (acc : Array ByteArray) :
    Option (Array ByteArray) :=
  if h : i < reads.size then
    let (j, off, len) := reads[i]
    match arena.regions[numInputs + j]? with
    | none => none
    | some (_, ba) =>
      if off + len ≤ ba.size then
        let slice := if len == 0 then ByteArray.empty else ba.extract off (off + len)
        readSlicesLoop arena numInputs reads (i + 1) (acc.push slice)
      else
        none
  else
    some acc
termination_by reads.size - i

/-- Dynamic scratch slice read-back `(scratchIdx, off, len)` returning `Array ByteArray`. -/
@[expose] public def ArenaMem.readSlices (arena : ArenaMem) (numInputs : Nat)
    (reads : Array (Nat × Nat × Nat)) : Option (Array ByteArray) :=
  readSlicesLoop arena numInputs reads 0 (Array.emptyWithCapacity reads.size)

@[expose] public def readOutsLoop (arena : ArenaMem) (numInputs : Nat)
    (outsSpec : Array (Nat × Nat)) (i : Nat) (acc : NativeOutputs) :
    Option NativeOutputs :=
  if h : i < outsSpec.size then
    let (j, len) := outsSpec[i]
    match arena.regions[numInputs + j]? with
    | none => none
    | some (_, ba) =>
      if len ≤ ba.size then
        let bs := if len == 0 then [] else (ba.extract 0 len).data.toList
        readOutsLoop arena numInputs outsSpec (i + 1) (acc.push bs)
      else
        none
  else
    some acc
termination_by outsSpec.size - i

/-- Read back ABI output slices `(scratchIdx, byteLen)` into `NativeOutputs`. -/
@[expose] public def ArenaMem.readOuts (arena : ArenaMem) (numInputs : Nat)
    (outsSpec : Array (Nat × Nat)) : Option NativeOutputs :=
  readOutsLoop arena numInputs outsSpec 0 (Array.emptyWithCapacity outsSpec.size)

/-! ## 4. Refinement Invariant & Proofs (`<= std3`) -/

/-- No 64-bit address wraparound in any region of `arena`. -/
@[expose] public def ArenaMem.NoWrap (arena : ArenaMem) : Prop :=
  ∀ (i : Nat) (hi : i < arena.regions.size),
    arena.regions[i].1.toNat + arena.regions[i].2.size < 2 ^ 64

/-- Strictly gapped sorted region layout: every earlier region ends strictly before the next
region starts (guarantees at least one unmapped guard byte between regions). -/
@[expose] public def ArenaMem.Gapped (arena : ArenaMem) : Prop :=
  ∀ (i j : Nat) (hi : i < arena.regions.size) (hj : j < arena.regions.size),
    i < j → arena.regions[i].1.toNat + arena.regions[i].2.size < arena.regions[j].1.toNat

/-- Every region of `arena` matches `inputs` and `scratch` byte lengths. -/
public structure ArenaHasSizes (arena : ArenaMem) (inputs : Array ByteArray)
    (scratch : ScratchSpec) : Prop where
  size_eq : arena.regions.size = inputs.size + scratch.size
  in_size : ∀ (i : Nat) (hi : i < inputs.size),
    (arena.regions[i]'(size_eq ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))).2.size =
      inputs[i].size
  scr_size : ∀ (j : Nat) (hj : j < scratch.size),
    (arena.regions[inputs.size + j]'(size_eq ▸ Nat.add_lt_add_left hj _)).2.size =
      scratch[j]

/-- Refinement invariant connecting `ArenaMem` to `Kraken.Mem 64`. -/
@[expose] public def ArenaRefines (arena : ArenaMem) (m : Mem 64) : Prop :=
  arena.NoWrap ∧ arena.Gapped ∧ arenaMem (arenaMemRegionList arena.regions.toList) m

/-! ### 4.1 Geometry & `ArenaMem.init` Lemmas -/

private theorem u64_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem u64_bv_add_toNat (p : UInt64) (i : Nat) (h : p.toNat + i < 2 ^ 64) :
    (p.toBitVec + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (p.toNat + i % 2 ^ 64) % 2 ^ 64 = p.toNat + i
  have hi : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [hi, Nat.mod_eq_of_lt h]

private def layoutStrided (cursor : Nat) : List ByteArray → List (UInt64 × ByteArray)
  | [] => []
  | ba :: rest => (UInt64.ofNat cursor, ba) :: layoutStrided (cursor + arenaStride ba.size) rest

private def endStrided (cursor : Nat) : List ByteArray → Nat
  | [] => cursor
  | ba :: rest => endStrided (cursor + arenaStride ba.size) rest

private theorem layoutStrided_length (cursor : Nat) (bas : List ByteArray) :
    (layoutStrided cursor bas).length = bas.length := by
  induction bas generalizing cursor <;> simp [layoutStrided, *]

private theorem endStrided_ge (cursor : Nat) (bas : List ByteArray) :
    cursor ≤ endStrided cursor bas := by
  induction bas generalizing cursor with
  | nil => exact Nat.le_refl _
  | cons ba rest ih =>
    have h1 := ih (cursor + arenaStride ba.size)
    change cursor ≤ endStrided (cursor + arenaStride ba.size) rest
    omega

private theorem layoutStrided_append (cursor : Nat) (xs ys : List ByteArray) :
    layoutStrided cursor (xs ++ ys) =
      layoutStrided cursor xs ++ layoutStrided (endStrided cursor xs) ys := by
  induction xs generalizing cursor with
  | nil => simp [layoutStrided, endStrided]
  | cons ba rest ih => simp [layoutStrided, endStrided, ih]

private theorem endStrided_append (cursor : Nat) (xs ys : List ByteArray) :
    endStrided cursor (xs ++ ys) = endStrided (endStrided cursor xs) ys := by
  induction xs generalizing cursor with
  | nil => rfl
  | cons ba rest ih => simp [endStrided, ih]

private theorem layoutStrided_getElem_snd (cursor : Nat) (bas : List ByteArray) (k : Nat)
    (hk : k < bas.length) :
    ((layoutStrided cursor bas)[k]'(by rw [layoutStrided_length]; exact hk)).2 = bas[k] := by
  induction bas generalizing cursor k with
  | nil => cases hk
  | cons ba rest ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih _ k' (Nat.lt_of_succ_lt_succ hk)

private theorem layoutStrided_props (cursor : Nat) (bas : List ByteArray)
    (hfit : endStrided cursor bas < 2 ^ 64) :
    (∀ (k : Nat) (hk : k < (layoutStrided cursor bas).length),
      (layoutStrided cursor bas)[k].1.toNat + (layoutStrided cursor bas)[k].2.size < 2 ^ 64) ∧
    (∀ (k : Nat) (hk : k < (layoutStrided cursor bas).length),
      (layoutStrided cursor bas)[k].1.toNat + (layoutStrided cursor bas)[k].2.size <
        endStrided cursor bas) ∧
    (∀ (a b : Nat) (ha : a < (layoutStrided cursor bas).length)
        (hb : b < (layoutStrided cursor bas).length), a < b →
      (layoutStrided cursor bas)[a].1.toNat + (layoutStrided cursor bas)[a].2.size <
        (layoutStrided cursor bas)[b].1.toNat) ∧
    (∀ (k : Nat) (hk : k < (layoutStrided cursor bas).length),
      cursor ≤ (layoutStrided cursor bas)[k].1.toNat) := by
  induction bas generalizing cursor with
  | nil =>
    exact ⟨(fun _ hk => nomatch hk), (fun _ hk => nomatch hk),
      (fun _ _ ha => nomatch ha), (fun _ hk => nomatch hk)⟩
  | cons ba rest ih =>
    have hstride := arenaStride_gt ba.size
    have hge := endStrided_ge (cursor + arenaStride ba.size) rest
    have hfit' : endStrided (cursor + arenaStride ba.size) rest < 2 ^ 64 := hfit
    have hcur_lt : cursor < 2 ^ 64 := by omega
    obtain ⟨ih_nw, ih_end, ih_gap, ih_low⟩ := ih (cursor + arenaStride ba.size) hfit'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        simp only [layoutStrided, List.getElem_cons_zero]
        rw [u64_ofNat_toNat_lt hcur_lt]; omega
      | succ k' => exact ih_nw k' (Nat.lt_of_succ_lt_succ hk)
    · intro k hk
      cases k with
      | zero =>
        simp only [layoutStrided, List.getElem_cons_zero, endStrided]
        rw [u64_ofNat_toNat_lt hcur_lt]; omega
      | succ k' => exact ih_end k' (Nat.lt_of_succ_lt_succ hk)
    · intro a b ha hb hab
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          simp only [layoutStrided, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [u64_ofNat_toNat_lt hcur_lt]
          have hlb := ih_low b' (Nat.lt_of_succ_lt_succ hb)
          omega
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          exact ih_gap a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) (by omega)
    · intro k hk
      cases k with
      | zero =>
        simp only [layoutStrided, List.getElem_cons_zero]
        rw [u64_ofNat_toNat_lt hcur_lt]; exact Nat.le_refl _
      | succ k' =>
        have hlb := ih_low k' (Nat.lt_of_succ_lt_succ hk)
        exact Nat.le_trans (by omega) hlb

private theorem arenaEndInputsLoop_step (inputs : Array ByteArray) (i cursor : Nat) :
    arenaEndInputsLoop inputs i cursor =
      if h : i < inputs.size then
        arenaEndInputsLoop inputs (i + 1) (cursor + arenaStride inputs[i].size)
      else cursor := by
  delta arenaEndInputsLoop arenaEndInputsLoop._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem arenaEndScratchLoop_step (scratch : ScratchSpec) (j cursor : Nat) :
    arenaEndScratchLoop scratch j cursor =
      if h : j < scratch.size then
        arenaEndScratchLoop scratch (j + 1) (cursor + arenaStride scratch[j])
      else cursor := by
  delta arenaEndScratchLoop arenaEndScratchLoop._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem initInputsLoop_step (inputs : Array ByteArray) (i cursor : Nat)
    (acc : Array (UInt64 × ByteArray)) :
    initInputsLoop inputs i cursor acc =
      if h : i < inputs.size then
        initInputsLoop inputs (i + 1) (cursor + arenaStride inputs[i].size)
          (acc.push (UInt64.ofNat cursor, inputs[i]))
      else (cursor, acc) := by
  delta initInputsLoop initInputsLoop._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem initScratchLoop_step (scratch : ScratchSpec) (j cursor : Nat)
    (acc : Array (UInt64 × ByteArray)) :
    initScratchLoop scratch j cursor acc =
      if h : j < scratch.size then
        initScratchLoop scratch (j + 1) (cursor + arenaStride scratch[j])
          (acc.push (UInt64.ofNat cursor, ⟨Array.replicate scratch[j] 0⟩))
      else (cursor, acc) := by
  delta initScratchLoop initScratchLoop._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem arenaEndInputsLoop_eq_strided (inputs : Array ByteArray) (i : Nat)
    (hi : i ≤ inputs.size) (cursor : Nat) :
    arenaEndInputsLoop inputs i cursor = endStrided cursor (inputs.toList.drop i) := by
  by_cases hilt : i < inputs.size
  · rw [arenaEndInputsLoop_step, dite_true_of hilt]
    have hdrop : inputs.toList.drop i = inputs[i] :: inputs.toList.drop (i + 1) := by
      rw [← Array.getElem_toList hilt]; exact List.drop_eq_getElem_cons (by simpa using hilt)
    rw [hdrop, endStrided]
    exact arenaEndInputsLoop_eq_strided inputs (i + 1) (by omega) _
  · have heq : i = inputs.size := by omega
    subst heq
    rw [arenaEndInputsLoop_step, dite_false_of hilt, ← Array.length_toList, List.drop_length,
      endStrided]
termination_by inputs.size - i

private theorem arenaEndScratchLoop_eq_strided (scratch : ScratchSpec) (j : Nat)
    (hj : j ≤ scratch.size) (cursor : Nat) :
    arenaEndScratchLoop scratch j cursor =
      endStrided cursor
        ((scratch.toList.map fun sz => (⟨Array.replicate sz 0⟩ : ByteArray)).drop j) := by
  by_cases hjlt : j < scratch.size
  · rw [arenaEndScratchLoop_step, dite_true_of hjlt]
    let scrB := scratch.toList.map fun sz => (⟨Array.replicate sz 0⟩ : ByteArray)
    have hjlt' : j < scrB.length := by simp [scrB]; exact hjlt
    have hdrop : scrB.drop j = ⟨Array.replicate scratch[j] 0⟩ :: scrB.drop (j + 1) := by
      have h1 := List.drop_eq_getElem_cons hjlt'
      simpa [scrB, Array.getElem_toList] using h1
    rw [hdrop, endStrided]
    have hbasz : (⟨Array.replicate scratch[j] 0⟩ : ByteArray).size = scratch[j] := by
      simp [ByteArray.size]
    rw [hbasz]
    exact arenaEndScratchLoop_eq_strided scratch (j + 1) (by omega) _
  · have heq : j = scratch.size := by omega
    subst heq
    rw [arenaEndScratchLoop_step, dite_false_of hjlt]
    have hlen : (scratch.toList.map fun sz => (⟨Array.replicate sz 0⟩ : ByteArray)).length =
        scratch.size := by simp
    rw [← hlen, List.drop_length, endStrided]
termination_by scratch.size - j

private theorem initInputsLoop_eq_strided (inputs : Array ByteArray) (i : Nat)
    (hi : i ≤ inputs.size) (cursor : Nat) (acc : Array (UInt64 × ByteArray)) :
    (initInputsLoop inputs i cursor acc).1 = endStrided cursor (inputs.toList.drop i) ∧
    (initInputsLoop inputs i cursor acc).2.toList =
      acc.toList ++ layoutStrided cursor (inputs.toList.drop i) := by
  by_cases hilt : i < inputs.size
  · rw [initInputsLoop_step, dite_true_of hilt]
    have hdrop : inputs.toList.drop i = inputs[i] :: inputs.toList.drop (i + 1) := by
      rw [← Array.getElem_toList hilt]; exact List.drop_eq_getElem_cons (by simpa using hilt)
    have ih := initInputsLoop_eq_strided inputs (i + 1) (by omega)
      (cursor + arenaStride inputs[i].size) (acc.push (UInt64.ofNat cursor, inputs[i]))
    rw [hdrop, endStrided, layoutStrided]
    simpa [Array.toList_push, List.append_assoc] using ih
  · have heq : i = inputs.size := by omega
    subst heq
    rw [initInputsLoop_step, dite_false_of hilt, ← Array.length_toList, List.drop_length,
      endStrided, layoutStrided, List.append_nil]
    exact ⟨rfl, rfl⟩
termination_by inputs.size - i

private theorem initScratchLoop_eq_strided (scratch : ScratchSpec) (j : Nat)
    (hj : j ≤ scratch.size) (cursor : Nat) (acc : Array (UInt64 × ByteArray)) :
    let scrB := scratch.toList.map fun sz => (⟨Array.replicate sz 0⟩ : ByteArray)
    (initScratchLoop scratch j cursor acc).1 = endStrided cursor (scrB.drop j) ∧
    (initScratchLoop scratch j cursor acc).2.toList =
      acc.toList ++ layoutStrided cursor (scrB.drop j) := by
  intro scrB
  by_cases hjlt : j < scratch.size
  · rw [initScratchLoop_step, dite_true_of hjlt]
    have hjlt' : j < scrB.length := by simp [scrB]; exact hjlt
    have hdrop : scrB.drop j = ⟨Array.replicate scratch[j] 0⟩ :: scrB.drop (j + 1) := by
      have h1 := List.drop_eq_getElem_cons hjlt'
      simpa [scrB, Array.getElem_toList] using h1
    have ih := initScratchLoop_eq_strided scratch (j + 1) (by omega)
      (cursor + arenaStride scratch[j])
      (acc.push (UInt64.ofNat cursor, ⟨Array.replicate scratch[j] 0⟩))
    have hbasz : (⟨Array.replicate scratch[j] 0⟩ : ByteArray).size = scratch[j] := by
      simp [ByteArray.size]
    rw [hdrop, endStrided, layoutStrided, hbasz]
    simpa [Array.toList_push, List.append_assoc] using ih
  · have heq : j = scratch.size := by omega
    subst heq
    rw [initScratchLoop_step, dite_false_of hjlt]
    have hlen : scrB.length = scratch.size := by simp [scrB]
    rw [← hlen, List.drop_length, endStrided, layoutStrided, List.append_nil]
    exact ⟨rfl, rfl⟩
termination_by scratch.size - j

private theorem arenaInit_toList_eq (inputs : Array ByteArray) (scratch : ScratchSpec) :
    let allB := inputs.toList ++ scratch.toList.map fun sz => (⟨Array.replicate sz 0⟩ : ByteArray)
    (ArenaMem.init inputs scratch).regions.toList = layoutStrided arenaBaseAddr allB ∧
    arenaEnd inputs scratch = endStrided arenaBaseAddr allB := by
  intro allB
  let empty : Array (UInt64 × ByteArray) := Array.emptyWithCapacity (inputs.size + scratch.size)
  have h1 := initInputsLoop_eq_strided inputs 0 (Nat.zero_le _) arenaBaseAddr empty
  have h2 := initScratchLoop_eq_strided scratch 0 (Nat.zero_le _)
    (initInputsLoop inputs 0 arenaBaseAddr empty).1 (initInputsLoop inputs 0 arenaBaseAddr empty).2
  simp only [List.drop_zero] at h1 h2
  have htoList : (ArenaMem.init inputs scratch).regions.toList =
      layoutStrided arenaBaseAddr allB := by
    change (initScratchLoop scratch 0 _ _).2.toList = _
    rw [h2.2, h1.2, h1.1]
    simp [empty, allB, layoutStrided_append]
  have hend : arenaEnd inputs scratch = endStrided arenaBaseAddr allB := by
    unfold arenaEnd
    rw [arenaEndInputsLoop_eq_strided inputs 0 (Nat.zero_le _),
      arenaEndScratchLoop_eq_strided scratch 0 (Nat.zero_le _)]
    simp [allB, endStrided_append]
  exact ⟨htoList, hend⟩

private theorem arenaEndInputsLoop_eq_list (ins : List (List UInt8)) (i : Nat) (hi : i ≤ ins.length)
    (cursor : Nat) :
    arenaEndInputsLoop (inputsToByteArrays ⟨ins⟩) i cursor =
      arenaEndInputsList (ins.drop i) cursor := by
  by_cases hilt : i < ins.length
  · rw [arenaEndInputsLoop_step]
    simp only [inputsToByteArrays, Array.size_map, List.size_toArray, hilt, ↓reduceDIte,
      Array.getElem_map, List.getElem_toArray]
    have hdrop : ins.drop i = ins[i] :: ins.drop (i + 1) := List.drop_eq_getElem_cons hilt
    rw [hdrop, arenaEndInputsList]
    exact arenaEndInputsLoop_eq_list ins (i + 1) (by omega) _
  · have hieq : i = ins.length := by omega
    subst hieq
    rw [arenaEndInputsLoop_step]
    simp [inputsToByteArrays, hilt, arenaEndInputsList]
termination_by ins.length - i

private theorem arenaEndScratchLoop_eq_list (scr : List Nat) (j : Nat) (hj : j ≤ scr.length)
    (cursor : Nat) :
    arenaEndScratchLoop ⟨scr⟩ j cursor = arenaEndScratchList (scr.drop j) cursor := by
  by_cases hjlt : j < scr.length
  · rw [arenaEndScratchLoop_step]
    simp only [List.size_toArray, hjlt, ↓reduceDIte, List.getElem_toArray]
    have hdrop : scr.drop j = scr[j] :: scr.drop (j + 1) := List.drop_eq_getElem_cons hjlt
    rw [hdrop, arenaEndScratchList]
    exact arenaEndScratchLoop_eq_list scr (j + 1) (by omega) _
  · have hjeq : j = scr.length := by omega
    subst hjeq
    rw [arenaEndScratchLoop_step]
    simp [hjlt, arenaEndScratchList]
termination_by scr.length - j

public theorem arenaEnd_inputsToByteArrays (ins : NativeInputs) (scratch : ScratchSpec) :
    arenaEnd (inputsToByteArrays ins) scratch = arenaEndList ins scratch := by
  rcases ins with ⟨inL⟩
  rcases scratch with ⟨scrL⟩
  unfold arenaEnd arenaEndList
  rw [arenaEndInputsLoop_eq_list inL 0 (Nat.zero_le _) arenaBaseAddr, List.drop_zero]
  rw [arenaEndScratchLoop_eq_list scrL 0 (Nat.zero_le _), List.drop_zero]

public theorem arenaFits_inputsToByteArrays (ins : NativeInputs) (scratch : ScratchSpec) :
    arenaFits (inputsToByteArrays ins) scratch = arenaFitsList ins scratch := by
  simp only [arenaFits, arenaFitsList, arenaEnd_inputsToByteArrays]

private theorem arenaInit_sizes_lemma (inputs : Array ByteArray) (scratch : ScratchSpec) :
    let arena := ArenaMem.init inputs scratch
    ∃ hsz : arena.regions.size = inputs.size + scratch.size,
      (∀ (i : Nat) (hi : i < inputs.size),
        (arena.regions[i]'(hsz ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))).2 = inputs[i]) ∧
      (∀ (j : Nat) (hj : j < scratch.size),
        (arena.regions[inputs.size + j]'(hsz ▸ Nat.add_lt_add_left hj _)).2 =
          ⟨Array.replicate scratch[j] 0⟩) := by
  obtain ⟨htl, _⟩ := arenaInit_toList_eq inputs scratch
  let scrB := scratch.toList.map fun sz => (⟨Array.replicate sz 0⟩ : ByteArray)
  let allB := inputs.toList ++ scrB
  have hsz : (ArenaMem.init inputs scratch).regions.size = inputs.size + scratch.size := by
    rw [← Array.length_toList, htl, layoutStrided_length]
    simp
  refine ⟨hsz, ?_, ?_⟩
  · intro i hi
    have hlt_all : i < allB.length := by simp [allB]; omega
    have h1 := layoutStrided_getElem_snd arenaBaseAddr allB i hlt_all
    have hi_reg : i < (ArenaMem.init inputs scratch).regions.size :=
      hsz ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
    have hget : (ArenaMem.init inputs scratch).regions[i]'hi_reg =
        (layoutStrided arenaBaseAddr allB)[i]'(by rw [layoutStrided_length]; exact hlt_all) := by
      rw [← Array.getElem_toList hi_reg]
      exact list_getElem_eq_of_eq htl i _ _
    rw [hget, h1]
    simp [allB, List.getElem_append_left (by rw [Array.length_toList]; exact hi)]
  · intro j hj
    have hlt_all : inputs.size + j < allB.length := by simp [allB, scrB]; omega
    have h1 := layoutStrided_getElem_snd arenaBaseAddr allB (inputs.size + j) hlt_all
    have hj_reg : inputs.size + j < (ArenaMem.init inputs scratch).regions.size :=
      hsz ▸ Nat.add_lt_add_left hj _
    have hget : (ArenaMem.init inputs scratch).regions[inputs.size + j]'hj_reg =
        (layoutStrided arenaBaseAddr allB)[inputs.size + j]'(by
          rw [layoutStrided_length]; exact hlt_all) := by
      rw [← Array.getElem_toList hj_reg]
      exact list_getElem_eq_of_eq htl (inputs.size + j) _ _
    rw [hget, h1]
    simp [allB, scrB, Array.length_toList]

public theorem arenaInit_hasSizes (inputs : Array ByteArray) (scratch : ScratchSpec) :
    ArenaHasSizes (ArenaMem.init inputs scratch) inputs scratch := by
  obtain ⟨hsz, hin, hscr⟩ := arenaInit_sizes_lemma inputs scratch
  exact ⟨hsz, fun i hi => by rw [hin i hi], fun j hj => by rw [hscr j hj]; simp [ByteArray.size]⟩

public theorem arenaInit_matchesInputs (ins : NativeInputs) (scratch : ScratchSpec) :
    ArenaMatchesInputs ((ArenaMem.init (inputsToByteArrays ins) scratch).inBufs ins.size) ins := by
  obtain ⟨hsz0, hin, _⟩ := arenaInit_sizes_lemma (inputsToByteArrays ins) scratch
  have hsz : (ArenaMem.init (inputsToByteArrays ins) scratch).regions.size =
      ins.size + scratch.size := by
    simpa [inputsToByteArrays_size] using hsz0
  refine ⟨?_, ?_⟩
  · simp [ArenaMem.inBufs, arenaMemRegionList, hsz]
  · intro i hi
    have hi' : i < (inputsToByteArrays ins).size := by simpa [inputsToByteArrays_size] using hi
    have hget := hin i hi'
    have hlt : i < (ArenaMem.init (inputsToByteArrays ins) scratch).regions.toList.length := by
      rw [Array.length_toList, hsz]; omega
    simp only [ArenaMem.inBufs, arenaMemRegionList, List.getElem_map, List.getElem_take]
    rw [← Array.getElem_toList (by omega)] at hget
    rw [hget]
    simp [inputsToByteArrays]

public theorem arenaInit_matchesScratch (inputs : Array ByteArray) (scratch : ScratchSpec) :
    ArenaMatchesScratch ((ArenaMem.init inputs scratch).scrBufs inputs.size) scratch := by
  obtain ⟨hsz, _, hscr⟩ := arenaInit_sizes_lemma inputs scratch
  refine ⟨?_, ?_⟩
  · simp [ArenaMem.scrBufs, arenaMemRegionList, hsz]
  · intro j hj
    have hget := hscr j hj
    simp only [ArenaMem.scrBufs, arenaMemRegionList, List.getElem_map, List.getElem_drop]
    have hget' :
        ((ArenaMem.init inputs scratch).regions.toList[inputs.size + j]'(by
          rw [Array.length_toList, hsz]; omega)).2 = ⟨Array.replicate scratch[j] 0⟩ := by
      simpa [Array.getElem_toList] using hget
    rw [hget']
    simp

private theorem arenaInit_nw_gap (inputs : Array ByteArray) (scratch : ScratchSpec)
    (hfit : arenaFits inputs scratch = true) :
    (ArenaMem.init inputs scratch).NoWrap ∧ (ArenaMem.init inputs scratch).Gapped := by
  obtain ⟨htl, hend⟩ := arenaInit_toList_eq inputs scratch
  have hlt : arenaEnd inputs scratch < 2 ^ 64 := decide_eq_true_eq.mp hfit
  rw [hend] at hlt
  have ⟨hnw, _, hgap, _⟩ := layoutStrided_props arenaBaseAddr _ hlt
  refine ⟨fun i hi => ?_, fun a b ha hb hab => ?_⟩
  · have hi' : i < (ArenaMem.init inputs scratch).regions.toList.length := by
      rw [Array.length_toList]; exact hi
    simpa [← Array.getElem_toList, htl] using hnw i (by rw [← htl]; exact hi')
  · have ha' : a < (ArenaMem.init inputs scratch).regions.toList.length := by
      rw [Array.length_toList]; exact ha
    have hb' : b < (ArenaMem.init inputs scratch).regions.toList.length := by
      rw [Array.length_toList]; exact hb
    simpa [← Array.getElem_toList, htl] using
      hgap a b (by rw [← htl]; exact ha') (by rw [← htl]; exact hb') hab

public theorem arenaInit_noWrap (inputs : Array ByteArray) (scratch : ScratchSpec)
    (hfit : arenaFits inputs scratch = true) :
    ArenaNoWrap ((ArenaMem.init inputs scratch).inBufs inputs.size) ∧
    ArenaNoWrap ((ArenaMem.init inputs scratch).scrBufs inputs.size) := by
  have hnw := (arenaInit_nw_gap inputs scratch hfit).1
  have hofList : ∀ b ∈ arenaMemRegionList (ArenaMem.init inputs scratch).regions.toList,
      b.1.toNat + b.2.length < 2 ^ 64 := by
    intro b hb
    simp only [arenaMemRegionList, List.mem_map] at hb
    obtain ⟨r, hr, rfl⟩ := hb
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [Array.length_toList]
    exact hnw k hk
  refine ⟨fun b hb => hofList b ?_, fun b hb => hofList b ?_⟩
  · simp only [ArenaMem.inBufs, arenaMemRegionList, List.mem_map] at hb ⊢
    obtain ⟨r, hr, rfl⟩ := hb
    exact ⟨r, List.mem_of_mem_take hr, rfl⟩
  · simp only [ArenaMem.scrBufs, arenaMemRegionList, List.mem_map] at hb ⊢
    obtain ⟨r, hr, rfl⟩ := hb
    exact ⟨r, List.mem_of_mem_drop hr, rfl⟩

/-! ### 4.2 Exact `Mem 64` Materialization & Disjointness Lemmas -/

@[expose] public def arenaToMemList : List (UInt64 × ByteArray) → Mem 64
  | [] => ∅
  | (p, ba) :: rest => (ba.data.toList.At p.toBitVec).union (arenaToMemList rest)

/-- Canonical `Kraken.Mem 64` realization of all regions of `arena`. -/
@[expose] public def ArenaMem.toMem (arena : ArenaMem) : Mem 64 :=
  arenaToMemList arena.regions.toList

private theorem mem_arenaToMemList_iff (rs : List (UInt64 × ByteArray)) (k : BitVec 64) :
    k ∈ arenaToMemList rs ↔
      ∃ p ∈ rs, ∃ i < p.2.size, k = p.1.toBitVec + BitVec.ofNat 64 i := by
  induction rs with
  | nil => simp [arenaToMemList]
  | cons hd rest ih =>
    rcases hd with ⟨p, ba⟩
    simp only [arenaToMemList, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      mem_At_iff, ByteArray.size, List.mem_cons, ih]
    constructor
    · rintro (⟨i, hi, hk⟩ | ⟨q, hmem, i, hi, hk⟩)
      · exact ⟨(p, ba), Or.inl rfl, i, hi, hk⟩
      · exact ⟨q, Or.inr hmem, i, hi, hk⟩
    · rintro ⟨q, rfl | hmem, i, hi, hk⟩
      · exact Or.inl ⟨i, hi, hk⟩
      · exact Or.inr ⟨q, hmem, i, hi, hk⟩

private theorem gapped_list_disjoint_head {p : UInt64} {ba : ByteArray}
    {rest : List (UInt64 × ByteArray)}
    (hnw : ∀ r ∈ (p, ba) :: rest, r.1.toNat + r.2.size < 2 ^ 64)
    (hgap : ∀ r ∈ rest, p.toNat + ba.size < r.1.toNat) :
    (ba.data.toList.At p.toBitVec).inter (arenaToMemList rest) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  rcases hk with ⟨h1, h2⟩
  rw [mem_At_iff] at h1
  rw [mem_arenaToMemList_iff] at h2
  rcases h1 with ⟨i, hi, rfl⟩
  rcases h2 with ⟨q, hq, j, hj, heq⟩
  have hp_nw : p.toNat + ba.size < 2 ^ 64 := hnw _ List.mem_cons_self
  have hq_nw : q.1.toNat + q.2.size < 2 ^ 64 := hnw q (List.mem_cons_of_mem _ hq)
  have hq_gap := hgap q hq
  have hi' : i < ba.size := hi
  have hlhs := u64_bv_add_toNat p i (by omega)
  have hrhs := u64_bv_add_toNat q.1 j (by omega)
  have hnat := congrArg BitVec.toNat heq
  rw [hlhs, hrhs] at hnat
  omega

private theorem arenaMem_arenaToMemList (rs : List (UInt64 × ByteArray))
    (hnw : ∀ r ∈ rs, r.1.toNat + r.2.size < 2 ^ 64)
    (hgap : rs.Pairwise fun a b => a.1.toNat + a.2.size < b.1.toNat) :
    arenaMem (arenaMemRegionList rs) (arenaToMemList rs) := by
  induction rs with
  | nil =>
    rw [arenaMemRegionList, List.map_nil, arenaMem, arenaToMemList, emp_iff]
  | cons hd rest ih =>
    rcases hd with ⟨p, ba⟩
    rw [List.pairwise_cons] at hgap
    rw [arenaMemRegionList, List.map_cons, arenaMem, arenaToMemList]
    refine sep_iff.mpr ⟨ba.data.toList.At p.toBitVec, arenaToMemList rest, rfl, ?_, rfl, ?_⟩
    · exact gapped_list_disjoint_head hnw hgap.1
    · exact ih (fun r hr => hnw r (List.mem_cons_of_mem _ hr)) hgap.2

private theorem list_pairwise_of_gapped (arena : ArenaMem) (hg : arena.Gapped) :
    arena.regions.toList.Pairwise fun a b => a.1.toNat + a.2.size < b.1.toNat := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [Array.length_toList] at hi hj
  rw [Array.getElem_toList hi, Array.getElem_toList hj]
  exact hg i j hi hj hij

public theorem arenaRefines_toMem (arena : ArenaMem) (hnw : arena.NoWrap) (hg : arena.Gapped) :
    ArenaRefines arena arena.toMem := by
  refine ⟨hnw, hg,
    arenaMem_arenaToMemList arena.regions.toList ?_ (list_pairwise_of_gapped arena hg)⟩
  intro r hr
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hr
  obtain ⟨k, hk, rfl⟩ := hr
  exact hnw k hk

public theorem arenaInit_refines (inputs : Array ByteArray) (scratch : ScratchSpec)
    (hfit : arenaFits inputs scratch = true) :
    ArenaRefines (ArenaMem.init inputs scratch) (ArenaMem.init inputs scratch).toMem := by
  have h := arenaInit_nw_gap inputs scratch hfit
  exact arenaRefines_toMem _ h.1 h.2

public theorem arenaInit_arenaMem (inputs : Array ByteArray) (scratch : ScratchSpec)
    (hfit : arenaFits inputs scratch = true) :
    (arenaMem ((ArenaMem.init inputs scratch).inBufs inputs.size) ⋆
      arenaMem ((ArenaMem.init inputs scratch).scrBufs inputs.size))
      (ArenaMem.init inputs scratch).toMem := by
  have href := arenaInit_refines inputs scratch hfit
  have hsplit : arenaMemRegionList (ArenaMem.init inputs scratch).regions.toList =
      (ArenaMem.init inputs scratch).inBufs inputs.size ++
        (ArenaMem.init inputs scratch).scrBufs inputs.size := by
    simp only [ArenaMem.inBufs, ArenaMem.scrBufs, arenaMemRegionList, ← List.map_append,
      List.take_append_drop]
  have ham := href.2.2
  rw [hsplit, arenaMem_append] at ham
  exact ham

/-! ### 4.3 Separation Splitting & Unmapped/Mapped Equivalence -/

private theorem arenaMem_mem_split (rs : List (UInt64 × ByteArray))
    (idx : Nat) (hidx : idx < rs.length) :
    arenaMem (arenaMemRegionList rs) =
      (Eq (rs[idx].2.data.toList.At rs[idx].1.toBitVec) ⋆
        (arenaMem (arenaMemRegionList (rs.take idx)) ⋆
          arenaMem (arenaMemRegionList (rs.drop (idx + 1))))) := by
  have hsplit : rs = rs.take idx ++ rs[idx] :: rs.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  conv => lhs; rw [hsplit]
  simp only [arenaMemRegionList, List.map_append, List.map_cons, arenaMem_append, arenaMem]
  ac_rfl

private theorem arenaMem_in_mem_iff {rs : List (UInt64 × ByteArray)} {m : Mem 64}
    (hm : arenaMem (arenaMemRegionList rs) m) (k : BitVec 64) :
    k ∈ m ↔ ∃ r ∈ rs, ∃ i < r.2.size, k = r.1.toBitVec + BitVec.ofNat 64 i := by
  induction rs generalizing m with
  | nil =>
    rw [arenaMemRegionList, List.map_nil, arenaMem, emp_iff] at hm
    subst hm
    simp
  | cons hd rest ih =>
    rcases hd with ⟨p, ba⟩
    rw [arenaMemRegionList, List.map_cons, arenaMem, sep_iff] at hm
    obtain ⟨m1, m2, rfl, _, rfl, hm2⟩ := hm
    simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, mem_At_iff, ByteArray.size,
      ih hm2, List.mem_cons]
    constructor
    · rintro (⟨i, hi, hk⟩ | ⟨r, hmem, i, hi, hk⟩)
      · exact ⟨(p, ba), Or.inl rfl, i, hi, hk⟩
      · exact ⟨r, Or.inr hmem, i, hi, hk⟩
    · rintro ⟨r, rfl | hmem, i, hi, hk⟩
      · exact Or.inl ⟨i, hi, hk⟩
      · exact Or.inr ⟨r, hmem, i, hi, hk⟩

private theorem not_mem_of_not_in_regions {arena : ArenaMem} {m : Mem 64}
    (href : ArenaRefines arena m) (addr : BitVec 64)
    (hno : ∀ (idx : Nat) (hi : idx < arena.regions.size),
      ¬ (arena.regions[idx].1.toNat ≤ addr.toNat ∧
        addr.toNat < arena.regions[idx].1.toNat + arena.regions[idx].2.size)) :
    addr ∉ m := by
  intro hmem
  rw [arenaMem_in_mem_iff href.2.2] at hmem
  obtain ⟨r, hr, i, hi, hk⟩ := hmem
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hr
  obtain ⟨idx, hidx, rfl⟩ := hr
  have hnw := href.1 idx hidx
  have hnat : addr.toNat = arena.regions[idx].1.toNat + i := by
    rw [hk]
    exact u64_bv_add_toNat arena.regions[idx].1 i (by omega)
  exact hno idx hidx ⟨by omega, by omega⟩

/-! ### 4.4 Binary Search Verification -/

private theorem findRegionAux_step (regions : Array (UInt64 × ByteArray))
    (addr : UInt64) (lo hi : Nat) (hhi : hi ≤ regions.size) :
    findRegionAux regions addr lo hi hhi =
      if _ : lo < hi then
        let mid := (lo + hi) / 2
        have _ : mid < regions.size := by omega
        let p := regions[mid]
        if _ : addr < p.1 then
          findRegionAux regions addr lo mid (by omega)
        else
          let off := (addr - p.1).toNat
          if _ : off < p.2.size then some (mid, off)
          else findRegionAux regions addr (mid + 1) hi hhi
      else none := by
  delta findRegionAux findRegionAux._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem findRegionAux_none {regions : Array (UInt64 × ByteArray)}
    (hgap : ∀ (i j : Nat) (hi : i < regions.size) (hj : j < regions.size),
      i < j → regions[i].1.toNat + regions[i].2.size < regions[j].1.toNat)
    (addr : UInt64) (lo hi : Nat) (hhi : hi ≤ regions.size)
    (hlo_out : ∀ (k : Nat) (hk : k < regions.size), k < lo →
      ¬ (regions[k].1.toNat ≤ addr.toNat ∧
        addr.toNat < regions[k].1.toNat + regions[k].2.size))
    (hhi_out : ∀ (k : Nat) (hk : k < regions.size), hi ≤ k →
      ¬ (regions[k].1.toNat ≤ addr.toNat ∧
        addr.toNat < regions[k].1.toNat + regions[k].2.size))
    (hres : findRegionAux regions addr lo hi hhi = none) :
    ∀ (k : Nat) (hk : k < regions.size),
      ¬ (regions[k].1.toNat ≤ addr.toNat ∧
        addr.toNat < regions[k].1.toNat + regions[k].2.size) := by
  rw [findRegionAux_step] at hres
  split at hres
  · dsimp only at hres
    split at hres
    · rename_i haddr
      apply findRegionAux_none hgap addr lo ((lo + hi) / 2) (by omega) hlo_out _ hres
      intro k hk hge
      by_cases hlt_hi : k < hi
      · have hle : regions[(lo + hi) / 2].1.toNat ≤ regions[k].1.toNat := by
          by_cases heq : k = (lo + hi) / 2
          · subst heq; exact Nat.le_refl _
          · have hg := hgap ((lo + hi) / 2) k (by omega) hk (by omega); omega
        have ha : addr.toNat < regions[(lo + hi) / 2].1.toNat := haddr
        omega
      · exact hhi_out k hk (by omega)
    · rename_i hnaddr
      have hge_p : regions[(lo + hi) / 2].1.toNat ≤ addr.toNat := by
        cases Decidable.em (addr < regions[(lo + hi) / 2].1) with
        | inl hc => exact absurd hc hnaddr
        | inr hc =>
          change ¬ (addr.toNat < regions[(lo + hi) / 2].1.toNat) at hc
          omega
      have hoff_nat : (addr - regions[(lo + hi) / 2].1).toNat =
          addr.toNat - regions[(lo + hi) / 2].1.toNat := UInt64.toNat_sub_of_le _ _ hge_p
      split at hres
      · cases hres
      · apply findRegionAux_none hgap addr ((lo + hi) / 2 + 1) hi hhi _ hhi_out hres
        intro k hk _
        by_cases hk_lo : k < lo
        · exact hlo_out k hk hk_lo
        · by_cases heq : k = (lo + hi) / 2
          · subst heq; omega
          · have hg := hgap k ((lo + hi) / 2) hk (by omega) (by omega); omega
  · intro k hk
    by_cases hk_lo : k < lo
    · exact hlo_out k hk hk_lo
    · exact hhi_out k hk (by omega)
termination_by hi - lo

private theorem findRegionAux_some {regions : Array (UInt64 × ByteArray)}
    (addr : UInt64) (lo hi : Nat) (hhi : hi ≤ regions.size) {idx off : Nat}
    (hres : findRegionAux regions addr lo hi hhi = some (idx, off)) :
    ∃ hidx : idx < regions.size,
      regions[idx].1 ≤ addr ∧
      off = (addr - regions[idx].1).toNat ∧
      off < regions[idx].2.size := by
  rw [findRegionAux_step] at hres
  split at hres
  · dsimp only at hres
    split at hres
    · exact findRegionAux_some addr lo ((lo + hi) / 2) (by omega) hres
    · rename_i hnaddr
      split at hres
      · rename_i hoff
        have hpair := Option.some.inj hres
        have hidx_eq : (lo + hi) / 2 = idx := congrArg Prod.fst hpair
        have hoff_eq : (addr - regions[(lo + hi) / 2].1).toNat = off := congrArg Prod.snd hpair
        subst hidx_eq; subst hoff_eq
        have hle : regions[(lo + hi) / 2].1 ≤ addr := by
          cases Decidable.em (addr < regions[(lo + hi) / 2].1) with
          | inl hc => exact absurd hc hnaddr
          | inr hc =>
            change ¬ (addr.toNat < regions[(lo + hi) / 2].1.toNat) at hc
            exact Nat.le_of_not_lt hc
        exact ⟨by omega, hle, rfl, hoff⟩
      · exact findRegionAux_some addr ((lo + hi) / 2 + 1) hi hhi hres
  · cases hres
termination_by hi - lo

private theorem findRegion_none_iff_out {arena : ArenaMem} {m : Mem 64}
    (href : ArenaRefines arena m) (addr : BitVec 64)
    (hres : findRegion arena.regions (UInt64.ofBitVec addr) = none) :
    addr ∉ m := by
  apply not_mem_of_not_in_regions href addr
  have := findRegionAux_none href.2.1 (UInt64.ofBitVec addr) 0 arena.regions.size (Nat.le_refl _)
    (fun _ _ h => nomatch h) (fun _ _ h => by omega) hres
  intro idx hi
  simpa using this idx hi

private theorem findRegion_some_spec {arena : ArenaMem} (hnw : arena.NoWrap) (addr : BitVec 64)
    {idx off : Nat} (hres : findRegion arena.regions (UInt64.ofBitVec addr) = some (idx, off)) :
    ∃ hidx : idx < arena.regions.size,
      arena.regions[idx].1.toNat ≤ addr.toNat ∧
      off = addr.toNat - arena.regions[idx].1.toNat ∧
      off < arena.regions[idx].2.size ∧
      addr = arena.regions[idx].1.toBitVec + BitVec.ofNat 64 off := by
  obtain ⟨hidx, hle, rfl, hoff⟩ := findRegionAux_some _ 0 _ _ hres
  have hleNat : arena.regions[idx].1.toNat ≤ addr.toNat := hle
  have hoffNat : (UInt64.ofBitVec addr - arena.regions[idx].1).toNat =
      addr.toNat - arena.regions[idx].1.toNat := UInt64.toNat_sub_of_le _ _ hle
  have hnwIdx := hnw idx hidx
  refine ⟨hidx, hleNat, hoffNat, hoff, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [hoffNat, u64_bv_add_toNat arena.regions[idx].1
    (addr.toNat - arena.regions[idx].1.toNat) (by omega)]
  omega

/-! ### 4.5 `loadVal` Equivalence (`arenaLoad_eq`) -/

private theorem loadBytes_of_region_slice {arena : ArenaMem} {m : Mem 64}
    (href : ArenaRefines arena m) {idx off len : Nat} (hidx : idx < arena.regions.size)
    (hoff : off + len ≤ arena.regions[idx].2.size) :
    m.loadBytes (arena.regions[idx].1.toBitVec + BitVec.ofNat 64 off) len =
      some (baSlice arena.regions[idx].2 off len) := by
  let rs := arena.regions.toList
  have hidx_l : idx < rs.length := by rw [Array.length_toList]; exact hidx
  have hm := href.2.2
  rw [arenaMem_mem_split rs idx hidx_l] at hm
  have hr_eq : rs[idx]'hidx_l = arena.regions[idx] := Array.getElem_toList hidx
  rw [hr_eq] at hm
  let p := arena.regions[idx].1.toBitVec
  let ba := arena.regions[idx].2
  have hba_sz : ba.size = arena.regions[idx].2.size := rfl
  let slice := baSlice ba off len
  have hslice_eq : slice = (ba.data.toList.drop off).take len :=
    baSlice_eq_drop_take ba off len (by omega)
  have hba_len : ba.data.toList.length = ba.size := Array.length_toList
  have hpref_len : (ba.data.toList.take off).length = off := by
    rw [List.length_take, hba_len]; omega
  have hsuff_len : (ba.data.toList.drop (off + len)).length = ba.size - (off + len) := by
    rw [List.length_drop, hba_len]
  have hcat : ba.data.toList =
      ba.data.toList.take off ++ (slice ++ ba.data.toList.drop (off + len)) := by
    rw [hslice_eq, ← List.append_assoc]
    have htake2 : ba.data.toList.take off ++ (ba.data.toList.drop off).take len =
        ba.data.toList.take (off + len) := by
      rw [← List.take_add, Nat.add_comm]
    rw [htake2, List.take_append_drop]
  have hnw := href.1 idx hidx
  have hsep1 := Mem.At_append_sep (ba.data.toList.take off)
    (slice ++ ba.data.toList.drop (off + len)) p (by
      rw [hpref_len, List.length_append, baSlice_length, hsuff_len]; omega)
  have hsep2 := Mem.At_append_sep slice (ba.data.toList.drop (off + len)) (p + BitVec.ofNat 64 off)
    (by rw [baSlice_length, hsuff_len]; omega)
  have hEq : Eq (ba.data.toList.At p) =
      (Eq (slice.At (p + BitVec.ofNat 64 off)) ⋆
        (Eq ((ba.data.toList.take off).At p) ⋆
          Eq ((ba.data.toList.drop (off + len)).At
            (p + BitVec.ofNat 64 off + BitVec.ofNat 64 len)))) := by
    conv => lhs; rw [hcat]
    rw [hsep1, hpref_len, hsep2, baSlice_length]
    ac_rfl
  rw [hEq, sep_assoc] at hm
  exact Mem.loadBytes_sep slice _ len _ m hm (baSlice_length ba off len) (by omega)

private theorem arenaLoadBytes_none_when_straddle {arena : ArenaMem} {m : Mem 64}
    (href : ArenaRefines arena m) {idx off len : Nat} (hidx : idx < arena.regions.size)
    (hoff : off < arena.regions[idx].2.size) (hgt : arena.regions[idx].2.size < off + len)
    {addr : BitVec 64} (haddr : addr = arena.regions[idx].1.toBitVec + BitVec.ofNat 64 off) :
    m.loadBytes addr len = none := by
  let bad := arena.regions[idx].2.size - off
  have hbad_lt : bad < len := by omega
  apply loadBytes_eq_none_of_unmapped
  refine ⟨bad, hbad_lt, ?_⟩
  have hnotmem : addr + BitVec.ofNat 64 bad ∉ m := by
    apply not_mem_of_not_in_regions href
    intro k hk
    have hnw := href.1 idx hidx
    have had : (addr + BitVec.ofNat 64 bad).toNat =
        arena.regions[idx].1.toNat + arena.regions[idx].2.size := by
      subst haddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, u64_bv_add_toNat arena.regions[idx].1 _ (by omega)]
      omega
    rw [had]
    by_cases hle : k ≤ idx
    · by_cases heq : k = idx
      · subst heq; omega
      · have hg := href.2.1 k idx hk hidx (by omega); omega
    · have hg := href.2.1 idx k hidx hk (by omega); omega
  rw [Std.ExtHashMap.get?_eq_getElem?]
  exact Std.ExtHashMap.getElem?_eq_none hnotmem

public theorem arenaLoad_eq {arena : ArenaMem} {m : Mem 64}
    (href : ArenaRefines arena m) (t : Ty) (addr : BitVec 64) :
    arena.loadVal t addr = loadVal m t addr := by
  unfold ArenaMem.loadVal
  by_cases hzero : t.bytes == 0
  · simp only [hzero, ↓reduceIte]
    have hbz : t.bytes = 0 := beq_iff_eq.mp hzero
    have hload0 : m.loadInt addr t.bytes = some 0 := by
      rw [hbz, mem_loadInt_def, mem_loadBytes_def]; rfl
    cases t with
    | bool => simp [Ty.bytes, Ty.size] at hbz
    | bits n => simp [loadVal, hload0]
    | float f => simp [loadVal, hload0]
    | pair x y => simp [loadVal, hload0]
  · simp only [hzero]
    have hnb_pos : 0 < t.bytes := Nat.pos_of_ne_zero (by simpa using hzero)
    cases hfind : findRegion arena.regions (UInt64.ofBitVec addr) with
    | none =>
      have hnotmem := findRegion_none_iff_out href addr hfind
      have hlb : m.loadBytes addr t.bytes = none := by
        apply loadBytes_eq_none_of_unmapped
        refine ⟨0, hnb_pos, ?_⟩
        rw [show addr + BitVec.ofNat 64 0 = addr by simp, Std.ExtHashMap.get?_eq_getElem?]
        exact Std.ExtHashMap.getElem?_eq_none hnotmem
      simp [loadVal, mem_loadInt_def, hlb]
    | some p =>
      rcases p with ⟨idx, off⟩
      dsimp only
      obtain ⟨hidx, _, _, hoff, haddr⟩ := findRegion_some_spec href.1 addr hfind
      have hba_eq : arena.regions[idx]! = arena.regions[idx] := getElem!_pos arena.regions idx hidx
      rw [hba_eq]
      by_cases hfit : off + t.bytes ≤ arena.regions[idx].2.size
      · simp only [hfit, ↓reduceIte]
        have hlb := loadBytes_of_region_slice href hidx hfit
        rw [← haddr] at hlb
        have hli : m.loadInt addr t.bytes =
            some (Nat.ofBytes (baSlice arena.regions[idx].2 off t.bytes) : Int) := by
          rw [mem_loadInt_def, hlb, Option.map_some, int_ofBytes_eq_nat_ofBytes]
        cases t with
        | bool =>
          have hb1 : Ty.bool.bytes = 1 := rfl
          have hsl : baSlice arena.regions[idx].2 off 1 = [arena.regions[idx].2.get! off] := by
            simp [baSlice]
          have hli1 : m.loadInt addr Ty.bool.bytes =
              some ((arena.regions[idx].2.get! off).toNat : Int) := by
            rw [hli, hb1, hsl]
            simp [Nat.ofBytes]
          simp only [loadVal, hli1, Option.bind_some]
          by_cases hb0 : arena.regions[idx].2.get! off == 0
          · have hnat0 : (arena.regions[idx].2.get! off).toNat = 0 := by
              rw [beq_iff_eq.mp hb0]; rfl
            simp [hb0, hnat0]
          · by_cases hb1' : arena.regions[idx].2.get! off == 1
            · have hnat1 : (arena.regions[idx].2.get! off).toNat = 1 := by
                rw [beq_iff_eq.mp hb1']; rfl
              simp [hb0, hb1', hnat1]
            · have hne0 : (arena.regions[idx].2.get! off).toNat ≠ 0 := fun h =>
                hb0 (beq_iff_eq.mpr (u8_eq_of_toNat_eq h))
              have hne1 : (arena.regions[idx].2.get! off).toNat ≠ 1 := fun h =>
                hb1' (beq_iff_eq.mpr (u8_eq_of_toNat_eq h))
              simp [hb0, hb1',
                beq_false_of_ne (by omega : ((arena.regions[idx].2.get! off).toNat : Int) ≠ 0),
                beq_false_of_ne (by omega : ((arena.regions[idx].2.get! off).toNat : Int) ≠ 1)]
        | bits _ | float _ | pair _ _ =>
          simp only [loadVal, hli, Option.bind_some]
          rw [readBytesNatIn_eq]; rfl
      · simp only [hfit, ↓reduceIte]
        have hgt : arena.regions[idx].2.size < off + t.bytes := by omega
        have hlb := arenaLoadBytes_none_when_straddle href hidx hoff hgt haddr
        simp [loadVal, mem_loadInt_def, hlb]

/-! ### 4.6 `storeMem` Equivalence (`arenaStore_eq`) -/

private theorem mem_union_empty (m : Mem 64) : m.union ∅ = m := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  simp [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]

public theorem arenaStore_eq {arena : ArenaMem} {m : Mem 64}
    (href : ArenaRefines arena m) (t : Ty) (addr : BitVec 64) (v : Val t) :
    ((arena.storeMem t addr v).isSome ↔ storeOk m t addr) ∧
    (∀ arena', arena.storeMem t addr v = some arena' →
      ArenaRefines arena' (storeMem m t addr v) ∧
      ∃ hsz : arena'.regions.size = arena.regions.size,
      (∀ (k : Nat) (hk : k < arena.regions.size),
        (arena'.regions[k]'(hsz ▸ hk)).1 = arena.regions[k].1 ∧
        (arena'.regions[k]'(hsz ▸ hk)).2.size = arena.regions[k].2.size)) := by
  by_cases hzero : t.bytes == 0
  · have hbz : t.bytes = 0 := beq_iff_eq.mp hzero
    have hst : arena.storeMem t addr v = some arena := by
      unfold ArenaMem.storeMem; simp [hzero]
    have hli : m.loadInt addr t.bytes = some 0 := by
      rw [hbz, mem_loadInt_def, mem_loadBytes_def]; rfl
    have hmem : storeMem m t addr v = m := by
      unfold storeMem
      rw [hbz, mem_storeInt_def, mem_storeBytes_def,
        show Int.toBytes 0 ((toBits t v).setWidth (8 * 0)).toInt = [] from rfl,
        list_At_nil_eq_empty, mem_union_empty]
    rw [hst]
    refine ⟨⟨fun _ => ⟨0, hli⟩, fun _ => rfl⟩, fun arena' h => ?_⟩
    cases h; rw [hmem]
    exact ⟨href, rfl, fun k hk => ⟨rfl, rfl⟩⟩
  · have hnb_pos : 0 < t.bytes := Nat.pos_of_ne_zero (by simpa using hzero)
    cases hfind : findRegion arena.regions (UInt64.ofBitVec addr) with
    | none =>
      have hst : arena.storeMem t addr v = none := by
        unfold ArenaMem.storeMem; simp [hzero, hfind]
      have hnotmem := findRegion_none_iff_out href addr hfind
      have hnotok : ¬ storeOk m t addr := by
        apply not_storeOk_of_unmapped
        refine ⟨0, hnb_pos, ?_⟩
        rw [show addr + BitVec.ofNat 64 0 = addr by simp, Std.ExtHashMap.get?_eq_getElem?]
        exact Std.ExtHashMap.getElem?_eq_none hnotmem
      rw [hst]
      exact ⟨⟨(fun h => nomatch h), (fun h => absurd h hnotok)⟩, (fun _ h => nomatch h)⟩
    | some p =>
      rcases p with ⟨idx, off⟩
      obtain ⟨hidx, _, _, hoff, haddr⟩ := findRegion_some_spec href.1 addr hfind
      by_cases hfit : off + t.bytes ≤ arena.regions[idx].2.size
      · have hst : arena.storeMem t addr v = some
            ⟨arena.regions.set idx (arena.regions[idx].1,
              writeBytesNatIn arena.regions[idx].2 off t.bytes (toBits t v).toNat)⟩ := by
          unfold ArenaMem.storeMem
          simp only [hzero, Bool.false_eq_true, ↓reduceIte, hfind, hidx, ↓reduceDIte, hfit,
            Option.some.injEq]
          congr 1; apply Array.ext
          · simp
          · intro j hj1 hj2
            have hj0 : j < arena.regions.size := by simpa using hj2
            simp only [Array.getElem_set]
            split
            · rename_i hji
              have h1 := congrArg Prod.fst (Array.swapAt_def (xs := arena.regions) (i := idx)
                (v := (0, ByteArray.empty)) (hi := hidx))
              dsimp only at h1; rw [h1]
            · rename_i hji
              have h2 := congrArg Prod.snd (Array.swapAt_def (xs := arena.regions) (i := idx)
                (v := (0, ByteArray.empty)) (hi := hidx))
              dsimp only at h2
              rw [← getElem!_pos _ j (by simp; exact hj0), h2,
                getElem!_pos _ j (by simp; exact hj0), Array.getElem_set_ne (h := hji)]
        have hok : storeOk m t addr := by
          refine ⟨Nat.ofBytes (baSlice arena.regions[idx].2 off t.bytes), ?_⟩
          have hlb := loadBytes_of_region_slice href hidx hfit
          rw [← haddr] at hlb
          rw [mem_loadInt_def, hlb, Option.map_some, int_ofBytes_eq_nat_ofBytes]
        rw [hst]
        refine ⟨⟨fun _ => hok, fun _ => rfl⟩, fun arena' h => ?_⟩
        cases h
        let ba := arena.regions[idx].2
        let ba' := writeBytesNatIn ba off t.bytes (toBits t v).toNat
        have hba'_sz : ba'.size = ba.size := writeBytesNatIn_size ba off t.bytes (toBits t v).toNat
        have hsz_eq : (arena.regions.set idx (arena.regions[idx].1, ba')).size =
            arena.regions.size := Array.size_set ..
        have hSame : ∀ (k : Nat) (hk : k < arena.regions.size),
            ((arena.regions.set idx (arena.regions[idx].1, ba'))[k]'(hsz_eq ▸ hk)).1 =
              arena.regions[k].1 ∧
            ((arena.regions.set idx (arena.regions[idx].1, ba'))[k]'(hsz_eq ▸ hk)).2.size =
              arena.regions[k].2.size := by
          intro k hk
          simp only [Array.getElem_set]
          by_cases hki : idx = k
          · simp [← hki, ba, hba'_sz]
          · simp [hki]
        have hnw' : ArenaMem.NoWrap ⟨arena.regions.set idx (arena.regions[idx].1, ba')⟩ := by
          intro k hk; have hk0 : k < arena.regions.size := hsz_eq ▸ hk
          have hsm := hSame k hk0; rw [hsm.1, hsm.2]; exact href.1 k hk0
        have hgap' : ArenaMem.Gapped ⟨arena.regions.set idx (arena.regions[idx].1, ba')⟩ := by
          intro a b ha hb hab
          have ha0 : a < arena.regions.size := hsz_eq ▸ ha
          have hb0 : b < arena.regions.size := hsz_eq ▸ hb
          have ha' := hSame a ha0; have hb' := hSame b hb0
          rw [ha'.1, ha'.2, hb'.1]; exact href.2.1 a b ha0 hb0 hab
        have ham' : arenaMem (arenaMemRegionList
            (arena.regions.set idx (arena.regions[idx].1, ba')).toList)
            (storeMem m t addr v) := by
          let rs := arena.regions.toList
          let rs' := (arena.regions.set idx (arena.regions[idx].1, ba')).toList
          have hidx_l : idx < rs.length := by rw [Array.length_toList]; exact hidx
          have hidx_l' : idx < rs'.length := by rw [Array.length_toList, hsz_eq]; exact hidx
          have hrs_eq : rs[idx]'hidx_l = (arena.regions[idx].1, ba) := by
            rw [Array.getElem_toList hidx]
          have hrs_eq' : rs'[idx]'hidx_l' = (arena.regions[idx].1, ba') := by
            rw [Array.getElem_toList (by omega), Array.getElem_set_self]
          have htake : rs'.take idx = rs.take idx := by
            apply List.ext_getElem
            · simp [rs', rs]
            · intro j hj1 hj2
              simp only [List.getElem_take, Array.getElem_toList, rs', rs, Array.getElem_set]
              have hne : idx ≠ j := by simp only [List.length_take] at hj1; omega
              simp [hne]
          have hdrop : rs'.drop (idx + 1) = rs.drop (idx + 1) := by
            apply List.ext_getElem
            · simp [rs', rs]
            · intro j hj1 hj2
              simp only [List.getElem_drop, Array.getElem_toList, rs', rs, Array.getElem_set]
              have hne : idx ≠ idx + 1 + j := by omega
              simp [hne]
          have hm0 := href.2.2
          rw [arenaMem_mem_split rs idx hidx_l, hrs_eq] at hm0
          let p := arena.regions[idx].1.toBitVec
          let oldSlice := baSlice ba off t.bytes
          let newBytes := Nat.toBytes t.bytes (toBits t v).toNat
          have hnw_idx := href.1 idx hidx
          have hba_sz : ba.size = arena.regions[idx].2.size := rfl
          have hbalen : ba.data.toList.length = ba.size := Array.length_toList
          have hpref_len : (ba.data.toList.take off).length = off := by
            rw [List.length_take, hbalen]; omega
          have hsuff_len : (ba.data.toList.drop (off + t.bytes)).length =
              ba.size - (off + t.bytes) := by
            rw [List.length_drop, hbalen]
          have hcat_old : ba.data.toList =
              ba.data.toList.take off ++ (oldSlice ++ ba.data.toList.drop (off + t.bytes)) := by
            dsimp only [oldSlice]
            rw [baSlice_eq_drop_take ba off t.bytes hfit, ← List.append_assoc]
            have htake2 : ba.data.toList.take off ++ (ba.data.toList.drop off).take t.bytes =
                ba.data.toList.take (off + t.bytes) := by
              rw [← List.take_add, Nat.add_comm]
            rw [htake2, List.take_append_drop]
          have hcat_new : ba'.data.toList =
              ba.data.toList.take off ++ (newBytes ++ ba.data.toList.drop (off + t.bytes)) := by
            rw [writeBytesNatIn_data_toList ba off t.bytes _ hfit, List.append_assoc]
          have hsep1 := Mem.At_append_sep (ba.data.toList.take off)
            (oldSlice ++ ba.data.toList.drop (off + t.bytes)) p (by
              rw [hpref_len, List.length_append, baSlice_length, hsuff_len]; omega)
          have hsep2 := Mem.At_append_sep oldSlice (ba.data.toList.drop (off + t.bytes))
            (p + BitVec.ofNat 64 off) (by rw [baSlice_length, hsuff_len]; omega)
          have hEqOld : Eq (ba.data.toList.At p) =
              (Eq (oldSlice.At addr) ⋆
                (Eq ((ba.data.toList.take off).At p) ⋆
                  Eq ((ba.data.toList.drop (off + t.bytes)).At
                    (addr + BitVec.ofNat 64 t.bytes)))) := by
            conv => lhs; rw [hcat_old]
            rw [hsep1, hpref_len, hsep2, ← haddr, baSlice_length]; ac_rfl
          have hsep1' := Mem.At_append_sep (ba.data.toList.take off)
            (newBytes ++ ba.data.toList.drop (off + t.bytes)) p (by
              rw [hpref_len, List.length_append, Nat.toBytes_length, hsuff_len]; omega)
          have hsep2' := Mem.At_append_sep newBytes (ba.data.toList.drop (off + t.bytes))
            (p + BitVec.ofNat 64 off) (by rw [Nat.toBytes_length, hsuff_len]; omega)
          have hEqNew : Eq (ba'.data.toList.At p) =
              (Eq (newBytes.At addr) ⋆
                (Eq ((ba.data.toList.take off).At p) ⋆
                  Eq ((ba.data.toList.drop (off + t.bytes)).At
                    (addr + BitVec.ofNat 64 t.bytes)))) := by
            conv => lhs; rw [hcat_new]
            rw [hsep1', hpref_len, hsep2', ← haddr, Nat.toBytes_length]; ac_rfl
          rw [hEqOld, sep_assoc] at hm0
          have hstore := Mem.storeBytes_sep addr t.bytes oldSlice newBytes _ m
            ⟨hm0, baSlice_length ba off t.bytes, Nat.toBytes_length t.bytes _⟩
          have hstore_eq : m.storeBytes addr newBytes = storeMem m t addr v := by
            unfold storeMem; rw [mem_storeInt_def, int_toBytes_store_eq]
          rw [hstore_eq, ← sep_assoc, ← hEqNew] at hstore
          change arenaMem (arenaMemRegionList rs') (storeMem m t addr v)
          rw [arenaMem_mem_split rs' idx hidx_l', hrs_eq', htake, hdrop]
          exact hstore
        exact ⟨⟨hnw', hgap', ham'⟩, hsz_eq, hSame⟩
      · have hst : arena.storeMem t addr v = none := by
          unfold ArenaMem.storeMem; simp [hzero, hfind, hidx, hfit]
        have hgt : arena.regions[idx].2.size < off + t.bytes := by omega
        have hlb := arenaLoadBytes_none_when_straddle href hidx hoff hgt haddr
        have hnotok : ¬ storeOk m t addr := fun ⟨_, hi⟩ => by
          rw [mem_loadInt_def, hlb] at hi; cases hi
        rw [hst]
        exact ⟨⟨(fun h => nomatch h), (fun h => absurd h hnotok)⟩, (fun _ h => nomatch h)⟩

/-! ### 4.7 `readOuts` & `evalNativeArg` Equivalence -/

private theorem byteArray_extract_0_data_toList (ba : ByteArray) (len : Nat) :
    (ba.extract 0 len).data.toList = ba.data.toList.take len := by
  have hcopy : (ba.extract 0 len).data =
      ByteArray.empty.data.extract 0 0 ++ ba.data.extract 0 (0 + (len - 0)) ++
        ByteArray.empty.data.extract (0 + min (len - 0) (ba.size - 0))
          ByteArray.empty.data.size := rfl
  have h0 : ByteArray.empty.data.extract 0 0 = #[] := rfl
  have h1 : ByteArray.empty.data.extract (0 + min (len - 0) (ba.size - 0))
      ByteArray.empty.data.size = #[] := by
    rw [Array.extract_eq_empty_iff, show ByteArray.empty.data.size = 0 from rfl, Nat.min_self]
    exact Nat.zero_le _
  rw [hcopy, h0, h1, Array.empty_append, Array.append_empty, Nat.sub_zero, Nat.zero_add,
    Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]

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

private theorem readOutsLoop_spec (arena : ArenaMem) (numInputs : Nat)
    (outsSpec : Array (Nat × Nat)) (i : Nat) (acc outs : NativeOutputs)
    (hacc : acc.size = i) (hi_le : i ≤ outsSpec.size)
    (hres : readOutsLoop arena numInputs outsSpec i acc = some outs) :
    ∃ hlen : outs.size = outsSpec.size,
      (∀ (k : Nat) (hk : k < i), outs[k]'(by omega) = acc[k]'(by omega)) ∧
      (∀ (k : Nat) (hk : k < outsSpec.size), i ≤ k →
        ∃ (idx : Nat) (hidx : idx < arena.regions.size),
          idx = numInputs + outsSpec[k].1 ∧ outsSpec[k].2 ≤ arena.regions[idx].2.size ∧
          outs[k]'(by omega) = arena.regions[idx].2.data.toList.take outsSpec[k].2) := by
  by_cases hi : i < outsSpec.size
  · have hstep := hres
    rw [readOutsLoop_step, dite_true_of hi] at hstep
    cases hreg : arena.regions[numInputs + outsSpec[i].1]? with
    | none => simp [hreg] at hstep
    | some p =>
      rcases p with ⟨ptr, ba⟩
      simp only [hreg] at hstep
      by_cases hlen_ba : outsSpec[i].2 ≤ ba.size
      · simp only [hlen_ba, ↓reduceDIte] at hstep
        have ⟨hidx, hget⟩ := Array.getElem?_eq_some_iff.mp hreg
        let bs := if outsSpec[i].2 == 0 then [] else (ba.extract 0 outsSpec[i].2).data.toList
        have hbs_eq : bs = ba.data.toList.take outsSpec[i].2 := by
          dsimp only [bs]
          split
          · rename_i hz; rw [beq_iff_eq.mp hz, List.take_zero]
          · exact byteArray_extract_0_data_toList ba _
        have ih := readOutsLoop_spec arena numInputs outsSpec (i + 1) (acc.push bs) outs
          (by simp [hacc]) (by omega) hstep
        obtain ⟨holen, hpref, hsuff⟩ := ih
        refine ⟨holen, (fun k hk => ?_), (fun k hk hik => ?_)⟩
        · have hkacc : k < acc.size := by rw [hacc]; exact hk
          rw [hpref k (by omega), Array.getElem_push_lt hkacc]
        · by_cases hki : k = i
          · subst hki
            refine ⟨numInputs + outsSpec[k].1, hidx, rfl, by rw [hget]; exact hlen_ba, ?_⟩
            rw [hpref k (Nat.lt_succ_self k), hget, hbs_eq, Array.getElem_push]
            exact dite_false_of (by omega)
          · exact hsuff k hk (by omega)
      · simp only [hlen_ba, ↓reduceDIte] at hstep; cases hstep
  · have hstep := hres
    rw [readOutsLoop_step, dite_false_of hi, Option.some.injEq] at hstep
    subst hstep
    have heq : i = outsSpec.size := by omega
    refine ⟨hacc.trans heq, (fun _ _ => rfl), (fun _ _ _ => by omega)⟩
termination_by outsSpec.size - i

private theorem scrBufs_getD_fst (arena : ArenaMem) (numInputs j : Nat)
    (hidx : numInputs + j < arena.regions.size) :
    ((arena.scrBufs numInputs).getD j (0#64, [])).1 =
      arena.regions[numInputs + j].1.toBitVec := by
  have hj : j < (arena.scrBufs numInputs).length := by
    simp only [ArenaMem.scrBufs, arenaMemRegionList, List.length_map, List.length_drop,
      Array.length_toList]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  simp only [ArenaMem.scrBufs, arenaMemRegionList, List.getElem_map, List.getElem_drop,
    Array.getElem_toList]

public theorem arenaReadOuts_eq {arena : ArenaMem} {m : Mem 64}
    (href : ArenaRefines arena m) (numInputs : Nat) (outsSpec : Array (Nat × Nat))
    {outs : NativeOutputs} (hres : arena.readOuts numInputs outsSpec = some outs) :
    ArenaReadsOuts m (arena.scrBufs numInputs) outsSpec outs := by
  obtain ⟨hlen, _, hsuff⟩ := readOutsLoop_spec arena numInputs outsSpec 0 _ outs rfl (Nat.zero_le _)
    hres
  refine ⟨hlen, fun k hk => ?_⟩
  obtain ⟨idx, hidx, rfl, hlen_ba, houts⟩ := hsuff k hk (Nat.zero_le _)
  rw [houts, scrBufs_getD_fst arena numInputs outsSpec[k].1 hidx]
  have hlb := loadBytes_of_region_slice href hidx (off := 0) (len := outsSpec[k].2) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hlb
  rw [hlb, baSlice_eq_drop_take _ 0 _ (by omega), List.drop_zero]

private theorem readOutsLoop_some_of_wf (arena : ArenaMem) (inputs : Array ByteArray)
    (abi : NativeAbi) (hsizes : ArenaHasSizes arena inputs abi.scratch)
    (hwf : abi.outsWellFormed = true) (i : Nat) (_hi : i ≤ abi.outs.size)
    (acc : NativeOutputs) :
    (readOutsLoop arena inputs.size abi.outs i acc).isSome = true := by
  by_cases hilt : i < abi.outs.size
  · rw [readOutsLoop_step, dite_true_of hilt]
    dsimp only
    obtain ⟨hj, hcap⟩ := NativeAbi.outsWellFormed_bound hwf hilt
    have hidx : inputs.size + abi.outs[i].1 < arena.regions.size := by
      rw [hsizes.size_eq]; omega
    rw [Array.getElem?_eq_getElem hidx]
    dsimp only
    have hsz := hsizes.scr_size abi.outs[i].1 hj
    have hle : abi.outs[i].2 ≤ arena.regions[inputs.size + abi.outs[i].1].2.size := by omega
    simp only [hle, ↓reduceDIte]
    exact readOutsLoop_some_of_wf arena inputs abi hsizes hwf (i + 1) (by omega) _
  · rw [readOutsLoop_step, dite_false_of hilt]; rfl
termination_by abi.outs.size - i
public theorem arenaReadOuts_some_of_wf (arena : ArenaMem) (inputs : Array ByteArray)
    (abi : NativeAbi) (hsizes : ArenaHasSizes arena inputs abi.scratch)
    (hwf : abi.outsWellFormed = true) :
    ∃ outs, arena.readOuts inputs.size abi.outs = some outs :=
  Option.isSome_iff_exists.mp
    (readOutsLoop_some_of_wf arena inputs abi hsizes hwf 0 (Nat.zero_le _) _)
private theorem inBufs_getD_eq (arena : ArenaMem) (numInputs i : Nat)
    (hnum : numInputs ≤ arena.regions.size) :
    (arena.inBufs numInputs).getD i (0#64, []) =
      if i < numInputs then
        match arena.regions[i]? with
        | some r => (r.1.toBitVec, r.2.data.toList)
        | none => (0#64, [])
      else (0#64, []) := by
  have hin_len : (arena.inBufs numInputs).length = numInputs := by
    simp [ArenaMem.inBufs, arenaMemRegionList]; omega
  by_cases hi : i < numInputs
  · have hreg := Array.getElem?_eq_getElem (by omega : i < arena.regions.size)
    have hbuf : i < (arena.inBufs numInputs).length := by omega
    simp only [hi, ↓reduceIte, hreg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbuf,
      Option.getD_some]
    simp [ArenaMem.inBufs, arenaMemRegionList]
  · have hnone : (arena.inBufs numInputs)[i]? = none := List.getElem?_eq_none (by omega)
    rw [List.getD_eq_getElem?_getD, hnone]
    simp [hi]

private theorem scrBufs_getD_eq (arena : ArenaMem) (numInputs j : Nat) :
    (arena.scrBufs numInputs).getD j (0#64, []) =
      match arena.regions[numInputs + j]? with
      | some r => (r.1.toBitVec, r.2.data.toList)
      | none => (0#64, []) := by
  by_cases hj : numInputs + j < arena.regions.size
  · have hreg := Array.getElem?_eq_getElem hj
    have hbuf : j < (arena.scrBufs numInputs).length := by
      simp [ArenaMem.scrBufs, arenaMemRegionList]; omega
    rw [hreg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbuf]
    simp [ArenaMem.scrBufs, arenaMemRegionList]
  · have hreg : arena.regions[numInputs + j]? = none := Array.getElem?_eq_none (by omega)
    have hnone : (arena.scrBufs numInputs)[j]? = none :=
      List.getElem?_eq_none (by simp [ArenaMem.scrBufs, arenaMemRegionList]; omega)
    rw [hreg, List.getD_eq_getElem?_getD, hnone]; rfl

public theorem arenaEvalNativeArg_eq (arena : ArenaMem) (numInputs : Nat)
    (hnum : numInputs ≤ arena.regions.size) (arg : NativeArg) :
    arena.evalNativeArg numInputs arg =
      evalNativeArg (arena.inBufs numInputs) (arena.scrBufs numInputs) arg := by
  cases arg with
  | imm v => rfl
  | ptr i =>
    dsimp only [ArenaMem.evalNativeArg, evalNativeArg]
    simp only [inBufs_getD_eq arena numInputs i hnum]
    split <;> first | (cases arena.regions[i]? <;> rfl) | rfl
  | len i =>
    dsimp only [ArenaMem.evalNativeArg, evalNativeArg]
    simp only [inBufs_getD_eq arena numInputs i hnum]
    split
    · cases arena.regions[i]? <;> first | rfl | (dsimp only; rw [Array.length_toList]; rfl)
    · rfl
  | scratchPtr j =>
    dsimp only [ArenaMem.evalNativeArg, evalNativeArg]
    simp only [scrBufs_getD_eq arena numInputs j]
    cases arena.regions[numInputs + j]? <;> rfl
  | scratchLen j =>
    dsimp only [ArenaMem.evalNativeArg, evalNativeArg]
    simp only [scrBufs_getD_eq arena numInputs j]
    cases arena.regions[numInputs + j]? <;>
      first | rfl | (dsimp only; rw [Array.length_toList]; rfl)
end LeanQbe.T.Native
