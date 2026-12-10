/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundThm

/-!
# `BasicMem` Scalar Slot Codec & Memory Primitives (`MiniRustSpec.BasicMemCodec`)

Foundational `BasicMem X86_64` slot-level lemmas for closing the bidirectional
`FuncWp` ↔ `RegFuncWp` simulation (`<= std3`, `0` sorry, `0` axiom):
- **`decodeVal_encodeVal_u64` & `ScalarRoundTrip`**: exact byte encode/decode round-trip and
  uninitialized-byte rejection for `U64` and `Bool`.
- **`basicMem_slotAddr_valid_disjoint`**: proves `slotAddr 1 idx` satisfies `BasicMemory.allocate`'s
  demonic `pickInt` predicate whenever all live allocations sit at `slotAddr 1 idx'` (`idx' ≠ idx`).
- **`basicMem_load_at_slot`, `basicMem_store_at_slot`, `basicMem_raw_store_at_slot`,
  `basicMem_dealloc_at_slot`**: exact symbolic reductions for `memLoadVal`, `memStoreVal`,
  raw `BasicMemory.store` (used by `.Deinit`), and `BasicMemory.deallocate` on slot `k`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr

public section

/-! ## 1. `ScalarRoundTrip` (`U64` and `Bool`) -/

private theorem mapM_data_init {Prov : Type} :
    ∀ (xs : List UInt8),
      (xs.map fun b => AbstractByte.Init (Prov := Prov) b none).mapM AbstractByte.data = some xs
  | [] => rfl
  | _ :: tl => by
      rw [List.map_cons, List.mapM_cons]
      change Option.bind (some _) (fun a => Option.bind ((tl.map _).mapM AbstractByte.data)
        (fun as => some (a :: as))) = _
      rw [mapM_data_init tl]; rfl

/-- Exact little-endian encode/decode round-trip for `IntType.U64` on `X86_64`. -/
theorem decodeVal_encodeVal_u64 {x : Int} (hrep : IntType.U64.canRepresent x = true) :
    ∃ bs, encodeVal X86_64 (Prov := BasicProv) (.Int IntType.U64) (.Int x) = some bs ∧
      bs.length = 8 ∧
      decodeVal X86_64 (Prov := BasicProv) (.Int IntType.U64) bs = some (.Int x) := by
  have hbounds := intToBitVec_toNat_unsigned IntType.U64 x rfl hrep
  have hx_lo : 0 ≤ x := hbounds.1
  have hx_hi : x < 2 ^ 64 := by
    have := hbounds.2.1
    simp only [IntType.U64, Size.fromBytesConst] at this
    omega
  have hnot_neg : ¬ (x < 0) := by omega
  unfold encodeVal encodeValAux encodeIntPure Target.endianness Endianness.encode
  have hinb : SpecInt.inBounds x IntType.U64.signed IntType.U64.size = true := hrep
  simp only [hinb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_neg, Option.map_some]
  have hend : Target.ENDIANNESS X86_64 = .LittleEndian := rfl
  rw [hend]
  refine ⟨_, rfl, by simp [IntType.U64, Size.fromBytesConst], ?_⟩
  unfold decodeVal decodeValAux
  rw [mapM_data_init]
  have hlen : ((List.map (fun j => UInt8.ofNat ((SpecInt.shrNat x (j * 8)).emod 256).toNat)
      (List.range IntType.U64.size.raw).reverse).reverse.map
        fun b => AbstractByte.Init (Prov := BasicProv) b none).length =
      IntType.U64.size.bytesNat := by
    simp [IntType.U64, Size.fromBytesConst, Size.bytesNat]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hdec : runPanic ((Target.endianness X86_64).decode IntType.U64.signed
      (List.map (fun j => UInt8.ofNat ((SpecInt.shrNat x (j * 8)).emod 256).toNat)
        (List.range IntType.U64.size.raw).reverse).reverse) = .ok x := by
    change runPanic (Endianness.LittleEndian.decode .Unsigned
      (List.map (fun j => UInt8.ofNat ((Int.fdiv x (2 ^ (j * 8))).emod 256).toNat)
        (List.range 8).reverse).reverse) = .ok x
    unfold Endianness.decode
    rw [List.reverse_reverse]
    have hr8 : (List.range 8).reverse = [7, 6, 5, 4, 3, 2, 1, 0] := rfl
    rw [hr8]
    dsimp only [List.map, List.head?, List.tail, unwrapOptM, runPanic,
      ITree.bind, Pure.pure, ITree.pure, Bind.bind, List.foldl]
    congr 1
    have hbyte : ∀ k : Nat,
        Int.ofNat (UInt8.ofNat ((Int.fdiv x (2 ^ k)).emod 256).toNat).toNat =
          (x / (2 ^ k : Int)) % 256 := by
      intro k
      have hpos : (0 : Int) < Int.ofNat (2 ^ k) := by
        have := Nat.two_pow_pos k; simp only [Int.ofNat_eq_natCast]; omega
      have hlo : 0 ≤ (Int.fdiv x (2 ^ k)).emod 256 :=
        Int.emod_nonneg _ (by decide)
      have hhi : (Int.fdiv x (2 ^ k)).emod 256 < 256 :=
        Int.emod_lt_of_pos _ (by decide)
      have hu8 : (UInt8.ofNat ((Int.fdiv x (2 ^ k)).emod 256).toNat).toNat =
          ((Int.fdiv x (2 ^ k)).emod 256).toNat % 256 := BitVec.toNat_ofNat _ 8
      rw [hu8, Nat.mod_eq_of_lt (by omega), Int.ofNat_eq_natCast,
        Int.toNat_of_nonneg hlo]
      have hfdiv : Int.fdiv x (2 ^ k) = x / (2 ^ k : Int) := by
        have hp : (0 : Int) < (2 ^ k : Int) := by simpa [Int.ofNat_eq_natCast] using hpos
        exact Int.fdiv_eq_ediv_of_nonneg x (Int.le_of_lt hp)
      rw [hfdiv]; rfl
    simp only [hbyte 56, hbyte 48, hbyte 40, hbyte 32, hbyte 24, hbyte 16, hbyte 8, hbyte 0]
    omega
  rw [hdec]; dsimp only; rw [hrep]; rfl

/-- Specification for a non-zero-sized scalar local type (`u64` or `bool`) with exact byte
round-trip, uninitialized-byte rejection, and reflexive `Ty.beq` on `X86_64`. -/
@[expose] def ScalarRoundTrip (ty : Ty) : Prop :=
  (ty = .Int IntType.U64 ∨ ty = .Bool) ∧
  ∃ sz al,
    ty.layout? X86_64 = some (.Sized sz al) ∧
    0 < sz.raw ∧ sz.raw ≤ 8 ∧ al.log2 ≤ 3 ∧
    (∀ t', (ty == t') = true ↔ t' = ty) ∧
    (∀ v bs, encodeVal X86_64 (Prov := BasicProv) ty v = some bs →
      bs.length = sz.raw ∧ decodeVal X86_64 (Prov := BasicProv) ty bs = some v) ∧
    decodeVal X86_64 (Prov := BasicProv) ty (List.replicate sz.raw .Uninit) = none

theorem scalarRoundTrip_u64 : ScalarRoundTrip (.Int IntType.U64) := by
  refine ⟨Or.inl rfl, Size.mk 8, Align.mk 3, rfl, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro t'
    show Ty.beq (Ty.Int IntType.U64) t' = true ↔ t' = Ty.Int IntType.U64
    cases t' with
    | Int it' =>
        unfold Ty.beq
        rcases it' with ⟨sg', ⟨sz'⟩⟩
        change ((Signedness.Unsigned == sg') && (8 == sz')) = true ↔
          Ty.Int ⟨sg', ⟨sz'⟩⟩ = Ty.Int ⟨.Unsigned, ⟨8⟩⟩
        constructor
        · intro h
          rw [Bool.and_eq_true] at h
          have h1 : sg' = .Unsigned := by cases sg' <;> first | rfl | cases h.1
          have h2 : sz' = 8 := (beq_iff_eq.mp h.2).symm
          subst h1 h2; rfl
        · intro h
          injection h with hi; cases hi; rfl
    | _ =>
        unfold Ty.beq
        exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  · intro v bs henc
    cases v with
    | Int x =>
        have hinb : IntType.U64.canRepresent x = true := by
          unfold encodeVal encodeValAux encodeIntPure Target.endianness Endianness.encode at henc
          unfold IntType.canRepresent
          by_cases h : SpecInt.inBounds x IntType.U64.signed IntType.U64.size = true
          · exact h
          · have hf : SpecInt.inBounds x IntType.U64.signed IntType.U64.size = false :=
              Bool.eq_false_iff.mpr h
            simp [hf] at henc
        obtain ⟨bs', hbs', hlen, hdec⟩ := decodeVal_encodeVal_u64 hinb
        rw [hbs'] at henc; cases henc
        exact ⟨hlen, hdec⟩
    | _ => unfold encodeVal encodeValAux at henc; cases henc
  · unfold decodeVal decodeValAux
    simp only [IntType.U64, Size.fromBytesConst, Size.bytesNat]
    rfl

theorem scalarRoundTrip_bool : ScalarRoundTrip .Bool := by
  refine ⟨Or.inr rfl, Size.mk 1, Align.mk 0, rfl, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro t'
    show Ty.beq Ty.Bool t' = true ↔ t' = Ty.Bool
    cases t' with
    | Bool => unfold Ty.beq; exact Iff.intro (fun _ => rfl) (fun _ => rfl)
    | _ => unfold Ty.beq; exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  · intro v bs henc
    unfold encodeVal encodeValAux at henc
    cases v with
    | Bool b =>
        cases henc
        cases b <;> refine ⟨rfl, ?_⟩ <;> (unfold decodeVal decodeValAux; rfl)
    | _ => cases henc
  · unfold decodeVal decodeValAux; rfl

/-! ## 2. Out-of-Order Fixed-Slot `BasicMemory.allocate` Witness -/

/-- `slotAddr 1 idx` satisfies `BasicMemory.allocate`'s `pickInt` predicate whenever every live
allocation in `mm` sits at `slotAddr 1 idx'` for some `idx' ≠ idx` with `data.length ≤ 8`. -/
theorem basicMem_slotAddr_valid_disjoint {mm : BasicMem X86_64} {idx : Nat}
    {sz : Size} {al : Align}
    (hidx : idx < 1024) (hsz : sz.raw ≤ 8) (hal : al.log2 ≤ 3)
    (hlive : ∀ a ∈ mm.allocations, a.live = true →
      ∃ idx', idx' ≠ idx ∧ a.addr = slotAddr 1 idx' ∧ a.data.length ≤ 8) :
    let addr := slotAddr 1 idx
    (if addr ≤ 0 then false
     else if !(al.isAligned addr) then false
     else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64)) then false
     else if mm.allocations.any (fun a => a.live && a.overlaps addr sz) then false
     else true) = true := by
  intro addr
  have hgt : (1 : Int) < addr := slotAddr_gt 1 idx
  have haddr_pos : ¬ (addr ≤ 0) := by omega
  have hal_ok : al.isAligned addr = true := slotAddr_aligned 1 idx al hal
  have hinb : SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    have hps : Target.ptrSize X86_64 = Size.fromBytesConst 8 := rfl
    rw [hps]
    unfold SpecInt.inBounds SpecInt.bringInBounds Size.fromBytesConst Size.isZero Size.bytes
    have hupper : addr + Int.ofNat sz.raw < Int.ofNat (2 ^ (8 * 8)) := by
      unfold addr slotAddr; simp only [Int.ofNat_eq_natCast]; omega
    have hlower : 0 ≤ addr + Int.ofNat sz.raw := by
      simp only [Int.ofNat_eq_natCast]; omega
    have heq : (addr + Int.ofNat sz.raw).emod (Int.ofNat (2 ^ (8 * 8))) =
        addr + Int.ofNat sz.raw := by
      change (addr + Int.ofNat sz.raw) % Int.ofNat (2 ^ (8 * 8)) = _
      exact Int.emod_eq_of_lt hlower hupper
    simp; exact heq.symm
  have hnoov : mm.allocations.any (fun a => a.live && a.overlaps addr sz) = false := by
    rw [List.any_eq_false]
    intro a ha
    simp only [Bool.and_eq_true, not_and]
    intro halive
    obtain ⟨idx', hne, haddr', hlen'⟩ := hlive a ha halive
    unfold Allocation.overlaps Allocation.size Size.bytes
    rw [haddr']
    have hdisj := slotAddr_disjoint 1 hne
      (szi := Int.ofNat a.data.length) (szj := Int.ofNat sz.raw)
      ⟨Int.natCast_nonneg _, by simp only [Int.ofNat_eq_natCast]; omega⟩
      ⟨Int.natCast_nonneg _, by simp only [Int.ofNat_eq_natCast]; omega⟩
    have hcond : (decide (slotAddr 1 idx' + Int.ofNat a.data.length ≤ addr) ||
        decide (addr + Int.ofNat sz.raw ≤ slotAddr 1 idx')) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hdisj
    simp only [hcond, ↓reduceIte, beq_iff_eq]
    exact slotAddr_ne 1 hne
  simp only [haddr_pos, ↓reduceIte, hal_ok, Bool.not_true, Bool.false_eq_true, hinb, hnoov]

/-! ## 3. Symbolic Slot Load, Store & Deallocate Reductions -/

private theorem specList_indexAtM_ofNat {α : Type} (xs : SpecList α) {k : Nat}
    (hk : k < xs.length) :
    SpecList.indexAtM xs (Int.ofNat k) = ITree.ret (xs[k]'hk) := by
  unfold SpecList.indexAtM assertM unwrapOptM
  have hnn : decide (Int.ofNat k ≥ 0) = true := decide_eq_true (Int.natCast_nonneg k)
  have htoNat : (Int.ofNat k).toNat = k := rfl
  have hget : xs[k]? = some (xs[k]'hk) := List.getElem?_eq_getElem hk
  simp only [hnn, ↓reduceIte, htoNat, hget]
  rfl

private theorem specList_setM_ofNat {α : Type} (xs : SpecList α) {k : Nat}
    (hk : k < xs.length) (v : α) :
    SpecList.setM xs (Int.ofNat k) v = ITree.ret (xs.set k v) := by
  unfold SpecList.setM
  change ITree.bind (SpecList.indexAtM xs (Int.ofNat k))
    (fun _ => ITree.ret (xs.set (Int.ofNat k).toNat v)) = _
  rw [specList_indexAtM_ofNat xs hk]
  rfl

private theorem specList_subslice_full {α : Type} (xs : SpecList α) {sz : Size}
    (hlen : xs.length = sz.raw) :
    SpecList.subsliceWithLengthM xs 0 sz.bytes = ITree.ret xs := by
  unfold SpecList.subsliceWithLengthM assertM Size.bytes
  have hc1 : (decide ((0 : Int) ≥ 0) && decide (Int.ofNat sz.raw ≥ 0)) = true := by
    simp [Int.natCast_nonneg]
  have hc2 : decide ((0 : Int).toNat + (Int.ofNat sz.raw).toNat ≤ xs.length) = true := by
    have h0 : (0 : Int).toNat = 0 := rfl
    have h1 : (Int.ofNat sz.raw).toNat = sz.raw := rfl
    rw [h0, h1, Nat.zero_add, hlen]
    exact decide_eq_true (Nat.le_refl _)
  simp only [hc1, ↓reduceIte]
  change ITree.bind (.ret ()) (fun _ =>
    ITree.bind (if decide ((0 : Int).toNat + (Int.ofNat sz.raw).toNat ≤ xs.length)
      then .ret () else specPanic _)
      (fun _ => .ret ((xs.drop (0 : Int).toNat).take (Int.ofNat sz.raw).toNat))) = _
  simp only [hc2, ↓reduceIte, ITree.bind]
  have h0 : (0 : Int).toNat = 0 := rfl
  have htoNat : (Int.ofNat sz.raw).toNat = sz.raw := rfl
  rw [h0, List.drop_zero, htoNat, ← hlen, List.take_length]

private theorem specList_writeSubslice_full {α : Type} (xs bs : SpecList α)
    (hlen : bs.length = xs.length) :
    SpecList.writeSubsliceAtIndexM xs 0 bs = ITree.ret bs := by
  unfold SpecList.writeSubsliceAtIndexM assertM
  have hc1 : decide ((0 : Int) ≥ 0) = true := by decide
  have hc2 : decide ((0 : Int).toNat + bs.length ≤ xs.length) = true := by
    have h0 : (0 : Int).toNat = 0 := rfl
    rw [h0, Nat.zero_add, hlen]
    exact decide_eq_true (Nat.le_refl _)
  simp only [hc1, ↓reduceIte]
  change ITree.bind (.ret ()) (fun _ =>
    ITree.bind (if decide ((0 : Int).toNat + bs.length ≤ xs.length)
      then .ret () else specPanic _)
      (fun _ => .ret (xs.take (0 : Int).toNat ++ bs ++ xs.drop ((0 : Int).toNat + bs.length)))) = _
  simp only [hc2, ↓reduceIte, ITree.bind]
  have h0 : (0 : Int).toNat = 0 := rfl
  rw [h0, List.take_zero, List.nil_append, Nat.zero_add, hlen, List.drop_length, List.append_nil]

private theorem bind_liftM_ret {α β : Type} (x : α)
    (f : α → ExceptT TerminationInfo (ITree PanicSig) β) :
    ITree.bind (liftM (m := ITree PanicSig) (n := ResultPanicM) (ITree.ret x)).run
      (ExceptT.bindCont f) = (f x).run := rfl

/-- `BasicMemory.checkPtr` on live slot `k` at offset `0` with size matching `a.data.length`. -/
theorem basicMem_checkPtr_at_slot {mm : BasicMem X86_64} {k : Nat} {sz : Size}
    (hk : k < mm.allocations.length)
    (hsz : 0 < sz.raw)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw) :
    (mm.checkPtr ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ sz).run =
      .ret (.ok (some (⟨Int.ofNat k⟩, (), Size.ZERO))) := by
  unfold BasicMemory.checkPtr
  have hszZ : sz.isZero = false := by
    unfold Size.isZero; exact beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hsz)
  rw [hszZ]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change ITree.bind
    (liftM (m := ITree PanicSig) (n := ResultPanicM)
      (SpecList.indexAtM mm.allocations (Int.ofNat k))).run _ = _
  rw [specList_indexAtM_ofNat mm.allocations hk, bind_liftM_ret]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Pure.pure, ExceptT.pure]
  rw [hlive, Int.sub_self]
  have haSz : (mm.allocations[k]'hk).size = sz := by
    unfold Allocation.size; exact congrArg Size.mk hlen
  rw [haSz]
  have hbnd : (decide ((0 : Int) < 0) || decide (0 + sz.bytes > sz.bytes)) = false := by
    have h1 : decide ((0 : Int) < 0) = false := by decide
    have h2 : decide (0 + sz.bytes > sz.bytes) = false :=
      decide_eq_false (by rw [Int.zero_add]; exact Int.lt_irrefl _)
    rw [h1, h2]; rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbnd]
  rfl

/-- Raw `BasicMemory.load` on live aligned slot `k` returns `a.data`. -/
theorem basicMem_raw_load_at_slot {mm : BasicMem X86_64} {k : Nat} {sz : Size} {al : Align}
    (hk : k < mm.allocations.length)
    (hsz : 0 < sz.raw)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (mm.load ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ sz al).run =
      .ret (.ok (mm.allocations[k]'hk).data) := by
  unfold BasicMemory.load
  rw [hal]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change ITree.bind (mm.checkPtr ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ sz).run
    _ = _
  rw [basicMem_checkPtr_at_slot hk hsz hlive hlen]
  dsimp only [ITree.bind, ExceptT.bindCont]
  change ITree.bind
    (liftM (m := ITree PanicSig) (n := ResultPanicM)
      (SpecList.indexAtM mm.allocations (Int.ofNat k))).run _ = _
  rw [specList_indexAtM_ofNat mm.allocations hk, bind_liftM_ret]
  have hoff : Size.ZERO.bytes = 0 := rfl
  change (liftM (m := ITree PanicSig) (n := ResultPanicM)
    (SpecList.subsliceWithLengthM (mm.allocations[k]'hk).data Size.ZERO.bytes sz.bytes)).run = _
  rw [hoff, specList_subslice_full (mm.allocations[k]'hk).data hlen]
  rfl

/-- Loading a live aligned slot `k` via `memLoadVal` reduces to `decodeVal X86_64 ty a.data`. -/
theorem basicMem_load_at_slot {mm : BasicMem X86_64} {k : Nat} {ty : Ty} {sz : Size} {al : Align}
    (hk : k < mm.allocations.length)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hsz : 0 < sz.raw)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    memLoadVal X86_64 mm
      ⟨⟨⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩, none⟩, true⟩ ty =
      decodeVal X86_64 ty (mm.allocations[k]'hk).data := by
  unfold memLoadVal
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlay, Bind.bind, Option.bind]
  rw [basicMem_raw_load_at_slot hk hsz hlive hlen hal]
  rfl

/-- Raw `BasicMemory.store` on live aligned slot `k` updates `mm.allocations[k].data := bs`. -/
theorem basicMem_raw_store_at_slot {mm : BasicMem X86_64} {k : Nat}
    {sz : Size} {al : Align} {bs : List (AbstractByte BasicProv)}
    (hk : k < mm.allocations.length)
    (hsz : 0 < sz.raw)
    (hbsLen : bs.length = sz.raw)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (mm.store ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ bs al).run =
      .ret (.ok ⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩) := by
  unfold BasicMemory.store
  rw [hal]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change ITree.bind
    (mm.checkPtr ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ ⟨bs.length⟩).run _ = _
  have hszBs : 0 < (Size.mk bs.length).raw := hbsLen ▸ hsz
  have hlenBs : (mm.allocations[k]'hk).data.length = (Size.mk bs.length).raw :=
    hlen.trans hbsLen.symm
  rw [basicMem_checkPtr_at_slot hk hszBs hlive hlenBs]
  dsimp only [ITree.bind, ExceptT.bindCont]
  change ITree.bind
    (liftM (m := ITree PanicSig) (n := ResultPanicM)
      (SpecList.indexAtM mm.allocations (Int.ofNat k))).run _ = _
  rw [specList_indexAtM_ofNat mm.allocations hk, bind_liftM_ret]
  have hoff : Size.ZERO.bytes = 0 := rfl
  change ITree.bind
    (liftM (m := ITree PanicSig) (n := ResultPanicM)
      (SpecList.writeSubsliceAtIndexM (mm.allocations[k]'hk).data Size.ZERO.bytes bs)).run _ = _
  rw [hoff, specList_writeSubslice_full (mm.allocations[k]'hk).data bs (hbsLen.trans hlen.symm),
    bind_liftM_ret]
  change ITree.bind
    (liftM (m := ITree PanicSig) (n := ResultPanicM)
      (SpecList.setM mm.allocations (Int.ofNat k) _)).run _ = _
  rw [specList_setM_ofNat mm.allocations hk, bind_liftM_ret]
  rfl

/-- Storing valid encoded bytes `bs` into live aligned slot `k` via `memStoreVal` updates
`mm.allocations[k].data := bs`. -/
theorem basicMem_store_at_slot {mm : BasicMem X86_64} {k : Nat} {ty : Ty}
    {sz : Size} {al : Align} {v : Value BasicProv} {bs : List (AbstractByte BasicProv)}
    (hk : k < mm.allocations.length)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hsz : 0 < sz.raw)
    (henc : encodeVal X86_64 ty v = some bs)
    (hbsLen : bs.length = sz.raw)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    memStoreVal X86_64 mm
      ⟨⟨⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩, none⟩, true⟩ ty v =
      some ⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩ := by
  unfold memStoreVal
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlay, henc, Bind.bind, Option.bind]
  rw [basicMem_raw_store_at_slot hk hsz hbsLen hlive hlen hal]
  rfl

/-- Deallocating live stack slot `k` via `BasicMemory.deallocate` sets `live := false`. -/
theorem basicMem_dealloc_at_slot {mm : BasicMem X86_64} {k : Nat} {sz : Size} {al : Align}
    (hk : k < mm.allocations.length)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hkind : (mm.allocations[k]'hk).kind = .Stack)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : (mm.allocations[k]'hk).align = al) :
    (mm.deallocate ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ .Stack sz al).run =
      .ret (.ok ⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩) := by
  unfold BasicMemory.deallocate
  change ITree.bind
    (liftM (m := ITree PanicSig) (n := ResultPanicM)
      (SpecList.indexAtM mm.allocations (Int.ofNat k))).run _ = _
  rw [specList_indexAtM_ofNat mm.allocations hk, bind_liftM_ret]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Pure.pure, ExceptT.pure]
  have haSz : (mm.allocations[k]'hk).size = sz := by
    unfold Allocation.size; exact congrArg Size.mk hlen
  have haddrNe : ((mm.allocations[k]'hk).addr != (mm.allocations[k]'hk).addr) = false :=
    bne_self_eq_false _
  have hkindNe : (AllocationKind.Stack != AllocationKind.Stack) = false := rfl
  have hszNe : (sz != sz) = false := by
    rcases sz with ⟨sr⟩; exact bne_self_eq_false sr
  have halNe : (al != al) = false := by
    rcases al with ⟨ar⟩; exact bne_self_eq_false ar
  rw [hlive, hkind, haSz, hal]
  simp only [Bool.not_true, Bool.false_eq_true, haddrNe, hkindNe, hszNe, halNe, ↓reduceIte]
  change ITree.bind
    (liftM (m := ITree PanicSig) (n := ResultPanicM)
      (SpecList.setM mm.allocations (Int.ofNat k) _)).run _ = _
  rw [specList_setM_ofNat mm.allocations hk, bind_liftM_ret]
  rfl

/-! ## 4. Additional `SpecMap.remove` Lookup Lemmas & `PureLocalScalarFn` -/

theorem specMap_remove_fst_eq_get {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) (k : LocalName) :
    (m.remove k).1 = m.get k := by
  unfold LocalKeysSorted at hs
  unfold SpecMap.remove SpecMap.get
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      (SpecMap.removeSorted k xs).1 =
        (xs.find? (fun (ek, _) => compare ek k == .eq)).map Prod.snd := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro hpw
        rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        dsimp only [SpecMap.removeSorted, List.find?]
        cases hc : compare k ek with
        | lt =>
            have hlt : lnNat k < lnNat ek := by
              rcases k with ⟨⟨r1⟩⟩; rcases ek with ⟨⟨r2⟩⟩
              change compare r1 r2 = .lt at hc
              simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at hc
              split at hc
              · assumption
              · split at hc <;> cases hc
            have hf : (compare ek k == .eq) = false := by
              apply Bool.eq_false_iff.mpr; intro hb
              have heq := beq_iff_eq.mp hb
              rcases ek with ⟨⟨r2⟩⟩; rcases k with ⟨⟨r1⟩⟩
              change compare r2 r1 = .eq at heq
              simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at heq
              split at heq
              · cases heq
              · split at heq
                · rename_i he; subst he; exact Nat.lt_irrefl _ hlt
                · cases heq
            rw [hf]
            have hnone : tl.find? (fun (ek', _) => compare ek' k == .eq) = none := by
              apply List.find?_eq_none.mpr
              intro p hp
              have hlt2 : lnNat k < lnNat p.1 :=
                Nat.lt_trans hlt (hpw.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
              intro hb
              have heq := beq_iff_eq.mp hb
              rcases p with ⟨⟨⟨rp⟩⟩, _⟩; rcases k with ⟨⟨rk⟩⟩
              change compare rp rk = .eq at heq
              simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at heq
              split at heq
              · cases heq
              · split at heq
                · rename_i he; subst he; exact Nat.lt_irrefl _ hlt2
                · cases heq
            rw [hnone]; rfl
        | eq =>
            have ht : (compare ek k == .eq) = true := by
              rcases k with ⟨⟨r1⟩⟩; rcases ek with ⟨⟨r2⟩⟩
              change compare r1 r2 = .eq at hc
              simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at hc
              split at hc
              · cases hc
              · split at hc
                · rename_i he; subst he
                  change (compare r1 r1 == .eq) = true
                  simp [compare, compareOfLessAndEq]
                · cases hc
            rw [ht]; rfl
        | gt =>
            have hf : (compare ek k == .eq) = false := by
              rcases k with ⟨⟨r1⟩⟩; rcases ek with ⟨⟨r2⟩⟩
              change compare r1 r2 = .gt at hc
              simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at hc
              split at hc
              · cases hc
              · split at hc
                · cases hc
                · rename_i h1 h2
                  have hlt : r2.toNat < r1.toNat := by
                    have hne : r1.toNat ≠ r2.toNat := fun h =>
                      h2 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
                    omega
                  change (compare r2 r1 == .eq) = false
                  simp [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt, hlt]
            rw [hf]; exact ih hpw.2
  rw [go m.entries hs]
  cases m.entries.find? _ <;> rfl

theorem specMap_get_remove_self {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) (k : LocalName) :
    (m.remove k).2.get k = none := by
  unfold LocalKeysSorted at hs
  unfold SpecMap.remove SpecMap.get
  have hnone : ((SpecMap.removeSorted k m.entries).2.find?
      (fun (ek, _) => compare ek k == .eq)) = none := by
    have go : ∀ (xs : List (LocalName × V)),
        List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
        (SpecMap.removeSorted k xs).2.find? (fun (ek, _) => compare ek k == .eq) = none := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hpw
          rcases hd with ⟨ek, ev⟩
          rw [List.map_cons, List.pairwise_cons] at hpw
          dsimp only [SpecMap.removeSorted]
          cases hc : compare k ek with
          | lt =>
              have hlt : lnNat k < lnNat ek := by
                rcases k with ⟨⟨r1⟩⟩; rcases ek with ⟨⟨r2⟩⟩
                change compare r1 r2 = .lt at hc
                simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at hc
                split at hc
                · assumption
                · split at hc <;> cases hc
              apply List.find?_eq_none.mpr
              intro p hp
              have hltP : lnNat k < lnNat p.1 := by
                rcases List.mem_cons.mp hp with rfl | htl
                · exact hlt
                · exact Nat.lt_trans hlt (hpw.1 p.1 (List.mem_map.mpr ⟨p, htl, rfl⟩))
              intro hb
              have heq := beq_iff_eq.mp hb
              rcases p with ⟨⟨⟨rp⟩⟩, _⟩; rcases k with ⟨⟨rk⟩⟩
              change compare rp rk = .eq at heq
              simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at heq
              split at heq
              · cases heq
              · split at heq
                · rename_i he; subst he; exact Nat.lt_irrefl _ hltP
                · cases heq
          | eq =>
              have heqK : k = ek := by
                rcases k with ⟨⟨r1⟩⟩; rcases ek with ⟨⟨r2⟩⟩
                change compare r1 r2 = .eq at hc
                simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at hc
                split at hc
                · cases hc
                · split at hc
                  · rename_i he; subst he; rfl
                  · cases hc
              subst heqK
              apply List.find?_eq_none.mpr
              intro p hp
              have hltP : lnNat k < lnNat p.1 :=
                hpw.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
              intro hb
              have heq := beq_iff_eq.mp hb
              rcases p with ⟨⟨⟨rp⟩⟩, _⟩; rcases k with ⟨⟨rk⟩⟩
              change compare rp rk = .eq at heq
              simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at heq
              split at heq
              · cases heq
              · split at heq
                · rename_i he; subst he; exact Nat.lt_irrefl _ hltP
                · cases heq
          | gt =>
              have hf : (compare ek k == .eq) = false := by
                rcases k with ⟨⟨r1⟩⟩; rcases ek with ⟨⟨r2⟩⟩
                change compare r1 r2 = .gt at hc
                simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at hc
                split at hc
                · cases hc
                · split at hc
                  · cases hc
                  · rename_i h1 h2
                    have hlt : r2.toNat < r1.toNat := by
                      have hne : r1.toNat ≠ r2.toNat := fun h =>
                        h2 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
                      omega
                    change (compare r2 r1 == .eq) = false
                    simp [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt, hlt]
              dsimp only [List.find?]
              rw [hf]
              exact ih hpw.2
    exact go m.entries hs
  rw [hnone]

theorem specMap_get_remove_ne {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) {k k' : LocalName} (hne : k' ≠ k) :
    (m.remove k).2.get k' = m.get k' := by
  unfold LocalKeysSorted at hs
  unfold SpecMap.remove SpecMap.get
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      (SpecMap.removeSorted k xs).2.find? (fun (ek, _) => compare ek k' == .eq) =
        xs.find? (fun (ek, _) => compare ek k' == .eq) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro hpw
        rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        dsimp only [SpecMap.removeSorted]
        cases hc : compare k ek with
        | lt => rfl
        | eq =>
            have heqK : k = ek := by
              rcases k with ⟨⟨r1⟩⟩; rcases ek with ⟨⟨r2⟩⟩
              change compare r1 r2 = .eq at hc
              simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at hc
              split at hc
              · cases hc
              · split at hc
                · rename_i he; subst he; rfl
                · cases hc
            subst heqK
            have hf : (compare k k' == .eq) = false := by
              apply Bool.eq_false_iff.mpr; intro hb
              have heq := beq_iff_eq.mp hb
              rcases k with ⟨⟨r1⟩⟩; rcases k' with ⟨⟨r2⟩⟩
              change compare r1 r2 = .eq at heq
              simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt] at heq
              split at heq
              · cases heq
              · split at heq
                · rename_i he; subst he; exact hne rfl
                · cases heq
            dsimp only [List.find?]
            rw [hf]
        | gt =>
            dsimp only [List.find?]
            cases compare ek k' == .eq with
            | true => rfl
            | false => exact ih hpw.2
  dsimp only
  rw [go m.entries hs]

/-- Scalar-local function well-formedness condition for the bidirectional
`BasicMem X86_64` (`FuncWp`) ↔ `RegFrameState` (`RegFuncWp`) simulation. -/
@[expose] def PureLocalScalarFn (pf : ParsedFn) : Prop :=
  CoreFnOk pf ∧
  pf.localEntries.length < 1024 ∧
  pf.fn.args.Nodup ∧
  pf.fn.ret ∉ pf.fn.args ∧
  (∀ nm ty, pf.fn.locals.get nm = some ty → ScalarRoundTrip ty)

end

end LeanQbe.T.Frontend.MiniRustSpec
