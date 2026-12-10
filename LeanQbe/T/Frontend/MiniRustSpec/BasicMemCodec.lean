/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSound

/-!
# `Upstream` `BasicMem` Scalar Codec & Memory Primitives (`MiniRustSpec.BasicMemCodec`)

Foundational lemmas directly over the verbatim AeneasBelt `Upstream` (`Specr` + `MiniRust`)
`Ty.encode`, `Ty.decode`, and `Memory` (`BasicMem X86_64`) operations (`<= std3`, `0` sorry):
- **`ScalarRoundTrip`**: uniform byte round-trip, `GlobalEnv.checkValue` / `checkValueDerefLang`
  totality, `initLocalVal` uninit-byte decoding, and `Ty.beq` exactness for `u64`, `u8`, `bool`,
  and zero-sized `MiniRust.unitTy`.
- **`basicMem_slotAddr_valid_disjoint`**: out-of-order fixed-slot witness for `BasicMemory.allocate`
  (covering both positive-sized and zero-sized `unitTy` stack allocations!).
- **`basicMem_memLoad_at_slot`, `basicMem_memStore_at_slot`, `basicMem_memDealloc_at_slot`**:
  uniform reductions for `Memory.load`, `Memory.store`, and `Memory.deallocate` on `BasicMem X86_64`
  across both `sz.raw > 0` and `sz.raw = 0`.
- **`specMap_remove_fst_eq_get`, `specMap_get_remove_self`, `specMap_get_remove_ne`** and
  **`PureLocalScalarFn`**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust
open LeanQbe.T (Tup)

public section

/-! ## 1. `Ty.encode` / `Ty.decode` Round-Trips (`u64`, `u8`, `bool`, `unitTy`) -/

private theorem bind_liftM_option_ret {α β : Type} (x : α)
    (f : Option α → ITree PanicSig (Option β)) :
    ITree.bind (liftM (m := ITree PanicSig) (n := OptionT (ITree PanicSig))
      (ITree.ret x)).run f = f (some x) := rfl

private theorem mapM_data_init {Prov : Type} :
    ∀ (xs : List UInt8),
      (xs.map fun b => AbstractByte.Init (Prov := Prov) b none).mapM AbstractByte.data = some xs
  | [] => rfl
  | _ :: tl => by
      rw [List.map_cons, List.mapM_cons]
      change Option.bind (some _) (fun a => Option.bind ((tl.map _).mapM AbstractByte.data)
        (fun as => some (a :: as))) = _
      rw [mapM_data_init tl]; rfl

/-- Exact little-endian `Ty.encode` / `Ty.decode` round-trip for `u64IntTy` on `X86_64`. -/
theorem decode_encode_u64 {x : Int} (hrep : u64IntTy.canRepresent x = true) :
    ∃ bs,
      Ty.encode X86_64 (Prov := BasicProv) (.Int u64IntTy) (.Int x) = .ret bs ∧
      bs.length = 8 ∧
      (Ty.decode X86_64 (Prov := BasicProv) (.Int u64IntTy) bs).run = .ret (some (.Int x)) := by
  have hbounds := intToBitVec_toNat_unsigned u64IntTy x rfl hrep
  have hx_lo : 0 ≤ x := hbounds.1
  have hx_hi : x < 2 ^ 64 := by
    have := hbounds.2.1
    simp only [Size.fromBytesConst] at this
    omega
  have hnot_neg : ¬ (x < 0) := by omega
  have hinb : SpecInt.inBounds x u64IntTy.signed u64IntTy.size = true := hrep
  have hend : Target.endianness X86_64 = .LittleEndian := rfl
  have hencBytes : ((Target.endianness X86_64).encode u64IntTy.signed u64IntTy.size x) =
      some ((List.map (fun j => UInt8.ofNat ((SpecInt.shrNat x (j * 8)).emod 256).toNat)
        (List.range 8).reverse).reverse) := by
    rw [hend]
    unfold Endianness.encode
    simp only [hinb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_neg]
    rfl
  let rawBs := (List.map (fun j => UInt8.ofNat ((SpecInt.shrNat x (j * 8)).emod 256).toNat)
    (List.range 8).reverse).reverse
  let bs : List (AbstractByte BasicProv) := rawBs.map (fun b => .Init b none)
  have henc : Ty.encode X86_64 (Prov := BasicProv) (.Int u64IntTy) (.Int x) = .ret bs := by
    rw [Ty.encode.eq_def]
    dsimp only
    unfold encodeIntBytes Option.unwrapM
    rw [hencBytes]
    rfl
  have hbsLen : bs.length = 8 := by
    simp [bs, rawBs]
  refine ⟨bs, henc, hbsLen, ?_⟩
  rw [Ty.decode.eq_def]
  dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure, OptionT.pure]
  unfold decodeIntBytes liftOpt
  have hlenNe : (SpecList.len bs != u64IntTy.size.bytes) = false := by
    unfold SpecList.len Size.bytes
    rw [hbsLen]; rfl
  rw [hlenNe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hmap : bs.mapM AbstractByte.data = some rawBs := mapM_data_init rawBs
  rw [hmap]
  have hdec : (Target.endianness X86_64).decode u64IntTy.signed rawBs = .ret x := by
    rw [hend]
    unfold Endianness.decode rawBs
    rw [List.reverse_reverse]
    have hr8 : (List.range 8).reverse = [7, 6, 5, 4, 3, 2, 1, 0] := rfl
    rw [hr8]
    dsimp only [List.map, List.head?, List.tail, Option.unwrapM,
      ITree.bind, Pure.pure, ITree.pure, Bind.bind, List.foldl]
    congr 1
    have hbyte : ∀ k : Nat,
        Int.ofNat (UInt8.ofNat ((SpecInt.shrNat x k).emod 256).toNat).toNat =
          (x / (2 ^ k : Int)) % 256 := by
      intro k
      unfold SpecInt.shrNat
      have hpos : (0 : Int) < Int.ofNat (2 ^ k) := by
        have := Nat.two_pow_pos k; simp only [Int.ofNat_eq_natCast]; omega
      have hlo : 0 ≤ (Int.fdiv x (2 ^ k)).emod 256 := Int.emod_nonneg _ (by decide)
      have hhi : (Int.fdiv x (2 ^ k)).emod 256 < 256 := Int.emod_lt_of_pos _ (by decide)
      have hu8 : (UInt8.ofNat ((Int.fdiv x (2 ^ k)).emod 256).toNat).toNat =
          ((Int.fdiv x (2 ^ k)).emod 256).toNat % 256 := BitVec.toNat_ofNat _ 8
      rw [hu8, Nat.mod_eq_of_lt (by omega), Int.ofNat_eq_natCast, Int.toNat_of_nonneg hlo]
      have hp : (0 : Int) < (2 ^ k : Int) := by simpa [Int.ofNat_eq_natCast] using hpos
      rw [Int.fdiv_eq_ediv_of_nonneg x (Int.le_of_lt hp)]; rfl
    simp only [hbyte 56, hbyte 48, hbyte 40, hbyte 32, hbyte 24, hbyte 16, hbyte 8, hbyte 0]
    omega
  dsimp only [Bind.bind, OptionT.bind, OptionT.mk, Pure.pure, OptionT.pure,
    ITree.bind, ITree.pure]
  rw [hdec]
  change ITree.bind (liftM (m := ITree PanicSig) (n := OptionT (ITree PanicSig))
    (ITree.ret x)).run _ = _
  rw [bind_liftM_option_ret]

/-- Exact `Ty.encode` / `Ty.decode` round-trip for `u8IntTy` on `X86_64`. -/
theorem decode_encode_u8 {x : Int} (hrep : u8IntTy.canRepresent x = true) :
    ∃ bs,
      MiniRust.Ty.encode X86_64 (Prov := BasicProv) (.Int u8IntTy) (.Int x) = .ret bs ∧
      bs.length = 1 ∧
      (MiniRust.Ty.decode X86_64 (Prov := BasicProv) (.Int u8IntTy) bs).run =
        .ret (some (.Int x)) := by
  have hbounds := intToBitVec_toNat_unsigned u8IntTy x rfl hrep
  have hx_lo : 0 ≤ x := hbounds.1
  have hx_hi : x < 256 := by
    have := hbounds.2.1
    simp only [Size.fromBytesConst] at this
    omega
  have hnot_neg : ¬ (x < 0) := by omega
  have hinb : SpecInt.inBounds x u8IntTy.signed u8IntTy.size = true := hrep
  have hend : Target.endianness X86_64 = .LittleEndian := rfl
  let b0 : UInt8 := UInt8.ofNat x.toNat
  let bs : List (AbstractByte BasicProv) := [.Init b0 none]
  have hb0_val : (UInt8.ofNat ((SpecInt.shrNat x 0).emod 256).toNat) = b0 := by
    unfold SpecInt.shrNat b0
    have hpow : (2 : Int) ^ (0 : Nat) = 1 := rfl
    have hf : Int.fdiv x 1 = x := by
      rw [Int.fdiv_eq_ediv_of_nonneg x (by decide)]; omega
    rw [hpow, hf]
    have hmod : x.emod 256 = x := Int.emod_eq_of_lt hx_lo hx_hi
    rw [hmod]
  have hencBytes : ((Target.endianness X86_64).encode u8IntTy.signed u8IntTy.size x) =
      some [b0] := by
    rw [hend]
    unfold Endianness.encode
    simp only [hinb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_neg]
    have hr1 : (List.range u8IntTy.size.raw).reverse = [0] := rfl
    rw [hr1]
    dsimp only [List.map, List.reverse, List.reverseAux, Nat.zero_mul]
    rw [hb0_val]
  have henc : MiniRust.Ty.encode X86_64 (Prov := BasicProv) (.Int u8IntTy) (.Int x) = .ret bs := by
    rw [MiniRust.Ty.encode.eq_def]
    dsimp only
    unfold encodeIntBytes Option.unwrapM
    rw [hencBytes]
    rfl
  refine ⟨bs, henc, rfl, ?_⟩
  rw [MiniRust.Ty.decode.eq_def]
  dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure, OptionT.pure]
  unfold decodeIntBytes liftOpt
  have hlenNe : (SpecList.len bs != u8IntTy.size.bytes) = false := rfl
  rw [hlenNe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hmap : bs.mapM AbstractByte.data = some [b0] := rfl
  rw [hmap]
  have hdec : (Target.endianness X86_64).decode u8IntTy.signed [b0] = .ret x := by
    rw [hend]
    unfold Endianness.decode
    dsimp only [List.reverse, List.reverseAux, List.head?, List.tail, Option.unwrapM,
      ITree.bind, Pure.pure, ITree.pure, Bind.bind, List.foldl]
    congr 1
    have hu8 : b0.toNat = x.toNat % 256 := BitVec.toNat_ofNat _ 8
    rw [hu8, Nat.mod_eq_of_lt (by omega), Int.ofNat_eq_natCast, Int.toNat_of_nonneg hx_lo]
  dsimp only [Bind.bind, OptionT.bind, OptionT.mk, Pure.pure, OptionT.pure,
    ITree.bind, ITree.pure]
  rw [hdec]
  change ITree.bind (liftM (m := ITree PanicSig) (n := OptionT (ITree PanicSig))
    (ITree.ret x)).run _ = _
  rw [bind_liftM_option_ret]

/-- Validity of a `Value BasicProv` at a supported scalar local `Ty`. -/
@[expose] def ScalarValOk : Ty → Value BasicProv → Prop
  | .Int it, .Int x => it.canRepresent x = true
  | .Bool, .Bool _ => True
  | .Tuple [] head none, .Tuple [] => head = ⟨Size.ZERO, Align.ONE, none⟩
  | _, _ => False

/-- Specification for a supported scalar local type (`u64`, `u8`, `bool`, or `unitTy`)
on `Upstream` `BasicMem X86_64`. -/
@[expose] def ScalarRoundTrip (ty : Ty) : Prop :=
  (ty = .Int u64IntTy ∨ ty = .Int u8IntTy ∨ ty = .Bool ∨ ty = MiniRust.unitTy) ∧
  ∃ sz al,
    ty.layout? X86_64 = some (.Sized sz al) ∧
    ty.layout X86_64 = .ret (.Sized sz al) ∧
    sz.raw ≤ 8 ∧ al.log2 ≤ 3 ∧
    Target.validSize X86_64 sz = true ∧
    (∀ t', (ty == t') = true ↔ t' = ty) ∧
    (∀ v, ScalarValOk ty v →
      ∃ bs, Ty.encode X86_64 (Prov := BasicProv) ty v = .ret bs ∧
        bs.length = sz.raw ∧
        (Ty.decode X86_64 (Prov := BasicProv) ty bs).run = .ret (some v)) ∧
    (∀ bs, bs.length = sz.raw →
      ∃ optV, (Ty.decode X86_64 (Prov := BasicProv) ty bs).run = .ret optV ∧
        ∀ v, optV = some v → ScalarValOk ty v) ∧
    (Ty.decode X86_64 (Prov := BasicProv) ty (List.replicate sz.raw .Uninit)).run =
      .ret (initLocalVal ty)

private theorem ty_beq_int_iff (it : IntType) (t' : Ty) :
    (MiniRust.Ty.Int it == t') = true ↔ t' = MiniRust.Ty.Int it := by
  show MiniRust.Ty.beq (.Int it) t' = true ↔ t' = .Int it
  cases t' with
  | Int it' =>
      unfold MiniRust.Ty.beq
      rcases it with ⟨sg, ⟨sz⟩⟩
      rcases it' with ⟨sg', ⟨sz'⟩⟩
      change ((sg == sg') && (sz == sz')) = true ↔
        MiniRust.Ty.Int ⟨sg', ⟨sz'⟩⟩ = MiniRust.Ty.Int ⟨sg, ⟨sz⟩⟩
      constructor
      · intro h
        rw [Bool.and_eq_true] at h
        have h1 : sg' = sg := by cases sg <;> cases sg' <;> first | rfl | cases h.1
        have h2 : sz' = sz := (beq_iff_eq.mp h.2).symm
        subst h1 h2; rfl
      · intro h
        injection h with hi; cases hi
        have hs : (sg == sg) = true := by cases sg <;> rfl
        have hsz : (sz == sz) = true := beq_iff_eq.mpr rfl
        rw [hs, hsz]; rfl
  | _ =>
      unfold MiniRust.Ty.beq
      exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)

private theorem endianness_decode_unsigned_bounds :
    ∀ (tl : List UInt8) (acc : Int) (k : Nat),
      0 ≤ acc → acc < 2 ^ (k * 8) →
      0 ≤ tl.foldl (fun a (b : UInt8) => a * 256 + Int.ofNat b.toNat) acc ∧
      tl.foldl (fun a (b : UInt8) => a * 256 + Int.ofNat b.toNat) acc <
        2 ^ ((k + tl.length) * 8)
  | [], acc, k, hlo, hhi => by simp [hlo, hhi]
  | b :: rest, acc, k, hlo, hhi => by
      dsimp only [List.foldl, List.length_cons]
      have hb : b.toNat < 256 := b.toBitVec.isLt
      have hacc1_lo : 0 ≤ acc * 256 + Int.ofNat b.toNat := by
        simp only [Int.ofNat_eq_natCast]; omega
      have hpow : (2 : Int) ^ ((k + 1) * 8) = (2 : Int) ^ (k * 8) * 256 := by
        have hk : (k + 1) * 8 = k * 8 + 8 := by omega
        rw [hk, Int.pow_add]; rfl
      have hacc1_hi : acc * 256 + Int.ofNat b.toNat < 2 ^ ((k + 1) * 8) := by
        have h2 : (2 ^ ((k + 1) * 8) : Nat) = 2 ^ (k * 8) * 256 := by
          have hk : (k + 1) * 8 = k * 8 + 8 := by omega
          rw [hk, Nat.pow_add]
        simp only [Int.ofNat_eq_natCast] at *
        omega
      have ih := endianness_decode_unsigned_bounds rest
        (acc * 256 + Int.ofNat b.toNat) (k + 1) hacc1_lo hacc1_hi
      have hlenEq : (k + 1 + rest.length) * 8 = (k + (rest.length + 1)) * 8 := by omega
      rw [hlenEq] at ih
      exact ih

private theorem decode_uint_total (it : IntType)
    (hs : it.signed = .Unsigned)
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    (bs : List (AbstractByte BasicProv)) (hlen : bs.length = it.size.raw) :
    ∃ optV, (MiniRust.Ty.decode X86_64 (Prov := BasicProv) (.Int it) bs).run = .ret optV ∧
      ∀ v, optV = some v → ScalarValOk (.Int it) v := by
  have hszPos : 0 < it.size.raw := by rcases hsz with h | h | h | h <;> omega
  rw [MiniRust.Ty.decode.eq_def]
  dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure, OptionT.pure]
  unfold decodeIntBytes liftOpt
  have hlenNe : (SpecList.len bs != it.size.bytes) = false := by
    unfold SpecList.len Size.bytes
    rw [hlen]; exact bne_self_eq_false _
  rw [hlenNe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hmap : bs.mapM AbstractByte.data with
  | none =>
      exact ⟨none, rfl, fun _ h => nomatch h⟩
  | some rawBs =>
      have hrawLen : rawBs.length = bs.length := by
        have go : ∀ (xs : List (AbstractByte BasicProv)) (ys : List UInt8),
            xs.mapM AbstractByte.data = some ys → ys.length = xs.length := by
          intro xs
          induction xs with
          | nil => intro ys h; simp [Pure.pure] at h; subst h; rfl
          | cons hd tl ih =>
              intro ys h
              rw [List.mapM_cons] at h
              cases hb : hd.data <;> rw [hb] at h
              · cases h
              · cases htl : tl.mapM AbstractByte.data <;> rw [htl] at h
                · cases h
                · simp [Pure.pure] at h; subst h; simp [ih _ htl]
        exact go bs rawBs hmap
      cases hrev : rawBs.reverse with
      | nil =>
          have : rawBs = [] := List.reverse_eq_nil_iff.mp hrev
          subst this; simp at hrawLen; omega
      | cons first rest =>
          have hend : Target.endianness X86_64 = .LittleEndian := rfl
          let x := rest.foldl (fun acc b => acc * 256 + Int.ofNat b.toNat) (Int.ofNat first.toNat)
          have hx : (Target.endianness X86_64).decode it.signed rawBs = .ret x := by
            rw [hend, hs]; unfold Endianness.decode
            rw [hrev]
            rfl
          dsimp only [Bind.bind, OptionT.bind, OptionT.mk, Pure.pure, OptionT.pure,
            ITree.bind, ITree.pure]
          rw [hx]
          change ∃ optV,
            ITree.bind (liftM (m := ITree PanicSig) (n := OptionT (ITree PanicSig))
              (ITree.ret x)).run _ = .ret optV ∧ _
          rw [bind_liftM_option_ret]
          refine ⟨some (.Int x), rfl, fun v hv => ?_⟩
          cases hv
          have hfirst : first.toNat < 2 ^ (1 * 8) := first.toBitVec.isLt
          have hbnd := endianness_decode_unsigned_bounds rest (Int.ofNat first.toNat) 1
            (Int.natCast_nonneg _) (by simp only [Int.ofNat_eq_natCast]; omega)
          have hlenRest : 1 + rest.length = it.size.raw := by
            have := congrArg List.length hrev
            simp [hrawLen, hlen] at this
            omega
          rw [hlenRest] at hbnd
          have htoNat : Int.ofNat x.toNat = x := by
            rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg hbnd.1]
          rw [← htoNat]
          refine canRepresent_ofNat_unsigned it hs hsz ?_
          have : (x.toNat : Int) < (2 ^ (it.size.raw * 8) : Nat) := by
            rw [Int.toNat_of_nonneg hbnd.1]; simpa using hbnd.2
          omega

theorem scalarRoundTrip_u64 : ScalarRoundTrip (.Int u64IntTy) := by
  refine ⟨Or.inl rfl, Size.mk 8, Align.mk 3, rfl, rfl,
    by decide, by decide, rfl, ty_beq_int_iff u64IntTy, ?_, ?_, ?_⟩
  · intro v hv
    cases v with
    | Int x => exact decode_encode_u64 hv
    | _ => exact False.elim hv
  · intro bs hlen
    exact decode_uint_total u64IntTy rfl validSize8 bs hlen
  · rw [MiniRust.Ty.decode.eq_def]
    dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure, OptionT.pure]
    unfold decodeIntBytes liftOpt initLocalVal
    have hneU : ((MiniRust.Ty.Int u64IntTy == MiniRust.unitTy) = false) := by
      show MiniRust.Ty.beq (.Int u64IntTy) MiniRust.unitTy = false
      unfold MiniRust.unitTy MiniRust.Ty.beq; rfl
    rw [hneU]
    rfl

theorem scalarRoundTrip_u8 : ScalarRoundTrip (.Int u8IntTy) := by
  refine ⟨Or.inr (Or.inl rfl), Size.mk 1, Align.mk 0, rfl, rfl,
    by decide, by decide, rfl, ty_beq_int_iff u8IntTy, ?_, ?_, ?_⟩
  · intro v hv
    cases v with
    | Int x => exact decode_encode_u8 hv
    | _ => exact False.elim hv
  · intro bs hlen
    exact decode_uint_total u8IntTy rfl validSize1 bs hlen
  · rw [MiniRust.Ty.decode.eq_def]
    dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure, OptionT.pure]
    unfold decodeIntBytes liftOpt initLocalVal
    have hneU : ((MiniRust.Ty.Int u8IntTy == MiniRust.unitTy) = false) := by
      show MiniRust.Ty.beq (.Int u8IntTy) MiniRust.unitTy = false
      unfold MiniRust.unitTy MiniRust.Ty.beq; rfl
    rw [hneU]
    rfl

theorem scalarRoundTrip_bool : ScalarRoundTrip .Bool := by
  refine ⟨Or.inr (Or.inr (Or.inl rfl)), Size.mk 1, Align.mk 0, rfl, rfl,
    by decide, by decide, rfl, ?_, ?_, ?_, ?_⟩
  · intro t'
    show MiniRust.Ty.beq .Bool t' = true ↔ t' = .Bool
    cases t' with
    | Bool => unfold MiniRust.Ty.beq; exact Iff.intro (fun _ => rfl) (fun _ => rfl)
    | _ => unfold MiniRust.Ty.beq; exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  · intro v hv
    cases v with
    | Bool b =>
        refine ⟨[.Init (if b then 1 else 0) none], ?_, rfl, ?_⟩
        · rw [MiniRust.Ty.encode.eq_def]; rfl
        · rw [MiniRust.Ty.decode.eq_def]; cases b <;> rfl
    | _ => exact False.elim hv
  · intro bs hlen
    rcases bs with _ | ⟨b0, _ | _⟩
    · cases hlen
    · rw [MiniRust.Ty.decode.eq_def]
      have hlen1 : (SpecList.len [b0] != 1) = false := rfl
      dsimp only [OptionT.run]
      rw [hlen1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases b0 with
      | Uninit => exact ⟨none, rfl, fun _ h => nomatch h⟩
      | Init byte frag =>
          by_cases h0 : byte = 0
          · subst h0
            exact ⟨some (.Bool false), rfl, fun v hv => by cases hv; trivial⟩
          · by_cases h1 : byte = 1
            · subst h1
              exact ⟨some (.Bool true), rfl, fun v hv => by cases hv; trivial⟩
            · refine ⟨none, ?_, fun _ h => nomatch h⟩
              have hidx0 : SpecList.indexAtM [AbstractByte.Init byte frag] 0 =
                  ITree.ret (AbstractByte.Init byte frag) := rfl
              dsimp only [Bind.bind, OptionT.bind, OptionT.mk, OptionT.fail, Pure.pure,
                OptionT.pure]
              rw [hidx0]
              change ITree.bind (liftM (m := ITree PanicSig) (n := OptionT (ITree PanicSig))
                (ITree.ret (AbstractByte.Init byte frag))).run _ = _
              rw [bind_liftM_option_ret]
              dsimp only
              split
              · rename_i hc; injection hc with he _; exact False.elim (h0 he)
              · rename_i hc1; injection hc1 with he _; exact False.elim (h1 he)
              · rfl
    · cases hlen
  · rw [MiniRust.Ty.decode.eq_def]
    unfold initLocalVal
    have hneU : ((MiniRust.Ty.Bool == MiniRust.unitTy) = false) := by
      show MiniRust.Ty.beq .Bool MiniRust.unitTy = false
      unfold MiniRust.unitTy MiniRust.Ty.beq; rfl
    rw [hneU]
    rfl

theorem scalarRoundTrip_unit : ScalarRoundTrip MiniRust.unitTy := by
  refine ⟨Or.inr (Or.inr (Or.inr rfl)), Size.ZERO, Align.ONE, rfl, rfl,
    by decide, by decide, rfl, ?_, ?_, ?_, ?_⟩
  · intro t'
    show MiniRust.Ty.beq MiniRust.unitTy t' = true ↔ t' = MiniRust.unitTy
    unfold MiniRust.unitTy
    cases t' with
    | Tuple fs hd uf =>
        unfold MiniRust.Ty.beq
        cases fs with
        | cons _ _ =>
            unfold MiniRust.Ty.beqFields
            exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
        | nil =>
            unfold MiniRust.Ty.beqFields
            cases uf with
            | some _ =>
                unfold MiniRust.Ty.beqOpt
                simp only [Bool.true_and, Bool.and_false]
                exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
            | none =>
                unfold MiniRust.Ty.beqOpt
                simp only [Bool.true_and, Bool.and_true]
                rcases hd with ⟨⟨sz⟩, ⟨al⟩, pa⟩
                have hhdBeq :
                    (({ «end» := Size.ZERO, align := Align.ONE, packed_align := none } :
                      TupleHeadLayout) == ⟨⟨sz⟩, ⟨al⟩, pa⟩) =
                      ((0 == sz && 0 == al) && pa.isNone) := by
                  cases pa <;> rfl
                rw [hhdBeq]
                cases pa with
                | some _ =>
                    simp only [Option.isNone_some, Bool.and_false]
                    exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
                | none =>
                    simp only [Option.isNone_none, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
                    constructor
                    · rintro ⟨h1, h2⟩; subst h1 h2; rfl
                    · intro h
                      injection h with _ hhd _
                      injection hhd with hs ha
                      injection hs with hs'
                      injection ha with ha'
                      exact ⟨hs'.symm, ha'.symm⟩
    | _ =>
        unfold MiniRust.Ty.beq
        exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  · intro v hv
    unfold MiniRust.unitTy ScalarValOk at hv
    cases v with
    | Tuple vs =>
        cases vs with
        | nil =>
            refine ⟨[], ?_, rfl, ?_⟩
            · unfold MiniRust.unitTy
              rw [MiniRust.Ty.encode.eq_def]
              dsimp only
              rw [MiniRust.Ty.encodeTupleFields.eq_def]; rfl
            · unfold MiniRust.unitTy
              rw [MiniRust.Ty.decode.eq_def]
              dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure,
                OptionT.pure]
              rw [MiniRust.Ty.decodeTupleFields.eq_def]; rfl
        | cons _ _ => exact False.elim hv
    | _ => exact False.elim hv
  · intro bs hlen
    cases bs with
    | nil =>
        refine ⟨some MiniRust.unitValue, ?_, fun v hv => ?_⟩
        · unfold MiniRust.unitTy MiniRust.unitValue
          rw [MiniRust.Ty.decode.eq_def]
          dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure,
            OptionT.pure]
          rw [MiniRust.Ty.decodeTupleFields.eq_def]; rfl
        · cases hv; rfl
    | cons _ _ => cases hlen
  · unfold initLocalVal
    have heqU : (MiniRust.unitTy == MiniRust.unitTy) = true := by
      show MiniRust.Ty.beq MiniRust.unitTy MiniRust.unitTy = true
      unfold MiniRust.unitTy MiniRust.Ty.beq MiniRust.Ty.beqFields MiniRust.Ty.beqOpt; rfl
    rw [heqU]
    unfold MiniRust.unitTy MiniRust.unitValue
    rw [MiniRust.Ty.decode.eq_def]
    dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure, OptionT.pure]
    rw [MiniRust.Ty.decodeTupleFields.eq_def]; rfl

/-- `GlobalEnv.checkValue` and `GlobalEnv.checkValueDerefLang` succeed purely (`0` memory events)
for every `ScalarRoundTrip` type and `ScalarValOk` value. -/
theorem checkValue_of_scalarValOk (env : GlobalEnv (BasicMem X86_64))
    {ty : Ty} {v : Value BasicProv}
    (hrt : ScalarRoundTrip ty) (hv : ScalarValOk ty v) :
    (env.checkValue v ty).run = .ret (.ok ()) ∧
    (ResultPanicM.isOk (env.checkValue v ty)) = .ret true ∧
    (env.checkValueDerefLang v ty).run = .ret (.ok ()) := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · cases v with
    | Int x =>
        have hrep : u64IntTy.canRepresent x = true := hv
        have hc : (env.checkValue (.Int x) (.Int u64IntTy)).run = .ret (.ok ()) := by
          rw [GlobalEnv.checkValue.eq_def]; dsimp only [ensureElseUb]
          rw [hrep]; rfl
        have hd : (env.checkValueDerefLang (.Int x) (.Int u64IntTy)).run = .ret (.ok ()) := by
          rw [GlobalEnv.checkValueDerefLang.eq_def]; rfl
        refine ⟨hc, ?_, hd⟩
        unfold ResultPanicM.isOk ResultM.isOk; rw [hc]; rfl
    | _ => exact False.elim hv
  · cases v with
    | Int x =>
        have hrep : u8IntTy.canRepresent x = true := hv
        have hc : (env.checkValue (.Int x) (.Int u8IntTy)).run = .ret (.ok ()) := by
          rw [GlobalEnv.checkValue.eq_def]; dsimp only [ensureElseUb]
          rw [hrep]; rfl
        have hd : (env.checkValueDerefLang (.Int x) (.Int u8IntTy)).run = .ret (.ok ()) := by
          rw [GlobalEnv.checkValueDerefLang.eq_def]; rfl
        refine ⟨hc, ?_, hd⟩
        unfold ResultPanicM.isOk ResultM.isOk; rw [hc]; rfl
    | _ => exact False.elim hv
  · cases v with
    | Bool b =>
        have hc : (env.checkValue (.Bool b) .Bool).run = .ret (.ok ()) := by
          rw [GlobalEnv.checkValue.eq_def]; rfl
        have hd : (env.checkValueDerefLang (.Bool b) .Bool).run = .ret (.ok ()) := by
          rw [GlobalEnv.checkValueDerefLang.eq_def]; rfl
        refine ⟨hc, ?_, hd⟩
        unfold ResultPanicM.isOk ResultM.isOk; rw [hc]; rfl
    | _ => exact False.elim hv
  · unfold MiniRust.unitTy ScalarValOk at hv
    cases v with
    | Tuple vs =>
        cases vs with
        | nil =>
            have hc : (env.checkValue (.Tuple []) MiniRust.unitTy).run = .ret (.ok ()) := by
              unfold MiniRust.unitTy
              rw [GlobalEnv.checkValue.eq_def]
              dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
                Pure.pure, ExceptT.pure, MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift,
                ITree.liftPanic, ITree.bind, ITree.pure, assertM, ensureElseUb]
              rw [GlobalEnv.checkTupleFields.eq_def]; rfl
            have hd : (env.checkValueDerefLang (.Tuple []) MiniRust.unitTy).run =
                .ret (.ok ()) := by
              unfold MiniRust.unitTy
              rw [GlobalEnv.checkValueDerefLang.eq_def]
              dsimp only
              rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; rfl
            refine ⟨hc, ?_, hd⟩
            unfold ResultPanicM.isOk ResultM.isOk; rw [hc]; rfl
        | cons _ _ => exact False.elim hv
    | _ => exact False.elim hv

/-- `retagValLang` is a pure no-op (`0` memory events) on `ScalarRoundTrip` values. -/
theorem retagValLang_of_scalarValOk (th : Thread (BasicMem X86_64))
    (env : GlobalEnv (BasicMem X86_64))
    {ty : Ty} {v : Value BasicProv} (fn_entry : Bool)
    (hrt : ScalarRoundTrip ty) (hv : ScalarValOk ty v) :
    (th.retagValLang env v ty fn_entry).run = .ret (.ok (v, th)) := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · cases v with
    | Int _ => rw [Thread.retagValLang.eq_def]; rfl
    | _ => exact False.elim hv
  · cases v with
    | Int _ => rw [Thread.retagValLang.eq_def]; rfl
    | _ => exact False.elim hv
  · cases v with
    | Bool _ => rw [Thread.retagValLang.eq_def]; rfl
    | _ => exact False.elim hv
  · unfold MiniRust.unitTy ScalarValOk at hv
    cases v with
    | Tuple vs =>
        cases vs with
        | nil =>
            unfold MiniRust.unitTy
            rw [Thread.retagValLang.eq_def]
            dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
              Pure.pure, ExceptT.pure, ITree.bind, ITree.pure]
            rw [Thread.retagTupleFieldsLang.eq_def]; rfl
        | cons _ _ => exact False.elim hv
    | _ => exact False.elim hv

/-! ## 2. Out-of-Order Fixed-Slot `BasicMemory.allocate` Witness -/

/-- `slotAddr extBound idx` satisfies `BasicMemory.allocate`'s `pickInt` predicate whenever
`0 < extBound`, `extBound ≤ 1024`, `idx < 1024`, and every live allocation either lies
below `extBound` or sits at `slotAddr extBound idx'` (`idx' ≠ idx`, `data.length ≤ 8`). -/
theorem basicMem_slotAddr_valid_disjoint {mm : BasicMem X86_64} {extBound : Int} {idx : Nat}
    {sz : Size} {al : Align}
    (hextPos : 0 ≤ extBound) (hextHi : extBound ≤ 1024)
    (hidx : idx < 1024) (hsz : sz.raw ≤ 8) (hal : al.log2 ≤ 3)
    (hlive : ∀ a ∈ mm.allocations, a.live = true →
      (a.addr + Int.ofNat a.data.length ≤ extBound) ∨
      (∃ idx', idx' ≠ idx ∧ a.addr = slotAddr extBound idx' ∧ a.data.length ≤ 8)) :
    let addr := slotAddr extBound idx
    (if addr ≤ 0 then false
     else if !(al.isAligned addr) then false
     else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64)) then false
     else if mm.allocations.any (fun a => a.live && a.overlaps addr sz) then false
     else true) = true := by
  intro addr
  have hgt : extBound < addr := slotAddr_gt extBound idx
  have haddr_pos : ¬ (addr ≤ 0) := by omega
  have hal_ok : al.isAligned addr = true := slotAddr_aligned extBound idx al hal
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
    rcases hlive a ha halive with hbelow | ⟨idx', hne, haddr', hlen'⟩
    · unfold Allocation.overlaps Allocation.size Size.bytes
      have hlt : a.addr + Int.ofNat a.data.length ≤ addr :=
        Int.le_trans hbelow (Int.le_of_lt hgt)
      have hneAddr : a.addr ≠ addr := by
        have hnn : (0 : Int) ≤ Int.ofNat a.data.length := Int.natCast_nonneg _
        have hstrict : a.addr < addr :=
          Int.lt_of_le_of_lt (Int.le_trans (Int.le_add_of_nonneg_right hnn) hbelow) hgt
        exact Int.ne_of_lt hstrict
      have hcond : (decide (a.addr + Int.ofNat a.data.length ≤ addr) ||
          decide (addr + Int.ofNat sz.raw ≤ a.addr)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl hlt
      simp only [hcond, ↓reduceIte, beq_iff_eq]
      exact hneAddr
    · unfold Allocation.overlaps Allocation.size Size.bytes
      rw [haddr']
      have hdisj := slotAddr_disjoint extBound hne
        (szi := Int.ofNat a.data.length) (szj := Int.ofNat sz.raw)
        ⟨Int.natCast_nonneg _, by simp only [Int.ofNat_eq_natCast]; omega⟩
        ⟨Int.natCast_nonneg _, by simp only [Int.ofNat_eq_natCast]; omega⟩
      have hcond : (decide (slotAddr extBound idx' + Int.ofNat a.data.length ≤ addr) ||
          decide (addr + Int.ofNat sz.raw ≤ slotAddr extBound idx')) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hdisj
      simp only [hcond, ↓reduceIte, beq_iff_eq]
      exact slotAddr_ne extBound hne
  simp only [haddr_pos, ↓reduceIte, hal_ok, Bool.not_true, Bool.false_eq_true, hinb, hnoov]

/-! ## 3. Uniform `BasicMem` Slot Load, Store & Deallocate Reductions (`sz.raw ≥ 0`) -/

private theorem specList_indexAtM_ofNat {α : Type} (xs : SpecList α) {k : Nat}
    (hk : k < xs.length) :
    SpecList.indexAtM xs (Int.ofNat k) = ITree.ret (xs[k]'hk) := by
  unfold SpecList.indexAtM assertM Option.unwrapM
  have hnn : decide (Int.ofNat k ≥ 0) = true := decide_eq_true (Int.natCast_nonneg k)
  have htoNat : (Int.ofNat k).toNat = k := rfl
  have hget : xs[k]? = some (xs[k]'hk) := List.getElem?_eq_getElem hk
  simp only [hnn, ↓reduceIte, htoNat, hget]
  rfl

private theorem specList_setM_ofNat {α : Type} (xs : SpecList α) {k : Nat}
    (hk : k < xs.length) (v : α) :
    SpecList.setM xs (Int.ofNat k) v = ITree.ret (xs.set k v) := by
  unfold SpecList.setM SpecList.mutateAtM
  dsimp only [Bind.bind, Pure.pure, ITree.bind, ITree.pure,
    MonadLift.monadLift, MonadLiftT.monadLift, ITree.liftPanic]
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

/-- `BasicMemory.checkPtr` on live slot `k` at offset `0` (`sz.raw > 0`). -/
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

/-- Uniform `Memory.load` reduction on live aligned slot `k` (`sz.raw ≥ 0`, covering ZST `unitTy`
as well as `u64`/`u8`/`bool`). -/
theorem basicMem_memLoad_at_slot {mm : BasicMem X86_64} {k : Nat} {sz : Size} {al : Align}
    (hk : k < mm.allocations.length)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (Memory.load mm ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ sz al).run =
      .ret (.ok ((mm.allocations[k]'hk).data, mm)) := by
  show (mm.load ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ sz al
    (fun () () _ => pure ())).run = _
  unfold BasicMemory.load
  rw [hal]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hsz0 : sz.raw = 0
  · have hszZ : sz.isZero = true := by unfold Size.isZero; simp [hsz0]
    have hchk : (mm.checkPtr ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ sz).run =
        .ret (.ok none) := by
      unfold BasicMemory.checkPtr; rw [hszZ]; rfl
    change ITree.bind (mm.checkPtr _ sz).run _ = _
    rw [hchk]
    dsimp only [ITree.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
    have hnil : (mm.allocations[k]'hk).data = [] :=
      List.eq_nil_of_length_eq_zero (hlen.trans hsz0)
    rw [hnil]; rfl
  · have hszPos : 0 < sz.raw := Nat.pos_of_ne_zero hsz0
    change ITree.bind (mm.checkPtr _ sz).run _ = _
    rw [basicMem_checkPtr_at_slot hk hszPos hlive hlen]
    dsimp only [ITree.bind, ExceptT.bindCont]
    change ITree.bind
      (liftM (m := ITree PanicSig) (n := ResultPanicM)
        (SpecList.indexAtM mm.allocations (Int.ofNat k))).run _ = _
    rw [specList_indexAtM_ofNat mm.allocations hk, bind_liftM_ret]
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Pure.pure, ExceptT.pure,
      ITree.bind, ITree.pure, ExceptT.bindCont]
    have hoff : Size.ZERO.bytes = 0 := rfl
    change ITree.bind
      (liftM (m := ITree PanicSig) (n := ResultPanicM)
        (SpecList.subsliceWithLengthM (mm.allocations[k]'hk).data Size.ZERO.bytes sz.bytes)).run
      _ = _
    rw [hoff, specList_subslice_full (mm.allocations[k]'hk).data hlen, bind_liftM_ret]
    change ITree.bind
      (liftM (m := ITree PanicSig) (n := ResultPanicM)
        (SpecList.setM mm.allocations (Int.ofNat k) (mm.allocations[k]'hk))).run _ = _
    rw [specList_setM_ofNat mm.allocations hk, bind_liftM_ret]
    dsimp only [Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
    rw [List.set_getElem_self]

/-- Uniform `Memory.store` reduction on live aligned slot `k` (`sz.raw ≥ 0`, covering ZST `unitTy`
as well as `u64`/`u8`/`bool`). -/
theorem basicMem_memStore_at_slot {mm : BasicMem X86_64} {k : Nat}
    {sz : Size} {al : Align} {bs : List (AbstractByte BasicProv)}
    (hk : k < mm.allocations.length)
    (hbsLen : bs.length = sz.raw)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (Memory.store mm ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ bs al).run =
      .ret (.ok ⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩) := by
  show (mm.store ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ bs al
    (fun () () _ => pure ())).run = _
  unfold BasicMemory.store
  rw [hal]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hfrom : (Size.fromBytes (SpecList.len bs)).unwrapM
      "BasicMemory.store: negative bytes length" = .ret ⟨bs.length⟩ := by
    have hfs : Size.fromBytes (SpecList.len bs) = some ⟨bs.length⟩ := by
      unfold Size.fromBytes SpecList.len
      have hnot : ¬ (Int.ofNat bs.length < 0) := by
        simp only [Int.ofNat_eq_natCast]; omega
      simp only [hnot, ↓reduceIte]; rfl
    rw [hfs]; rfl
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  change ITree.bind
    (liftM (m := ITree PanicSig) (n := ResultPanicM)
      ((Size.fromBytes (SpecList.len bs)).unwrapM
        "BasicMemory.store: negative bytes length")).run _ = _
  rw [hfrom, bind_liftM_ret]
  by_cases hsz0 : sz.raw = 0
  · have hbsZ : (Size.mk bs.length).isZero = true := by
      unfold Size.isZero; simp [hbsLen, hsz0]
    have hchk : (mm.checkPtr ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
        ⟨bs.length⟩).run = .ret (.ok none) := by
      unfold BasicMemory.checkPtr; rw [hbsZ]; rfl
    change ITree.bind (mm.checkPtr _ ⟨bs.length⟩).run _ = _
    rw [hchk]
    dsimp only [ITree.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
    have hbsNil : bs = [] := List.eq_nil_of_length_eq_zero (hbsLen.trans hsz0)
    have hdataNil : (mm.allocations[k]'hk).data = [] :=
      List.eq_nil_of_length_eq_zero (hlen.trans hsz0)
    have hsame : { (mm.allocations[k]'hk) with data := bs } = (mm.allocations[k]'hk) := by
      cases ha : mm.allocations[k]'hk
      simp [hbsNil, ← hdataNil, ha]
    rw [hsame, List.set_getElem_self]
    cases mm; rfl
  · have hszPos : 0 < (Size.mk bs.length).raw := by dsimp only; omega
    have hlenBs : (mm.allocations[k]'hk).data.length = (Size.mk bs.length).raw :=
      hlen.trans hbsLen.symm
    change ITree.bind (mm.checkPtr _ ⟨bs.length⟩).run _ = _
    rw [basicMem_checkPtr_at_slot hk hszPos hlive hlenBs]
    dsimp only [ITree.bind, ExceptT.bindCont]
    change ITree.bind
      (liftM (m := ITree PanicSig) (n := ResultPanicM)
        (SpecList.indexAtM mm.allocations (Int.ofNat k))).run _ = _
    rw [specList_indexAtM_ofNat mm.allocations hk, bind_liftM_ret]
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Pure.pure, ExceptT.pure,
      ITree.bind, ITree.pure, ExceptT.bindCont]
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

/-- Uniform `Memory.deallocate` reduction on live stack slot `k` (`sz.raw ≥ 0`). -/
theorem basicMem_memDealloc_at_slot {mm : BasicMem X86_64} {k : Nat} {sz : Size} {al : Align}
    (hk : k < mm.allocations.length)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hkind : (mm.allocations[k]'hk).kind = .Stack)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : (mm.allocations[k]'hk).align = al) :
    (Memory.deallocate mm ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
      .Stack sz al).run =
      .ret (.ok ⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩) := by
  show (mm.deallocate ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ .Stack sz al
    (fun () () => pure ())).run = _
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
  have hszNe : (sz != sz) = false := by rcases sz with ⟨sr⟩; exact bne_self_eq_false sr
  have halNe : (al != al) = false := by rcases al with ⟨ar⟩; exact bne_self_eq_false ar
  rw [hlive, hkind, haSz, hal]
  simp only [Bool.not_true, Bool.false_eq_true, haddrNe, hkindNe, hszNe, halNe, ↓reduceIte,
    ITree.bind, ITree.pure, ExceptT.bindCont]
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
            have hlt : lnNat k < lnNat ek := (localName_compare_lt_iff k ek).mp hc
            have hf : (compare ek k == .eq) = false :=
              Bool.eq_false_iff.mpr fun hb => by
                have heq := (localName_compare_eq_iff ek k).mp (beq_iff_eq.mp hb)
                subst heq; exact Nat.lt_irrefl _ hlt
            rw [hf]
            have hnone : tl.find? (fun (ek', _) => compare ek' k == .eq) = none := by
              apply List.find?_eq_none.mpr
              intro p hp hb
              have hlt2 : lnNat k < lnNat p.1 :=
                Nat.lt_trans hlt (hpw.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
              have heq := (localName_compare_eq_iff p.1 k).mp (beq_iff_eq.mp hb)
              rw [heq] at hlt2; exact Nat.lt_irrefl _ hlt2
            rw [hnone]; rfl
        | eq =>
            have heq : k = ek := (localName_compare_eq_iff k ek).mp hc
            subst heq
            have ht : (compare k k == .eq) = true :=
              beq_iff_eq.mpr ((localName_compare_eq_iff k k).mpr rfl)
            rw [ht]; rfl
        | gt =>
            have hgt : lnNat ek < lnNat k := (localName_compare_gt_iff k ek).mp hc
            have hf : (compare ek k == .eq) = false :=
              Bool.eq_false_iff.mpr fun hb => by
                have heq := (localName_compare_eq_iff ek k).mp (beq_iff_eq.mp hb)
                subst heq; exact Nat.lt_irrefl _ hgt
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
              have hlt : lnNat k < lnNat ek := (localName_compare_lt_iff k ek).mp hc
              apply List.find?_eq_none.mpr
              intro p hp hb
              have hltP : lnNat k < lnNat p.1 := by
                rcases List.mem_cons.mp hp with rfl | htl
                · exact hlt
                · exact Nat.lt_trans hlt (hpw.1 p.1 (List.mem_map.mpr ⟨p, htl, rfl⟩))
              have heq := (localName_compare_eq_iff p.1 k).mp (beq_iff_eq.mp hb)
              rw [heq] at hltP; exact Nat.lt_irrefl _ hltP
          | eq =>
              have heqK : k = ek := (localName_compare_eq_iff k ek).mp hc
              subst heqK
              apply List.find?_eq_none.mpr
              intro p hp hb
              have hltP : lnNat k < lnNat p.1 :=
                hpw.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
              have heq := (localName_compare_eq_iff p.1 k).mp (beq_iff_eq.mp hb)
              rw [heq] at hltP; exact Nat.lt_irrefl _ hltP
          | gt =>
              have hgt : lnNat ek < lnNat k := (localName_compare_gt_iff k ek).mp hc
              have hf : (compare ek k == .eq) = false :=
                Bool.eq_false_iff.mpr fun hb => by
                  have heq := (localName_compare_eq_iff ek k).mp (beq_iff_eq.mp hb)
                  subst heq; exact Nat.lt_irrefl _ hgt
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
            have heqK : k = ek := (localName_compare_eq_iff k ek).mp hc
            subst heqK
            have hf : (compare k k' == .eq) = false :=
              Bool.eq_false_iff.mpr fun hb =>
                hne ((localName_compare_eq_iff k k').mp (beq_iff_eq.mp hb)).symm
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
AeneasBelt `MiniRust.Machine.step` (`AeneasMachineCallWp`) ↔ `RegFuncWp` simulation. -/
@[expose] def PureLocalScalarFn (pf : ParsedFn) : Prop :=
  CoreFnOk pf ∧
  LocalKeysSorted pf.fn.locals ∧
  pf.localEntries.length < 1024 ∧
  pf.fn.args.Nodup ∧
  pf.fn.ret ∉ pf.fn.args ∧
  (∀ nm ty, pf.fn.locals.get nm = some ty → ScalarRoundTrip ty)

/-! ## 5. Shared Alignment, Type-Equality, Relational & `ValRel` Lemmas -/

theorem align_one_isAligned (addr : Int) : Align.ONE.isAligned addr = true := by
  unfold Align.isAligned Align.ONE Align.bytes Align.bytesNat
  change (addr % 1 == 0) = true
  rw [Int.emod_one]; rfl

theorem intType_beq_iff (a b : IntType) : (a == b) = true ↔ a = b := by
  rcases a with ⟨s1, ⟨n1⟩⟩
  rcases b with ⟨s2, ⟨n2⟩⟩
  change (s1 == s2 && n1 == n2) = true ↔ IntType.mk s1 ⟨n1⟩ = IntType.mk s2 ⟨n2⟩
  have hs : (s1 == s2) = true ↔ s1 = s2 := by cases s1 <;> cases s2 <;> decide
  simp [Bool.and_eq_true, hs, beq_iff_eq]

theorem ptrType_beq_raw_none {pt : PtrType} (h : (pt == .Raw .None) = true) :
    pt = .Raw .None := by
  cases pt with
  | Raw mk => cases mk <;> first | rfl | cases h
  | _ => cases h

theorem scalarValOk_of_valRel {ty : Ty} {s : STy} {v : Value BasicProv}
    {qv : Tup QVal s.flatTys}
    (hrt : ScalarRoundTrip ty) (hof : STy.ofTy ty = some s) (hrel : ValRel s v qv) :
    ScalarValOk ty v := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · simp only [STy.ofTy] at hof
    injection hof with hs; subst hs
    cases v with
    | Int x => exact hrel.1
    | _ => exact False.elim hrel
  · simp only [STy.ofTy] at hof
    injection hof with hs; subst hs
    cases v with
    | Int x => exact hrel.1
    | _ => exact False.elim hrel
  · simp only [STy.ofTy, Option.some.injEq] at hof; subst hof
    cases v with
    | Bool _ => trivial
    | _ => exact False.elim hrel
  · unfold MiniRust.unitTy at hof
    simp only [STy.ofTy] at hof
    have hhd : (({ «end» := Size.ZERO, align := Align.ONE, packed_align := none } :
        TupleHeadLayout) == ⟨Size.ZERO, Align.ONE, none⟩) = true := rfl
    rw [hhd] at hof
    simp only [↓reduceIte, Option.some.injEq] at hof; subst hof
    cases v with
    | Tuple vs =>
        cases vs with
        | nil => rfl
        | cons _ _ => exact False.elim hrel
    | _ => exact False.elim hrel

theorem evalRelOp_compare_int {rop : RelOp} (l r : Int)
    (hnotCmp : (rop == .Cmp) = false) :
    ∃ b, evalPureRelOp rop l r = some b ∧
      GlobalEnv.evalRelOp (Prov := BasicProv) rop (compare l r) = (.Bool b, .Bool) := by
  have hcmp : compare l r = if l < r then .lt else if l = r then .eq else .gt := rfl
  cases rop with
  | Lt =>
      refine ⟨decide (l < r), rfl, ?_⟩
      unfold GlobalEnv.evalRelOp; rw [hcmp]
      by_cases h1 : l < r
      · rw [decide_eq_true h1]; simp only [h1, ↓reduceIte]; rfl
      · rw [decide_eq_false h1]; simp only [h1, ↓reduceIte]
        by_cases h2 : l = r <;> (simp only [h2, ↓reduceIte]; rfl)
  | Gt =>
      refine ⟨decide (l > r), rfl, ?_⟩
      unfold GlobalEnv.evalRelOp; rw [hcmp]
      by_cases h1 : l < r
      · have hd : decide (l > r) = false := decide_eq_false (by omega)
        rw [hd]; simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : l = r
        · have hd : decide (l > r) = false := decide_eq_false (by omega)
          rw [hd]; simp only [h2, ↓reduceIte]; rfl
        · have hd : decide (l > r) = true := decide_eq_true (by omega)
          rw [hd]; simp only [h2, ↓reduceIte]; rfl
  | Le =>
      refine ⟨decide (l ≤ r), rfl, ?_⟩
      unfold GlobalEnv.evalRelOp; rw [hcmp]
      by_cases h1 : l < r
      · have hd : decide (l ≤ r) = true := decide_eq_true (by omega)
        rw [hd]; simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : l = r
        · have hd : decide (l ≤ r) = true := decide_eq_true (by omega)
          rw [hd]; simp only [h2, ↓reduceIte]; rfl
        · have hd : decide (l ≤ r) = false := decide_eq_false (by omega)
          rw [hd]; simp only [h2, ↓reduceIte]; rfl
  | Ge =>
      refine ⟨decide (l ≥ r), rfl, ?_⟩
      unfold GlobalEnv.evalRelOp; rw [hcmp]
      by_cases h1 : l < r
      · have hd : decide (l ≥ r) = false := decide_eq_false (by omega)
        rw [hd]; simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : l = r
        · have hd : decide (l ≥ r) = true := decide_eq_true (by omega)
          rw [hd]; simp only [h2, ↓reduceIte]; rfl
        · have hd : decide (l ≥ r) = true := decide_eq_true (by omega)
          rw [hd]; simp only [h2, ↓reduceIte]; rfl
  | Eq =>
      refine ⟨l == r, rfl, ?_⟩
      unfold GlobalEnv.evalRelOp; rw [hcmp]
      by_cases h1 : l < r
      · have hd : (l == r) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [hd]; simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : l = r
        · have hd : (l == r) = true := beq_iff_eq.mpr h2
          rw [hd]; simp only [h2, ↓reduceIte]; rfl
        · have hd : (l == r) = false := beq_eq_false_iff_ne.mpr h2
          rw [hd]; simp only [h2, ↓reduceIte]; rfl
  | Ne =>
      refine ⟨l != r, rfl, ?_⟩
      unfold GlobalEnv.evalRelOp; rw [hcmp]
      by_cases h1 : l < r
      · have hd : (l != r) = true := bne_iff_ne.mpr (by omega)
        rw [hd]; simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : l = r
        · have hd : (l != r) = false := bne_eq_false_iff_eq.mpr h2
          rw [hd]; simp only [h2, ↓reduceIte]; rfl
        · have hd : (l != r) = true := bne_iff_ne.mpr h2
          rw [hd]; simp only [h2, ↓reduceIte]; rfl
  | Cmp => cases hnotCmp

end

end LeanQbe.T.Frontend.MiniRustSpec
