/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.RegSem

/-!
# `Upstream` `BasicMem` Scalar Codec & Memory Primitives (`MiniRustSpec.BasicMemCodec`)

Foundational lemmas directly over the verbatim AeneasBelt `Upstream` (`Specr` + `MiniRust`)
`Ty.encode`, `Ty.decode`, and `Memory` (`BasicMem X86_64`) operations (`<= std3`, `0` sorry):
- **`ScalarRoundTrip` & `decode_encode_uint`**: uniform byte round-trip (covering arbitrary
  unsigned integer widths, with `decode_encode_u64`/`decode_encode_u8` corollaries),
  `GlobalEnv.checkValue` / `checkValueDerefLang` totality, `initLocalVal` uninit-byte decoding,
  and `Ty.beq` exactness for `u64`, `u8`, `bool`, and zero-sized `MiniRust.unitTy`.
- **`slotAddr` & `basicMem_slotAddr_valid_disjoint`**: fixed 8-byte-aligned, 16-byte-spaced
  stack-slot layout (`slotAddr`, `slotAddr_gt`, `slotAddr_aligned`, `slotAddr_disjoint`,
  `slotAddr_ne`) and out-of-order witness for `BasicMemory.allocate` (covering both positive-sized
  and zero-sized `unitTy` stack allocations!).
- **`basicMem_memLoad_at_slot`, `basicMem_memStore_at_slot`, `basicMem_memDealloc_at_slot`**:
  uniform reductions for `Memory.load`, `Memory.store`, and `Memory.deallocate` on `BasicMem X86_64`
  across both `sz.raw > 0` and `sz.raw = 0`.
- **`specMap_remove_fst_eq_get`, `specMap_get_remove_self`, `specMap_get_remove_ne`**,
  **`PureLocalScalarFn`**, and computable **`checkPureLocalScalarFn`** /
  **`pureLocalScalarFn_of_check`**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

public section

/-! ## 1. `Ty.encode` / `Ty.decode` Round-Trips (`u64`, `u8`, `bool`, `unitTy`) -/

private theorem mapM_data_init {Prov : Type} :
    ∀ (xs : List UInt8),
      (xs.map fun b => AbstractByte.Init (Prov := Prov) b none).mapM AbstractByte.data = some xs
  | [] => rfl
  | _ :: tl => by
      rw [List.map_cons, List.mapM_cons]
      change Option.bind (some _) (fun a => Option.bind ((tl.map _).mapM AbstractByte.data)
        (fun as => some (a :: as))) = _
      rw [mapM_data_init tl]; rfl

private theorem byteOf_toNat_eq (x : Int) (k : Nat) :
    Int.ofNat (UInt8.ofNat ((SpecInt.shrNat x k).emod 256).toNat).toNat =
      (x / (2 : Int) ^ k) % 256 := by
  unfold SpecInt.shrNat
  have hnat : 0 < 2 ^ k := Nat.two_pow_pos k
  have hcast : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by rw [Int.natCast_pow]; rfl
  have hpos : (0 : Int) < (2 : Int) ^ k := by omega
  have hlo : 0 ≤ (Int.fdiv x ((2 : Int) ^ k)).emod 256 := Int.emod_nonneg _ (by decide)
  have hhi : (Int.fdiv x ((2 : Int) ^ k)).emod 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  have hu8 : (UInt8.ofNat ((Int.fdiv x ((2 : Int) ^ k)).emod 256).toNat).toNat =
      ((Int.fdiv x ((2 : Int) ^ k)).emod 256).toNat % 256 := BitVec.toNat_ofNat _ 8
  rw [hu8, Nat.mod_eq_of_lt (by omega), Int.ofNat_eq_natCast, Int.toNat_of_nonneg hlo]
  rw [Int.fdiv_eq_ediv_of_nonneg x (Int.le_of_lt hpos)]
  rfl

private theorem emod_mul_256_eq (x M : Int) (hM : 0 < M) :
    ((x / M) % 256) * M + x % M = x % (M * 256) := by
  have h1 : M * (x / M) + x % M = x := Int.mul_ediv_add_emod x M
  have h2 : 256 * ((x / M) / 256) + (x / M) % 256 = x / M := Int.mul_ediv_add_emod (x / M) 256
  let q : Int := (x / M) / 256
  let r : Int := ((x / M) % 256) * M + x % M
  have hdecomp : x = (M * 256) * q + r := by
    calc
      x = M * (x / M) + x % M := h1.symm
      _ = M * (256 * q + (x / M) % 256) + x % M := by rw [h2]
      _ = M * (256 * q) + M * ((x / M) % 256) + x % M := by rw [Int.mul_add]
      _ = (M * 256) * q + (((x / M) % 256) * M + x % M) := by
          rw [Int.mul_assoc, Int.add_assoc, Int.mul_comm M ((x / M) % 256)]
  have hqlo : 0 ≤ (x / M) % 256 := Int.emod_nonneg _ (by decide)
  have hqhi : (x / M) % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  have hmlo : 0 ≤ x % M := Int.emod_nonneg _ (Int.ne_of_gt hM)
  have hmhi : x % M < M := Int.emod_lt_of_pos _ hM
  have hr_lo : 0 ≤ r := Int.add_nonneg (Int.mul_nonneg hqlo (Int.le_of_lt hM)) hmlo
  have hqle : (x / M) % 256 ≤ 255 := by omega
  have hmul_le : ((x / M) % 256) * M ≤ 255 * M :=
    Int.mul_le_mul_of_nonneg_right hqle (Int.le_of_lt hM)
  have hr_hi : r < M * 256 := by
    have : 255 * M + M = M * 256 := by omega
    omega
  calc
    r = r % (M * 256) := (Int.emod_eq_of_lt hr_lo hr_hi).symm
    _ = ((M * 256) * q + r) % (M * 256) := (Int.mul_add_emod_self_left (M * 256) q r).symm
    _ = x % (M * 256) := by rw [← hdecomp]

private theorem foldl_beBytes_unsigned (x : Int) :
    ∀ (n : Nat) (acc : Int),
      ((List.range n).reverse.map fun j =>
        UInt8.ofNat ((SpecInt.shrNat x (j * 8)).emod 256).toNat).foldl
        (fun a b => a * 256 + Int.ofNat b.toNat) acc =
        acc * (2 : Int) ^ (n * 8) + x % (2 : Int) ^ (n * 8)
  | 0, acc => by
      change acc = acc * 1 + x % 1
      rw [Int.mul_one, Int.emod_one, Int.add_zero]
  | n + 1, acc => by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.foldl_cons]
      rw [foldl_beBytes_unsigned x n (acc * 256 + _), byteOf_toNat_eq x (n * 8)]
      have hMnat : 0 < 2 ^ (n * 8) := Nat.two_pow_pos (n * 8)
      have hMcast : ((2 ^ (n * 8) : Nat) : Int) = (2 : Int) ^ (n * 8) := by
        rw [Int.natCast_pow]; rfl
      have hMpos : (0 : Int) < (2 : Int) ^ (n * 8) := by omega
      have hpow : (2 : Int) ^ ((n + 1) * 8) = (2 : Int) ^ (n * 8) * 256 := by
        have hk : (n + 1) * 8 = n * 8 + 8 := by omega
        rw [hk, Int.pow_add]; rfl
      rw [hpow, Int.add_mul, Int.add_assoc, emod_mul_256_eq x ((2 : Int) ^ (n * 8)) hMpos,
        Int.mul_assoc, Int.mul_comm 256 ((2 : Int) ^ (n * 8))]

/-- Exact little-endian `Ty.encode` / `Ty.decode` round-trip for any unsigned `IntType` on
`X86_64` (covering `u8`, `u16`, `u32`, `u64`, and arbitrary positive byte widths). -/
theorem decode_encode_uint (it : IntType) {x : Int}
    (hs : it.signed = .Unsigned) (hrep : it.canRepresent x = true) :
    ∃ bs,
      Ty.encode X86_64 (Prov := BasicProv) (.Int it) (.Int x) = .ret bs ∧
      bs.length = it.size.raw ∧
      (Ty.decode X86_64 (Prov := BasicProv) (.Int it) bs).run = .ret (some (.Int x)) := by
  have hbounds := canRepresent_unsigned_bounds it x hs hrep
  have hx_lo : 0 ≤ x := hbounds.1
  have hx_hi_nat : x < ((2 ^ (it.size.raw * 8) : Nat) : Int) := hbounds.2
  have hx_hi : x < (2 : Int) ^ (it.size.raw * 8) := by
    have hcast : ((2 ^ (it.size.raw * 8) : Nat) : Int) = (2 : Int) ^ (it.size.raw * 8) := by
      rw [Int.natCast_pow]; rfl
    omega
  have hnot_neg : ¬ (x < 0) := by omega
  have hsz_ne0 : it.size.raw ≠ 0 := by
    have hrep' := hrep
    unfold IntType.canRepresent SpecInt.inBounds Size.isZero at hrep'
    rw [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hrep'
    exact hrep'.1
  have hinb : SpecInt.inBounds x it.signed it.size = true := hrep
  have hend : Target.endianness X86_64 = .LittleEndian := rfl
  let byteOf : Nat → UInt8 := fun j => UInt8.ofNat ((SpecInt.shrNat x (j * 8)).emod 256).toNat
  let beBs : List UInt8 := (List.range it.size.raw).reverse.map byteOf
  let rawBs : List UInt8 := beBs.reverse
  let bs : List (AbstractByte BasicProv) := rawBs.map (fun b => .Init b none)
  have hencBytes : ((Target.endianness X86_64).encode it.signed it.size x) = some rawBs := by
    rw [hend]
    unfold Endianness.encode
    simp only [hinb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_neg]
    rfl
  have henc : Ty.encode X86_64 (Prov := BasicProv) (.Int it) (.Int x) = .ret bs := by
    rw [Ty.encode.eq_def]
    dsimp only
    unfold encodeIntBytes Option.unwrapM
    rw [hencBytes]
    rfl
  have hbsLen : bs.length = it.size.raw := by
    simp only [bs, rawBs, beBs, List.length_map, List.length_reverse, List.length_range]
  refine ⟨bs, henc, hbsLen, ?_⟩
  rw [Ty.decode.eq_def]
  dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure, OptionT.pure]
  unfold decodeIntBytes liftOpt
  have hlenNe : (SpecList.len bs != it.size.bytes) = false := by
    unfold SpecList.len Size.bytes
    rw [hbsLen]; exact bne_self_eq_false _
  rw [hlenNe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [mapM_data_init rawBs]
  have hdec : (Target.endianness X86_64).decode it.signed rawBs = .ret x := by
    rw [hend, hs]
    unfold Endianness.decode
    dsimp only
    have hrev : rawBs.reverse = beBs := List.reverse_reverse beBs
    rw [hrev]
    cases hsz : it.size.raw with
    | zero => exact False.elim (hsz_ne0 hsz)
    | succ m =>
        have hbe : beBs = byteOf m :: (List.range m).reverse.map byteOf := by
          unfold beBs
          rw [hsz, List.range_succ, List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.map_cons]
        rw [hbe]
        dsimp only [List.head?, List.tail, Option.unwrapM,
          ITree.bind, Pure.pure, ITree.pure, Bind.bind]
        congr 1
        have hfold0 :
            ((List.range m).reverse.map byteOf).foldl
              (fun acc b => acc * 256 + Int.ofNat b.toNat) (Int.ofNat (byteOf m).toNat) =
            (byteOf m :: (List.range m).reverse.map byteOf).foldl
              (fun acc b => acc * 256 + Int.ofNat b.toNat) 0 := by
          rw [List.foldl_cons, Int.zero_mul, Int.zero_add]
        rw [hfold0, ← hbe]
        unfold beBs
        rw [foldl_beBytes_unsigned x it.size.raw 0, Int.zero_mul, Int.zero_add]
        exact Int.emod_eq_of_lt hx_lo hx_hi
  dsimp only [Bind.bind, OptionT.bind, OptionT.mk, Pure.pure, OptionT.pure,
    ITree.bind, ITree.pure]
  rw [hdec, itree_bind_optionT_liftM_ret]

/-- Exact little-endian `Ty.encode` / `Ty.decode` round-trip for `u64IntTy` on `X86_64`. -/
theorem decode_encode_u64 {x : Int} (hrep : u64IntTy.canRepresent x = true) :
    ∃ bs,
      Ty.encode X86_64 (Prov := BasicProv) (.Int u64IntTy) (.Int x) = .ret bs ∧
      bs.length = 8 ∧
      (Ty.decode X86_64 (Prov := BasicProv) (.Int u64IntTy) bs).run = .ret (some (.Int x)) :=
  decode_encode_uint u64IntTy rfl hrep

/-- Exact `Ty.encode` / `Ty.decode` round-trip for `u8IntTy` on `X86_64`. -/
theorem decode_encode_u8 {x : Int} (hrep : u8IntTy.canRepresent x = true) :
    ∃ bs,
      MiniRust.Ty.encode X86_64 (Prov := BasicProv) (.Int u8IntTy) (.Int x) = .ret bs ∧
      bs.length = 1 ∧
      (MiniRust.Ty.decode X86_64 (Prov := BasicProv) (.Int u8IntTy) bs).run =
        .ret (some (.Int x)) :=
  decode_encode_uint u8IntTy rfl hrep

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
          rw [hx, itree_bind_optionT_liftM_ret]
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
              rw [hidx0, itree_bind_optionT_liftM_ret]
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
for any representable integer `IntType`. -/
theorem checkValue_int_of_canRepresent (env : GlobalEnv (BasicMem X86_64))
    {it : IntType} {x : Int} (hrep : it.canRepresent x = true) :
    (env.checkValue (.Int x) (.Int it)).run = .ret (.ok ()) ∧
    (env.checkValueDerefLang (.Int x) (.Int it)).run = .ret (.ok ()) := by
  refine ⟨?_, by rw [GlobalEnv.checkValueDerefLang.eq_def]; rfl⟩
  rw [GlobalEnv.checkValue.eq_def]; dsimp only [ensureElseUb]; rw [hrep]; rfl

theorem encode_bool_eq (b : Bool) :
    MiniRust.Ty.Bool.encode X86_64 (Prov := BasicProv) (.Bool b) =
      .ret [.Init (if b then 1 else 0) none] := by
  rw [MiniRust.Ty.encode.eq_def]; rfl

theorem encode_unit_eq :
    MiniRust.unitTy.encode X86_64 (Prov := BasicProv) MiniRust.unitValue = .ret [] := by
  unfold MiniRust.unitTy MiniRust.unitValue
  rw [MiniRust.Ty.encode.eq_def]; dsimp only
  rw [MiniRust.Ty.encodeTupleFields.eq_def]; rfl

theorem decode_int1_bool_eq (sg : Signedness) (b : Bool) :
    (@MiniRust.Ty.decode X86_64 inferInstance (Memory.Provenance (BasicMem X86_64))
      instBEqOfDecidableEq (.Int ⟨sg, ⟨1⟩⟩) [.Init (if b then 1 else 0) none]).run =
    .ret (some (.Int (if b then 1 else 0))) := by
  cases sg <;> cases b <;> (rw [MiniRust.Ty.decode.eq_def]; rfl)

private theorem encode_int_inv_len {it : IntType} {v : Value BasicProv}
    {bs : List (AbstractByte BasicProv)}
    (henc : Ty.encode X86_64 (Prov := BasicProv) (.Int it) v = .ret bs) :
    ∃ x, v = .Int x ∧ it.canRepresent x = true ∧ bs.length = it.size.raw := by
  rw [Ty.encode.eq_def] at henc
  cases v with
  | Int i =>
      dsimp only at henc
      unfold encodeIntBytes Option.unwrapM Endianness.encode at henc
      have hend : Target.endianness X86_64 = .LittleEndian := rfl
      rw [hend] at henc
      cases hinb : SpecInt.inBounds i it.signed it.size with
      | false =>
          rw [hinb] at henc
          dsimp only [Bool.not_false, ↓reduceIte, specPanic, Functor.map, Bind.bind,
            ITree.bind] at henc
          nomatch henc
      | true =>
          rw [hinb] at henc
          dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Pure.pure, ITree.pure,
            Bind.bind, ITree.bind] at henc
          injection henc with hbs
          refine ⟨i, rfl, hinb, ?_⟩
          rw [← hbs, List.length_map, List.length_reverse, List.length_map,
            List.length_reverse, List.length_range]
  | _ => nomatch henc

/-- `Ty.encode X86_64 (.Int u64IntTy) rv = .ret bs` implies `rv = .Int (Int.ofNat r)` for some
`r < 2 ^ 64`. -/
theorem encode_u64_inv {rv : Value BasicProv} {bs : List (AbstractByte BasicProv)}
    (henc : (Ty.Int u64IntTy).encode X86_64 rv = .ret bs) :
    ∃ r : Nat, r < 2 ^ 64 ∧ rv = .Int (Int.ofNat r) := by
  obtain ⟨i, rfl, hinb, _⟩ := encode_int_inv_len henc
  have hb := canRepresent_unsigned_bounds u64IntTy i rfl hinb
  have hhi : i < (2 ^ 64 : Nat) := by simpa only [Size.fromBytesConst] using hb.2
  refine ⟨i.toNat, by omega, ?_⟩
  rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg hb.1]

/-- Any value successfully encoded at a `ScalarRoundTrip` type satisfies `ScalarValOk`. -/
theorem scalarValOk_of_encode_ret {ty : Ty} {v : Value BasicProv}
    {bs : List (AbstractByte BasicProv)} (hrt : ScalarRoundTrip ty)
    (henc : Ty.encode X86_64 (Prov := BasicProv) ty v = .ret bs) :
    ScalarValOk ty v := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · obtain ⟨_, rfl, hrep, _⟩ := encode_int_inv_len henc; exact hrep
  · obtain ⟨_, rfl, hrep, _⟩ := encode_int_inv_len henc; exact hrep
  · rw [Ty.encode.eq_def] at henc
    cases v with | Bool _ => trivial | _ => nomatch henc
  · unfold MiniRust.unitTy at henc; rw [Ty.encode.eq_def] at henc
    cases v with
    | Tuple vs => cases vs with | nil => rfl | cons _ _ => nomatch henc
    | _ => nomatch henc

theorem encode_length_of_scalarRoundTrip {ty : Ty} {sz : Size} {al : Align}
    (hrt : ScalarRoundTrip ty) (hlay : ty.layout? X86_64 = some (.Sized sz al))
    {v : Value BasicProv} {bs : List (AbstractByte BasicProv)}
    (henc : ty.encode X86_64 v = .ret bs) :
    bs.length = sz.raw := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · injection hlay with h; injection h with hs _; rw [← hs]
    exact (encode_int_inv_len henc).choose_spec.2.2
  · injection hlay with h; injection h with hs _; rw [← hs]
    exact (encode_int_inv_len henc).choose_spec.2.2
  · injection hlay with h; injection h with hs _; rw [← hs]
    rw [MiniRust.Ty.encode.eq_def] at henc
    cases v with | Bool _ => injection henc with hbs; rw [← hbs]; rfl | _ => cases henc
  · injection hlay with h; injection h with hs _; rw [← hs]
    unfold MiniRust.unitTy at henc; rw [MiniRust.Ty.encode.eq_def] at henc
    cases v with
    | Tuple vs =>
        cases vs with
        | nil =>
            dsimp only [Bind.bind, Pure.pure, ITree.bind, ITree.pure, assertM] at henc
            rw [MiniRust.Ty.encodeTupleFields.eq_def] at henc
            injection henc with hbs; rw [← hbs]; rfl
        | cons _ _ => cases henc
    | _ => cases henc

theorem checkValue_int_irrel_noMem (env1 env2 : GlobalEnv (BasicMem X86_64))
    (it : IntType) (rv : Value BasicProv) :
    env1.checkValue rv (.Int it) = env2.checkValue rv (.Int it) ∧
    env1.checkValueDerefLang rv (.Int it) = env2.checkValueDerefLang rv (.Int it) ∧
    ((∃ r, (env2.checkValueDerefLang rv (.Int it)).run = .ret r) ∨
     (∃ msg k,
       (env2.checkValueDerefLang rv (.Int it)).run = .vis (.inl (.inl (.panic msg))) k)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [GlobalEnv.checkValue.eq_def, GlobalEnv.checkValue.eq_def]; cases rv <;> rfl
  · rw [GlobalEnv.checkValueDerefLang.eq_def, GlobalEnv.checkValueDerefLang.eq_def]
    cases rv <;> rfl
  · rw [GlobalEnv.checkValueDerefLang.eq_def]
    cases rv with | Int _ => exact Or.inl ⟨.ok (), rfl⟩ | _ => exact Or.inr ⟨_, _, rfl⟩

theorem checkValue_env_irrel_of_scalarRoundTrip
    (env₁ env₂ : GlobalEnv (BasicMem X86_64)) {ty : Ty} (hrt : ScalarRoundTrip ty)
    (v : Value BasicProv) :
    env₁.checkValue v ty = env₂.checkValue v ty ∧
    env₁.checkValueDerefLang v ty = env₂.checkValueDerefLang v ty ∧
    ((∃ r, (env₂.checkValueDerefLang v ty).run = .ret r) ∨
     (∃ msg k, (env₂.checkValueDerefLang v ty).run = .vis (.inl (.inl (.panic msg))) k)) := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · exact checkValue_int_irrel_noMem env₁ env₂ u64IntTy v
  · exact checkValue_int_irrel_noMem env₁ env₂ u8IntTy v
  · refine ⟨by rw [GlobalEnv.checkValue.eq_def, GlobalEnv.checkValue.eq_def]; cases v <;> rfl,
      by rw [GlobalEnv.checkValueDerefLang.eq_def, GlobalEnv.checkValueDerefLang.eq_def]
         cases v <;> rfl, ?_⟩
    rw [GlobalEnv.checkValueDerefLang.eq_def]
    cases v with | Bool _ => exact Or.inl ⟨.ok (), rfl⟩ | _ => exact Or.inr ⟨_, _, rfl⟩
  · unfold MiniRust.unitTy
    refine ⟨?_, ?_, ?_⟩
    · rw [GlobalEnv.checkValue.eq_def, GlobalEnv.checkValue.eq_def]
      cases v with
      | Tuple vs =>
          dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
            Pure.pure, ExceptT.pure, MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift,
            ITree.liftPanic, ITree.bind, ITree.pure, assertM, ensureElseUb]
          cases vs <;>
            (try rw [GlobalEnv.checkTupleFields.eq_def, GlobalEnv.checkTupleFields.eq_def]) <;>
            rfl
      | _ => rfl
    · rw [GlobalEnv.checkValueDerefLang.eq_def, GlobalEnv.checkValueDerefLang.eq_def]
      cases v with
      | Tuple vs =>
          dsimp only
          rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def,
              GlobalEnv.checkTupleFieldsDerefLang.eq_def]
          cases vs <;> rfl
      | _ => rfl
    · rw [GlobalEnv.checkValueDerefLang.eq_def]
      cases v with
      | Tuple vs =>
          dsimp only; rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]
          cases vs <;> exact Or.inl ⟨.ok (), rfl⟩
      | _ => exact Or.inr ⟨_, _, rfl⟩

/-- `GlobalEnv.checkValue` and `GlobalEnv.checkValueDerefLang` succeed purely (`0` memory events)
for every `ScalarRoundTrip` type and `ScalarValOk` value. -/
theorem checkValue_of_scalarValOk (env : GlobalEnv (BasicMem X86_64))
    {ty : Ty} {v : Value BasicProv}
    (hrt : ScalarRoundTrip ty) (hv : ScalarValOk ty v) :
    (env.checkValue v ty).run = .ret (.ok ()) ∧
    (ResultPanicM.isOk (env.checkValue v ty)) = .ret true ∧
    (env.checkValueDerefLang v ty).run = .ret (.ok ()) := by
  have hmk : ∀ (hc : (env.checkValue v ty).run = .ret (.ok ()))
      (hd : (env.checkValueDerefLang v ty).run = .ret (.ok ())),
      (env.checkValue v ty).run = .ret (.ok ()) ∧
      ResultPanicM.isOk (env.checkValue v ty) = .ret true ∧
      (env.checkValueDerefLang v ty).run = .ret (.ok ()) := fun hc hd =>
    ⟨hc, by unfold ResultPanicM.isOk ResultM.isOk; rw [hc]; rfl, hd⟩
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · cases v with
    | Int _ => obtain ⟨hc, hd⟩ := checkValue_int_of_canRepresent env hv; exact hmk hc hd
    | _ => exact False.elim hv
  · cases v with
    | Int _ => obtain ⟨hc, hd⟩ := checkValue_int_of_canRepresent env hv; exact hmk hc hd
    | _ => exact False.elim hv
  · cases v with
    | Bool _ =>
        exact hmk (by rw [GlobalEnv.checkValue.eq_def]; rfl)
          (by rw [GlobalEnv.checkValueDerefLang.eq_def]; rfl)
    | _ => exact False.elim hv
  · unfold MiniRust.unitTy ScalarValOk at hv
    cases v with
    | Tuple vs =>
        cases vs with
        | nil =>
            exact hmk
              (by unfold MiniRust.unitTy; rw [GlobalEnv.checkValue.eq_def]
                  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
                    Pure.pure, ExceptT.pure, MonadLift.monadLift, MonadLiftT.monadLift,
                    ExceptT.lift, ITree.liftPanic, ITree.bind, ITree.pure, assertM, ensureElseUb]
                  rw [GlobalEnv.checkTupleFields.eq_def]; rfl)
              (by unfold MiniRust.unitTy; rw [GlobalEnv.checkValueDerefLang.eq_def]; dsimp only
                  rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; rfl)
        | cons _ _ => exact False.elim hv
    | _ => exact False.elim hv

/-- `retagValLang` is a pure no-op (`0` memory events) on `ScalarRoundTrip` values. -/
theorem retagValLang_of_scalarValOk (th : Thread (BasicMem X86_64))
    (env : GlobalEnv (BasicMem X86_64))
    {ty : Ty} {v : Value BasicProv} (fn_entry : Bool)
    (hrt : ScalarRoundTrip ty) (hv : ScalarValOk ty v) :
    (th.retagValLang env v ty fn_entry).run = .ret (.ok (v, th)) := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · cases v with | Int _ => rw [Thread.retagValLang.eq_def]; rfl | _ => exact False.elim hv
  · cases v with | Int _ => rw [Thread.retagValLang.eq_def]; rfl | _ => exact False.elim hv
  · cases v with | Bool _ => rw [Thread.retagValLang.eq_def]; rfl | _ => exact False.elim hv
  · unfold MiniRust.unitTy ScalarValOk at hv
    cases v with
    | Tuple vs =>
        cases vs with
        | nil =>
            unfold MiniRust.unitTy; rw [Thread.retagValLang.eq_def]
            dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
              Pure.pure, ExceptT.pure, ITree.bind, ITree.pure]
            rw [Thread.retagTupleFieldsLang.eq_def]; rfl
        | cons _ _ => exact False.elim hv
    | _ => exact False.elim hv

/-- Uniform `retagValLang` characterization on any `ScalarRoundTrip` type: either returns
`(v, th)` unchanged or panics synchronously with identical message on both threads. -/
theorem retagValLang_scalar_cases
    (th1 th2 : Thread (BasicMem X86_64)) (env1 env2 : GlobalEnv (BasicMem X86_64))
    {ty : Ty} (hrt : ScalarRoundTrip ty) (val0 : Value BasicProv) (fnEntry : Bool) :
    (∃ v',
      (th1.retagValLang env1 val0 ty fnEntry).run = .ret (.ok (v', th1)) ∧
      (th2.retagValLang env2 val0 ty fnEntry).run = .ret (.ok (v', th2))) ∨
    (∃ msg k1 k2,
      (th1.retagValLang env1 val0 ty fnEntry).run = .vis (.inl (.inl (.panic msg))) k1 ∧
      (th2.retagValLang env2 val0 ty fnEntry).run = .vis (.inl (.inl (.panic msg))) k2) := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · rw [Thread.retagValLang.eq_def, Thread.retagValLang.eq_def]
    cases val0 <;> first | exact Or.inl ⟨_, rfl, rfl⟩ | exact Or.inr ⟨_, _, _, rfl, rfl⟩
  · rw [Thread.retagValLang.eq_def, Thread.retagValLang.eq_def]
    cases val0 <;> first | exact Or.inl ⟨_, rfl, rfl⟩ | exact Or.inr ⟨_, _, _, rfl, rfl⟩
  · rw [Thread.retagValLang.eq_def, Thread.retagValLang.eq_def]
    cases val0 <;> first | exact Or.inl ⟨_, rfl, rfl⟩ | exact Or.inr ⟨_, _, _, rfl, rfl⟩
  · unfold MiniRust.unitTy
    rw [Thread.retagValLang.eq_def, Thread.retagValLang.eq_def]
    cases val0 with
    | Tuple vs =>
        dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
          Pure.pure, ExceptT.pure, ITree.bind, ITree.pure]
        cases vs <;>
          (rw [Thread.retagTupleFieldsLang.eq_def, Thread.retagTupleFieldsLang.eq_def];
           exact Or.inl ⟨_, rfl, rfl⟩)
    | _ => first | exact Or.inl ⟨_, rfl, rfl⟩ | exact Or.inr ⟨_, _, _, rfl, rfl⟩

end

/-! ## 2. Fixed-Slot Address Layout & `BasicMemory.allocate` Witness -/

@[expose] public section

/-- Fixed 8-byte-aligned, 16-byte-spaced stack slot address for local `idx` above `extBound`. -/
def slotAddr (extBound : Int) (idx : Nat) : Int :=
  ((extBound + 8) / 8) * 8 + Int.ofNat (16 * idx)

end

public section

theorem slotAddr_gt (extBound : Int) (idx : Nat) :
    extBound < slotAddr extBound idx := by
  unfold slotAddr; simp only [Int.ofNat_eq_natCast]; omega

theorem slotAddr_aligned (extBound : Int) (idx : Nat) (al : Align)
    (hal : al.log2 ≤ 3) :
    al.isAligned (slotAddr extBound idx) = true := by
  unfold Align.isAligned Align.bytes Align.bytesNat slotAddr
  have h1 : 2 ^ al.log2 = 1 ∨ 2 ^ al.log2 = 2 ∨ 2 ^ al.log2 = 4 ∨ 2 ^ al.log2 = 8 := by
    have : al.log2 = 0 ∨ al.log2 = 1 ∨ al.log2 = 2 ∨ al.log2 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  rcases h1 with h | h | h | h <;> rw [h] <;>
    simp only [Int.ofNat_eq_natCast, beq_iff_eq] <;>
    (rw [show ∀ x y : Int, Int.emod x y = x % y from fun _ _ => rfl]; omega)

private theorem slotAddr_disjoint (extBound : Int) {i j : Nat} (hne : i ≠ j)
    {szi szj : Int} (hi : 0 ≤ szi ∧ szi ≤ 8) (hj : 0 ≤ szj ∧ szj ≤ 8) :
    slotAddr extBound i + szi ≤ slotAddr extBound j ∨
    slotAddr extBound j + szj ≤ slotAddr extBound i := by
  unfold slotAddr; simp only [Int.ofNat_eq_natCast]; omega

theorem slotAddr_ne (extBound : Int) {i j : Nat} (hne : i ≠ j) :
    slotAddr extBound i ≠ slotAddr extBound j := by
  unfold slotAddr; simp only [Int.ofNat_eq_natCast]; omega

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

/-- `Ty.decode` on any `ScalarRoundTrip` type is independent of the `BEq BasicProv` instance. -/
theorem ty_decode_beq_congr {ty : Ty} (hrt : ScalarRoundTrip ty)
    (inst1 inst2 : BEq BasicProv) (bs : List (AbstractByte BasicProv)) :
    (@MiniRust.Ty.decode X86_64 inferInstance BasicProv inst1 ty bs).run =
    (@MiniRust.Ty.decode X86_64 inferInstance BasicProv inst2 ty bs).run := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · rw [MiniRust.Ty.decode.eq_def, MiniRust.Ty.decode.eq_def]
  · rw [MiniRust.Ty.decode.eq_def, MiniRust.Ty.decode.eq_def]
  · rw [MiniRust.Ty.decode.eq_def, MiniRust.Ty.decode.eq_def]
  · unfold MiniRust.unitTy
    rw [MiniRust.Ty.decode.eq_def, MiniRust.Ty.decode.eq_def]
    dsimp only [OptionT.run, OptionT.bind, OptionT.mk, Bind.bind, Pure.pure, OptionT.pure]
    rw [MiniRust.Ty.decodeTupleFields.eq_def, MiniRust.Ty.decodeTupleFields.eq_def]

/-- `checkAbiCompatibility ty ty` succeeds purely for every `ScalarRoundTrip` type. -/
theorem checkAbiCompatibility_self_of_scalarRoundTrip {ty : Ty}
    (hrt : ScalarRoundTrip ty) : checkAbiCompatibility ty ty = .ret true := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · rw [checkAbiCompatibility.eq_def]; rfl
  · rw [checkAbiCompatibility.eq_def]; rfl
  · rw [checkAbiCompatibility.eq_def]; rfl
  · unfold MiniRust.unitTy
    rw [checkAbiCompatibility.eq_def]
    dsimp only [MiniRust.stripPatternedPrim, Option.isNone, assertM, Pure.pure, ITree.pure,
      Bind.bind, ITree.bind, List.length]
    have hne : ((0 : Nat) != 0) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [checkFieldsAbi.eq_def]; rfl

/-- `checkAbiCompatibility (.Int u64IntTy) ty` reduces to `ty == .Int u64IntTy` for scalars. -/
theorem checkAbi_u64_of_scalarRoundTrip {ty : Ty}
    (hrt : ScalarRoundTrip ty) :
    checkAbiCompatibility (.Int u64IntTy) ty = .ret (ty == .Int u64IntTy) := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · rw [checkAbiCompatibility.eq_def]
    show ITree.ret _ = ITree.ret (MiniRust.Ty.beq (.Int u64IntTy) (.Int u64IntTy))
    unfold MiniRust.Ty.beq; rfl
  · rw [checkAbiCompatibility.eq_def]
    show ITree.ret _ = ITree.ret (MiniRust.Ty.beq (.Int u8IntTy) (.Int u64IntTy))
    unfold MiniRust.Ty.beq; rfl
  · rw [checkAbiCompatibility.eq_def]
    show ITree.ret _ = ITree.ret (MiniRust.Ty.beq .Bool (.Int u64IntTy))
    unfold MiniRust.Ty.beq; rfl
  · unfold MiniRust.unitTy
    rw [checkAbiCompatibility.eq_def]
    show ITree.ret _ = ITree.ret (MiniRust.Ty.beq _ (.Int u64IntTy))
    unfold MiniRust.Ty.beq; rfl

/-- `BasicMemory.checkPtr` on live slot `k` at offset `0` (`sz.raw > 0`). -/
private theorem basicMem_checkPtr_at_slot {mm : BasicMem X86_64} {k : Nat} {sz : Size}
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
  rw [liftPanic_res_bind_ret _ (specList_indexAtM_ofNat mm.allocations hk)]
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
    rw [exceptT_bind_ok _ hchk]
    have hnil : (mm.allocations[k]'hk).data = [] :=
      List.eq_nil_of_length_eq_zero (hlen.trans hsz0)
    rw [hnil]; rfl
  · have hszPos : 0 < sz.raw := Nat.pos_of_ne_zero hsz0
    rw [exceptT_bind_ok _ (basicMem_checkPtr_at_slot hk hszPos hlive hlen)]
    dsimp only
    rw [liftPanic_res_bind_ret _ (specList_indexAtM_ofNat mm.allocations hk)]
    rw [exceptT_pure_bind]
    have hoff : Size.ZERO.bytes = 0 := rfl
    rw [liftPanic_res_bind_ret _ (by
      rw [hoff]; exact specList_subslice_full (mm.allocations[k]'hk).data hlen)]
    rw [liftPanic_res_bind_ret _ (specList_setM_ofNat mm.allocations hk _)]
    dsimp only [Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
    rw [List.set_getElem_self]; rfl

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
  rw [liftPanic_res_bind_ret _ (size_fromBytes_specList_len bs _)]
  by_cases hsz0 : sz.raw = 0
  · have hbsZ : (Size.mk bs.length).isZero = true := by
      unfold Size.isZero; simp [hbsLen, hsz0]
    have hchk : (mm.checkPtr ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
        ⟨bs.length⟩).run = .ret (.ok none) := by
      unfold BasicMemory.checkPtr; rw [hbsZ]; rfl
    rw [exceptT_bind_ok _ hchk]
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
    rw [exceptT_bind_ok _ (basicMem_checkPtr_at_slot hk hszPos hlive hlenBs)]
    dsimp only
    rw [liftPanic_res_bind_ret _ (specList_indexAtM_ofNat mm.allocations hk)]
    rw [exceptT_pure_bind]
    have hoff : Size.ZERO.bytes = 0 := rfl
    rw [liftPanic_res_bind_ret _ (by
      rw [hoff]; exact specList_writeSubslice_full (mm.allocations[k]'hk).data bs
        (hbsLen.trans hlen.symm))]
    rw [liftPanic_res_bind_ret _ (specList_setM_ofNat mm.allocations hk _)]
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
  rw [liftPanic_res_bind_ret _ (specList_indexAtM_ofNat mm.allocations hk)]
  dsimp only
  have haSz : (mm.allocations[k]'hk).size = sz := by
    unfold Allocation.size; exact congrArg Size.mk hlen
  have haddrNe : ((mm.allocations[k]'hk).addr != (mm.allocations[k]'hk).addr) = false :=
    bne_self_eq_false _
  have hkindNe : (AllocationKind.Stack != AllocationKind.Stack) = false := rfl
  have hszNe : (sz != sz) = false := by rcases sz with ⟨sr⟩; exact bne_self_eq_false sr
  have halNe : (al != al) = false := by rcases al with ⟨ar⟩; exact bne_self_eq_false ar
  rw [hlive, hkind, haSz, hal]
  simp only [Bool.not_true, Bool.false_eq_true, haddrNe, hkindNe, hszNe, halNe, ↓reduceIte]
  rw [exceptT_pure_bind]
  rw [liftPanic_res_bind_ret _ (specList_setM_ofNat mm.allocations hk _)]
  rfl

/-- `ConcurrentMemory.atomicStore` on live aligned slot `k` with empty `active_accesses`. -/
theorem atomicStore_at_slot {mm : BasicMem X86_64} {next : AccessId}
    {k : Nat} {sz : Size} {al : Align} {bs : List (AbstractByte BasicProv)}
    {p : ThinPointer BasicProv}
    (hk : k < mm.allocations.length)
    (hp : p = ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hbs : bs.length = sz.raw)
    (hlive : (mm.allocations[k]'hk).live = true)
    (hlen : (mm.allocations[k]'hk).data.length = sz.raw)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true) :
    (ConcurrentMemory.atomicStore (M := BasicMem X86_64) ⟨mm, [], next⟩ p bs al).run =
      .ret (.ok ⟨⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩, [], next⟩) := by
  subst hp
  exact concurrentMemory_atomicStore_of_empty rfl hbs (fun _ => rfl)
    (basicMem_memStore_at_slot hk hbs hlive hlen hal)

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

end

@[expose] public section

/-- Scalar-local function well-formedness condition for the bidirectional
AeneasBelt `MiniRust.Machine.step` (`AeneasMachineCallWp`) ↔ `RegFuncWp` simulation. -/
def PureLocalScalarFn (pf : ParsedFn) : Prop :=
  CoreFnOk pf ∧
  LocalKeysSorted pf.fn.locals ∧
  pf.localEntries.length < 1024 ∧
  pf.fn.args.Nodup ∧
  pf.fn.ret ∉ pf.fn.args ∧
  (∀ nm ty, pf.fn.locals.get nm = some ty → ScalarRoundTrip ty)

/-- Kernel-reducible checker for `PureLocalScalarFn pf` (discharged via
`pureLocalScalarFn_of_check rfl` or `pureLocalScalarFn_of_check (by decide)`). -/
def checkPureLocalScalarFn (pf : ParsedFn) : Bool :=
  checkCoreFnOk pf &&
  (pf.fn.locals.entries.zip pf.fn.locals.entries.tail).all
    (fun p => Nat.blt (lnNat p.1.1) (lnNat p.2.1)) &&
  Nat.blt pf.localEntries.length 1024 &&
  ((pf.fn.ret :: pf.fn.args).foldl
    (fun (st : Bool × List LocalName) a =>
      (st.1 && st.2.all (fun b => a != b), a :: st.2))
    (true, [])).1 &&
  pf.fn.locals.entries.all (fun p =>
    coreTyEq (.Int u64IntTy) p.2 ||
    coreTyEq (.Int u8IntTy) p.2 ||
    coreTyEq .Bool p.2 ||
    coreTyEq MiniRust.unitTy p.2)

end

public section

private theorem pairwise_of_zip_all (xs : List (LocalName × Ty))
    (h : (xs.zip xs.tail).all (fun p => Nat.blt (lnNat p.1.1) (lnNat p.2.1)) = true) :
    List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) ∧
    ∀ a rest, xs = a :: rest → ∀ x ∈ rest.map Prod.fst, lnNat a.1 < lnNat x := by
  induction xs with
  | nil => exact ⟨List.Pairwise.nil, fun _ _ heq => nomatch heq⟩
  | cons a rest ih =>
      cases rest with
      | nil =>
          refine ⟨List.Pairwise.cons (fun _ hx => nomatch hx) List.Pairwise.nil, ?_⟩
          intro _ _ heq _ hx
          cases heq; exact nomatch hx
      | cons b tl =>
          change (Nat.blt (lnNat a.1) (lnNat b.1) &&
            ((b :: tl).zip (b :: tl).tail).all
              (fun p => Nat.blt (lnNat p.1.1) (lnNat p.2.1))) = true at h
          have hp := Bool.and_eq_true_iff.mp h
          have hlt : lnNat a.1 < lnNat b.1 := Nat.blt_eq.mp hp.1
          obtain ⟨hpw, hgt⟩ := ih hp.2
          have hgtA : ∀ x ∈ ((b :: tl).map Prod.fst), lnNat a.1 < lnNat x := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · exact hlt
            · exact Nat.lt_trans hlt (hgt b tl rfl x htl)
          refine ⟨List.pairwise_cons.mpr ⟨hgtA, hpw⟩, ?_⟩
          intro a' rest' heq
          cases heq
          exact hgtA

private theorem nodup_of_foldl_all (xs : List LocalName) :
    ∀ (ok : Bool) (seen : List LocalName),
      (xs.foldl (fun (st : Bool × List LocalName) a =>
        (st.1 && st.2.all (fun b => a != b), a :: st.2)) (ok, seen)).1 = true →
      ok = true ∧ xs.Nodup ∧ ∀ x ∈ xs, ∀ y ∈ seen, x ≠ y := by
  induction xs with
  | nil =>
      intro ok seen h
      exact ⟨h, List.Pairwise.nil, fun _ hx => nomatch hx⟩
  | cons a rest ih =>
      intro ok seen h
      dsimp only [List.foldl] at h
      obtain ⟨hstep, hnodup, hdisj⟩ := ih _ _ h
      have hp := Bool.and_eq_true_iff.mp hstep
      have hne_seen : ∀ y ∈ seen, a ≠ y := by
        intro y hy heq
        subst heq
        have hall := List.all_eq_true.mp hp.2 a hy
        have ht := (localName_beq_iff a a).mpr rfl
        change !(a == a) = true at hall
        rw [ht] at hall
        cases hall
      refine ⟨hp.1, List.pairwise_cons.mpr ⟨?_, hnodup⟩, ?_⟩
      · intro x hx heq
        exact hdisj x hx a (List.mem_cons_self ..) heq.symm
      · intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact hne_seen y hy
        · exact hdisj x hrest y (List.mem_cons_of_mem a hy)

private theorem eq_of_scalarRoundTrip_coreTyEq {target ty : Ty}
    (hrt : ScalarRoundTrip target) (h : coreTyEq target ty = true) :
    ScalarRoundTrip ty := by
  obtain ⟨_, _, _, _, _, _, _, hiff, _⟩ := hrt.2
  rw [(hiff ty).mp (ty_beq_of_coreTyEq h)]
  exact hrt

private theorem scalarRoundTrip_of_check {ty : Ty}
    (h : (coreTyEq (.Int u64IntTy) ty || coreTyEq (.Int u8IntTy) ty ||
      coreTyEq .Bool ty || coreTyEq MiniRust.unitTy ty) = true) :
    ScalarRoundTrip ty := by
  rcases Bool.or_eq_true_iff.mp h with h123 | h4
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · exact eq_of_scalarRoundTrip_coreTyEq scalarRoundTrip_u64 h1
      · exact eq_of_scalarRoundTrip_coreTyEq scalarRoundTrip_u8 h2
    · exact eq_of_scalarRoundTrip_coreTyEq scalarRoundTrip_bool h3
  · exact eq_of_scalarRoundTrip_coreTyEq scalarRoundTrip_unit h4

/-- Soundness of the computable checker `checkPureLocalScalarFn`: discharges
`PureLocalScalarFn pf` in one line via `pureLocalScalarFn_of_check rfl` or
`pureLocalScalarFn_of_check (by decide)`. -/
theorem pureLocalScalarFn_of_check {pf : ParsedFn} (h : checkPureLocalScalarFn pf = true)
    (hbb : pf.bbEntries = pf.fn.blocks.entries := by rfl) : PureLocalScalarFn pf := by
  unfold checkPureLocalScalarFn at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have h4 := Bool.and_eq_true_iff.mp h3.1
  have hNodupCons := (nodup_of_foldl_all (pf.fn.ret :: pf.fn.args) true [] h2.2).2.1
  have hPair := List.pairwise_cons.mp hNodupCons
  refine ⟨coreFnOk_of_check h4.1 hbb, (pairwise_of_zip_all pf.fn.locals.entries h4.2).1,
    Nat.blt_eq.mp h3.2, hPair.2, fun hmem => hPair.1 pf.fn.ret hmem rfl, ?_⟩
  intro nm ty hget
  unfold SpecMap.get at hget
  cases hf : pf.fn.locals.entries.find? (fun (ek, _) => compare ek nm == .eq) with
  | none => rw [hf] at hget; cases hget
  | some p =>
      rw [hf] at hget
      cases hget
      exact scalarRoundTrip_of_check
        (List.all_eq_true.mp h1.2 p (List.mem_of_find?_eq_some hf))

/-! ## 5. Shared Alignment & Relational Lemmas -/

theorem align_one_isAligned (addr : Int) : Align.ONE.isAligned addr = true := by
  unfold Align.isAligned Align.ONE Align.bytes Align.bytesNat
  change (addr % 1 == 0) = true
  rw [Int.emod_one]; rfl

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
