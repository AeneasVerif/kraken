/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.Concurrent

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

namespace PointerMetaKind

/-- Returns the MiniRust type corresponding to runtime pointer metadata
(`spec/lang/representation.md`). -/
def ty (T : Type) [Target T] : PointerMetaKind → Ty
  | .None => unitTy
  | .ElementCount => .Int (IntType.usizeTy T)
  | .VTablePointer trait_name => .Ptr (.VTablePtr trait_name)

/-- Decodes a metadata `Value` into `Option (PointerMeta Prov)` according to `self`. -/
def decodeValue {Prov : Type} :
    PointerMetaKind → Value Prov → PanicM (Option (PointerMeta Prov))
  | .None, .Tuple [] => pure none
  | .ElementCount, .Int count => pure (some (.ElementCount count))
  | .VTablePointer _, .Ptr ptr =>
    if ptr.metadata.isNone then
      pure (some (.VTablePointer ptr.thin_pointer))
    else
      specPanic "PointerMeta::decode_value called with wide pointer metadata"
  | _, _ => specPanic "PointerMeta::decode_value called with invalid value"

/-- Encodes `Option (PointerMeta Prov)` back into a metadata `Value`. -/
def encodeAsValue {Prov : Type} :
    PointerMetaKind → Option (PointerMeta Prov) → PanicM (Value Prov)
  | .None, none => pure unitValue
  | .ElementCount, some (.ElementCount count) => pure (.Int count)
  | .VTablePointer _, some (.VTablePointer ptr) => pure (.Ptr (ptr.widen none))
  | _, _ => specPanic "PointerMeta::encode_as_value called with invalid value"

end PointerMetaKind

namespace PtrType

/-- Returns the 2-tuple `(thin_ptr, metadata)` type representing a wide pointer, or `none` if
thin. -/
def asWidePair (T : Type) [Target T] (self : PtrType) : PanicM (Option Ty) := do
  let kind := self.metaKind
  if kind == .None then
    return none
  let meta_ty := kind.ty T
  let meta_layout ← meta_ty.layout T
  let meta_size ← meta_layout.expectSize "metadata is always sized"
  let meta_align ← meta_layout.expectAlign "metadata is always sized"
  assertM (meta_size == Target.ptrSize T) "metadata is assumed to be pointer-sized"
  assertM (meta_align == Target.ptrAlign T) "metadata is assumed to be pointer-aligned"
  let thin_pointer_field : Offset × Ty := (Size.ZERO, .Ptr (.Raw .None))
  let metadata_field : Offset × Ty := (Target.ptrSize T, meta_ty)
  let total_end ← (Target.ptrSize T).mulM 2
  return some (.Tuple
    [thin_pointer_field, metadata_field]
    { «end» := total_end, align := Target.ptrAlign T, packed_align := none }
    none)

end PtrType

section RepresentationHelpers

@[inline] def liftOpt {E : EffectSig} {α : Type} (o : Option α) : OptionM E α :=
  OptionT.mk (pure o)

/-- Decode bytes representing a thin pointer (`spec/lang/representation.md`). -/
def decodePtr (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (bytes : SpecList (AbstractByte Prov)) : OptionM PanicSig (ThinPointer Prov) := do
  if bytes.len != (Target.ptrSize T).bytes then
    liftM (specPanic "decode of thin pointer with invalid length")
  let bytes_data ← liftOpt (bytes.mapM AbstractByte.data)
  let addr ← liftM ((Target.endianness T).decode .Unsigned bytes_data)
  let byte0 ← liftM (bytes.indexAtM 0)
  let initProv := byte0.provenanceFrag.map (·.provenance)
  let provenance := SpecList.foldWithIdx bytes initProv fun acc idx byte =>
    match byte.provenanceFrag, acc with
    | some frag, some accProv =>
      if frag.position == idx && frag.provenance == accProv then acc else none
    | _, _ => none
  return { addr := addr, provenance := provenance }

/-- Encode a thin pointer into abstract bytes carrying per-byte provenance fragments. -/
def encodePtr (T : Type) [Target T] {Prov : Type} (ptr : ThinPointer Prov) :
    PanicM (SpecList (AbstractByte Prov)) := do
  let bytes_data ←
    ((Target.endianness T).encode .Unsigned (Target.ptrSize T) ptr.addr).unwrapM
      "encode_ptr: address out of pointer bounds"
  return SpecList.mapWithIdx bytes_data fun i b =>
    .Init b (ptr.provenance.map (fun provenance => ⟨provenance, i⟩))

/-- Decode an integer byte sequence directly (`Type::Int`). -/
def decodeIntBytes (T : Type) [Target T] (int_ty : IntType) {Prov : Type}
    (bytes : SpecList (AbstractByte Prov)) : OptionM PanicSig Int := do
  if bytes.len != int_ty.size.bytes then
    liftM (specPanic "decode of Type::Int with invalid length")
  let bytes_data ← liftOpt (bytes.mapM AbstractByte.data)
  liftM ((Target.endianness T).decode int_ty.signed bytes_data)

/-- Encode an integer value directly (`Type::Int`). -/
def encodeIntBytes (T : Type) [Target T] (int_ty : IntType) {Prov : Type} (i : Int) :
    PanicM (SpecList (AbstractByte Prov)) := do
  let bytes_data ←
    ((Target.endianness T).encode int_ty.signed int_ty.size i).unwrapM
      "encodeIntBytes: integer out of bounds"
  return bytes_data.map (fun b => .Init b none)

/-- Decode the discriminant of an enum via a generic monadic byte accessor
(`spec/lang/representation.md`). -/
def decodeDiscriminant (T : Type) [Target T]
    {Prov : Type} {m : Type → Type} [Monad m] [MonadLiftT PanicM m]
    (accessor : Offset → Size → m (SpecList (AbstractByte Prov))) :
    (d : Discriminator) → m (Option Int)
  | .Known val => pure (some val)
  | .Invalid => pure none
  | .Branch offset value_type fallback children => do
    let bytes ← accessor offset value_type.size
    match ← liftM (decodeIntBytes T value_type bytes).run with
    | none => pure none
    | some val =>
      have _hent := SpecMap.entries_sizeOf_lt children
      match hfind :
          children.entries.find? (fun ((start, «end»), _) => start ≤ val && val < «end») with
      | some (_, child) =>
        have _hlt := list_find?_sizeOf_lt
          (fun ((start, «end»), _) => start ≤ val && val < «end») children.entries hfind
        decodeDiscriminant T accessor child
      | none =>
        decodeDiscriminant T accessor fallback
termination_by d => sizeOf d
decreasing_by
  all_goals
    try simp only [Prod.mk.sizeOf_spec] at *
    simp_wf; omega

/-- Non-recursive decoder for wide pointers matching `PtrType.asWidePair` + `Ty.decode`. -/
def decodeWidePtr (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (ptr_type : PtrType) (total_end : Size) (bytes : SpecList (AbstractByte Prov)) :
    OptionM PanicSig (Pointer Prov) := do
  if bytes.len != total_end.bytes then
    liftM (specPanic "decode of Type::Tuple with invalid length")
  let thin_lay ← liftM ((Ty.Ptr (.Raw .None)).layout T)
  let thin_size ← liftM (thin_lay.expectSize "WF ensures all sized tuple fields are sized")
  let thin_sub ← liftM (bytes.subsliceWithLengthM Size.ZERO.bytes thin_size.bytes)
  let thin_ptr ← decodePtr T thin_sub
  let kind := ptr_type.metaKind
  let meta_ty := kind.ty T
  let meta_lay ← liftM (meta_ty.layout T)
  let meta_size ← liftM (meta_lay.expectSize "WF ensures all sized tuple fields are sized")
  let meta_sub ← liftM (bytes.subsliceWithLengthM (Target.ptrSize T).bytes meta_size.bytes)
  let metaVal : Value Prov ← match kind with
    | .None => liftM (specPanic "as_wide_pair returned some for PointerMetaKind.None")
    | .ElementCount =>
      let i ← decodeIntBytes T (IntType.usizeTy T) meta_sub
      pure (.Int i)
    | .VTablePointer _ =>
      let vp ← decodePtr T meta_sub
      pure (.Ptr (vp.widen none))
  let metaRes ← liftM (kind.decodeValue metaVal)
  liftM (assertM metaRes.isSome "as_wide_pair always returns a suitable metadata type")
  return thin_ptr.widen metaRes

/-- Non-recursive encoder for wide pointers matching `PtrType.asWidePair` + `Ty.encode`. -/
def encodeWidePtr (T : Type) [Target T] {Prov : Type}
    (ptr_type : PtrType) (total_end : Size) (thin_ptr : ThinPointer Prov)
    (meta_data_value : Value Prov) : PanicM (SpecList (AbstractByte Prov)) := do
  let bytes0 : SpecList (AbstractByte Prov) :=
    List.replicate total_end.bytesNat AbstractByte.Uninit
  let enc0 ← encodePtr T thin_ptr
  let bytes1 ← SpecList.writeSubsliceAtIndexM bytes0 Size.ZERO.bytes enc0
  let enc1 ← match ptr_type.metaKind, meta_data_value with
    | .ElementCount, .Int count => encodeIntBytes T (IntType.usizeTy T) count
    | .VTablePointer _, .Ptr vptr =>
      assertM vptr.metadata.isNone "ptr_type and value have mismatching metadata"
      encodePtr T vptr.thin_pointer
    | _, _ => specPanic "encodeWidePtr: metadata type/value mismatch"
  SpecList.writeSubsliceAtIndexM bytes1 (Target.ptrSize T).bytes enc1

/-- Encode the enum tagger fields via a generic monadic byte writer
(`spec/lang/representation.md`). -/
def encodeDiscriminant (T : Type) [Target T]
    {Prov : Type} {m : Type → Type} [Monad m] [MonadLiftT PanicM m]
    (accessor : Offset → SpecList (AbstractByte Prov) → m Unit)
    (tagger : SpecMap Offset (IntType × Int)) : m Unit := do
  for (offset, (value_type, value)) in tagger.entries do
    let bytes ← liftM (encodeIntBytes T value_type (Prov := Prov) value)
    accessor offset bytes

end RepresentationHelpers

namespace Ty

mutual
  /-- Decode a byte list into a MiniRust value according to `self`
  (`spec/lang/representation.md`). -/
  def decode (T : Type) [Target T] {Prov : Type} [BEq Prov]
      (self : Ty) (bytes : SpecList (AbstractByte Prov)) : OptionM PanicSig (Value Prov) := do
    match self with
    | .Bool =>
      if bytes.len != 1 then
        liftM (specPanic "decode of Type::Bool with invalid length")
      match ← liftM (bytes.indexAtM 0) with
      | .Init 0 _ => return .Bool false
      | .Init 1 _ => return .Bool true
      | _ => OptionT.fail
    | .Int int_ty =>
      let i ← decodeIntBytes T int_ty bytes
      return .Int i
    | .Ptr ptr_type =>
      match ← liftM (ptr_type.asWidePair T) with
      | some (.Tuple _ head _) =>
        let (total_end, _) := head.headSizeAndAlign
        let ptr ← decodeWidePtr T ptr_type total_end bytes
        return .Ptr ptr
      | some _ => liftM (specPanic "as_wide_pair always returns a tuple type")
      | none =>
        let ptr ← decodePtr T bytes
        return .Ptr (ptr.widen none)
    | .PatternedPrim ty pat =>
      let val ← Ty.decode T ty bytes
      match val, pat with
      | .Int i, .PatternedInt niches =>
        if niches.any (fun (start, «end») => start ≤ i && i < «end») then
          OptionT.fail
        else
          return val
      | .Ptr ptr, .PatternedPtrNonNull =>
        if ptr.thin_pointer.addr == 0 then
          OptionT.fail
        else
          return val
      | _, _ => liftM (specPanic "PatternedPrim: decoded value does not match pattern")
    | .Tuple sized_fields sized_head_layout unsized_field =>
      liftM (assertM unsized_field.isNone "decode of Type::Tuple with unsized field")
      let (size, _) := sized_head_layout.headSizeAndAlign
      if bytes.len != size.bytes then
        liftM (specPanic "decode of Type::Tuple with invalid length")
      let vals ← decodeTupleFields T bytes sized_fields
      return .Tuple vals
    | .Array elem count =>
      let lay ← liftM (elem.layout T)
      let elem_size ← liftM (lay.expectSize "WF ensures array element is sized")
      let full_size ← liftM (elem_size.mulM count)
      if bytes.len != full_size.bytes then
        liftM (specPanic "decode of Type::Array with invalid length")
      let vals ← decodeArrayElems T bytes elem elem_size 0 count.toNat
      return .Tuple vals
    | .Union _ chunks size _ =>
      if bytes.len != size.bytes then
        liftM (specPanic "decode of Type::Union with invalid length")
      let chunk_data ← chunks.mapM fun (offset, csize) =>
        liftM (bytes.subsliceWithLengthM offset.bytes csize.bytes)
      return .Union chunk_data
    | .Enum variants _ discriminator size _ =>
      if bytes.len != size.bytes then
        liftM (specPanic "decode of Type::Enum with invalid length")
      let discOpt ← liftM (decodeDiscriminant T
        (fun offset sz => bytes.subsliceWithLengthM offset.bytes sz.bytes) discriminator)
      let discriminant ← liftOpt discOpt
      match hvar : variants.get discriminant with
      | none => liftM (specPanic "Map::index_at: missing key")
      | some ⟨vty, _vtagger⟩ =>
        have _hlt := SpecMap.get_sizeOf_lt variants discriminant hvar
        let value ← Ty.decode T vty bytes
        return .Variant discriminant value
    | .Slice _ => liftM (specPanic "decode of Type::Slice")
    | .TraitObject _ => liftM (specPanic "decode of Type::TraitObject")
  termination_by (sizeOf self, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first
      | (apply Prod.Lex.left; simp_wf; omega)
      | (apply Prod.Lex.right; simp_wf; omega)

  /-- Decode tuple fields left-to-right for `Ty.decode`. -/
  def decodeTupleFields (T : Type) [Target T] {Prov : Type} [BEq Prov]
      (bytes : SpecList (AbstractByte Prov)) :
      (fields : List (Offset × Ty)) → OptionM PanicSig (List (Value Prov))
    | [] => pure []
    | (offset, fty) :: rest => do
      let lay ← liftM (fty.layout T)
      let fsize ← liftM (lay.expectSize "WF ensures all sized tuple fields are sized")
      let subslice ← liftM (bytes.subsliceWithLengthM offset.bytes fsize.bytes)
      let v ← Ty.decode T fty subslice
      let vs ← decodeTupleFields T bytes rest
      return v :: vs
  termination_by fields => (sizeOf fields, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first
      | (apply Prod.Lex.left; simp_wf; omega)
      | (apply Prod.Lex.right; simp_wf; omega)

  /-- Decode array elements sequentially for `Ty.decode`. -/
  def decodeArrayElems (T : Type) [Target T] {Prov : Type} [BEq Prov]
      (bytes : SpecList (AbstractByte Prov)) (elem : Ty) (elem_size : Size)
      (idx : Nat) : (remaining : Nat) → OptionM PanicSig (List (Value Prov))
    | 0 => pure []
    | remaining + 1 => do
      let elem_bytes ← liftM
        (bytes.subsliceWithLengthM (Int.ofNat idx * elem_size.bytes) elem_size.bytes)
      let v ← Ty.decode T elem elem_bytes
      let vs ← decodeArrayElems T bytes elem elem_size (idx + 1) remaining
      return v :: vs
  termination_by remaining => (sizeOf elem, remaining)
  decreasing_by all_goals (apply Prod.Lex.right; omega)
end

mutual
  /-- Encode a well-formed MiniRust value into bytes according to `self`
  (`spec/lang/representation.md`). -/
  def encode (T : Type) [Target T] {Prov : Type}
      (self : Ty) (val : Value Prov) : PanicM (SpecList (AbstractByte Prov)) := do
    match self with
    | .Bool =>
      let .Bool b := val | specPanic "encode of Type::Bool called with non-Bool value"
      return [.Init (if b then 1 else 0) none]
    | .Int int_ty =>
      let .Int i := val | specPanic "encode of Type::Int called with non-Int value"
      encodeIntBytes T int_ty i
    | .Ptr ptr_type =>
      let .Ptr ptr := val | specPanic "val is WF for a pointer"
      match ← ptr_type.asWidePair T with
      | some (.Tuple _ head _) =>
        let (total_end, _) := head.headSizeAndAlign
        let meta_data_value ← ptr_type.metaKind.encodeAsValue ptr.metadata
        encodeWidePtr T ptr_type total_end ptr.thin_pointer meta_data_value
      | some _ => specPanic "as_wide_pair always returns a tuple type"
      | none =>
        assertM ptr.metadata.isNone "ptr_type and value have mismatching metadata"
        encodePtr T ptr.thin_pointer
    | .PatternedPrim ty _ =>
      Ty.encode T ty val
    | .Tuple sized_fields sized_head_layout unsized_field =>
      assertM unsized_field.isNone "encode of Type::Tuple with unsized field"
      let (size, _) := sized_head_layout.headSizeAndAlign
      let .Tuple values := val | specPanic "encode of Type::Tuple called with non-Tuple value"
      assertM (SpecList.len values == SpecList.len sized_fields)
        "encode of Type::Tuple: values/fields length mismatch"
      let initBytes := List.replicate size.bytesNat (AbstractByte.Uninit : AbstractByte Prov)
      encodeTupleFields T sized_fields values initBytes
    | .Array elem count =>
      let .Tuple values := val | specPanic "encode of Type::Array called with non-Tuple value"
      assertM (SpecList.len values == count) "encode of Type::Array: element count mismatch"
      let lay ← elem.layout T
      let elem_size ← lay.expectSize "WF ensures array element is sized"
      encodeArrayElems T elem elem_size values
    | .Union _ chunks size _ =>
      let .Union chunk_data := val
        | specPanic "encode of Type::Union called with non-Union value"
      assertM (SpecList.len chunk_data == chunks.len) "encode of Type::Union: chunk count mismatch"
      let mut bytes := List.replicate size.bytesNat (AbstractByte.Uninit : AbstractByte Prov)
      for ((offset, csize), data) in chunks.zip chunk_data do
        assertM (csize.bytes == SpecList.len data)
          "encode of Type::Union: chunk byte length mismatch"
        bytes ← SpecList.writeSubsliceAtIndexM bytes offset.bytes data
      return bytes
    | .Enum variants _ _ _ _ =>
      let .Variant discriminant data := val
        | specPanic "encode of Type::Enum called with non-Variant value"
      match hvar : variants.get discriminant with
      | none => specPanic "Map::index_at: missing key"
      | some ⟨vty, vtagger⟩ =>
        have _hlt := SpecMap.get_sizeOf_lt variants discriminant hvar
        let bytes0 ← Ty.encode T vty data
        let ((), bytes1) ← StateT.run (encodeDiscriminant T (fun offset value_bytes => do
          let cur : SpecList (AbstractByte Prov) ← get
          let next ← liftM (SpecList.writeSubsliceAtIndexM cur offset.bytes value_bytes)
          set next) vtagger) bytes0
        return bytes1
    | .Slice _ => specPanic "encode of Type::Slice"
    | .TraitObject _ => specPanic "encode of Type::TraitObject"
  termination_by (sizeOf self, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first
      | (apply Prod.Lex.left; simp_wf; omega)
      | (apply Prod.Lex.right; simp_wf; omega)

  /-- Encode tuple fields left-to-right into a byte buffer for `Ty.encode`. -/
  def encodeTupleFields (T : Type) [Target T] {Prov : Type} :
      (fields : List (Offset × Ty)) → List (Value Prov) → SpecList (AbstractByte Prov) →
      PanicM (SpecList (AbstractByte Prov))
    | [], [], bytes => pure bytes
    | (offset, fty) :: restFields, value :: restVals, bytes => do
      let enc ← Ty.encode T fty value
      let bytes' ← SpecList.writeSubsliceAtIndexM bytes offset.bytes enc
      encodeTupleFields T restFields restVals bytes'
    | _, _, _ => specPanic "encode of Type::Tuple: values/fields length mismatch"
  termination_by fields _ _ => (sizeOf fields, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first
      | (apply Prod.Lex.left; simp_wf; omega)
      | (apply Prod.Lex.right; simp_wf; omega)

  /-- Encode array elements left-to-right for `Ty.encode`. -/
  def encodeArrayElems (T : Type) [Target T] {Prov : Type}
      (elem : Ty) (elem_size : Size) : (values : List (Value Prov)) →
      PanicM (SpecList (AbstractByte Prov))
    | [] => pure []
    | value :: rest => do
      let bytes ← Ty.encode T elem value
      assertM (SpecList.len bytes == elem_size.bytes)
        "encode of Type::Array: element byte length mismatch"
      let restBytes ← encodeArrayElems T elem elem_size rest
      return bytes ++ restBytes
  termination_by values => (sizeOf elem, sizeOf values)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

end Ty

end

end MiniRust
