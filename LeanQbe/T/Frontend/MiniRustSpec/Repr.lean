/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Core

/-!
# Curated MiniRust Byte Representation (`MiniRustSpec.Repr`)

Minimal, trusted curation of `minirust-lean/tcb/MiniRustSpec/Lang/Representation.lean`:
- `decodePtr` (thin pointer byte decoding with per-byte `ProvenanceFrag`).
- `evalDiscriminator` (enum `Discriminator` decision tree).
- `encodeVal` / `decodeVal` for scalars (`Int`, `Bool`, thin `Ptr`, `PatternedPrim`) and
  aggregates (`Tuple`, `Array`, `Enum`).

Note: `encodeVal`/`decodeVal`/`evalDiscriminator` use structural fuel `64` (sufficient for all
realistic type nesting depths; upstream `Representation.lean` uses `sizeOf` recursion).
Zero compiler- or Kraken-specific helpers live in this file.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr

@[expose] public section

/-! ## 1. Primitive Byte Codecs (`decodePtr`, `encodeIntPure`, `applyEnumTagger`) -/

def liftOpt {E : EffectSig} {α : Type} (o : Option α) : OptionM E α :=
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

/-- Pure integer byte encoder returning `Option (SpecList (AbstractByte Prov))`. -/
def encodeIntPure (T : Type) [Target T] {Prov : Type} (it : IntType) (x : Int) :
    Option (SpecList (AbstractByte Prov)) :=
  ((Target.endianness T).encode it.signed it.size x).map (fun bs => bs.map fun b => .Init b none)

/-- Apply enum variant tagger writes to an encoded payload byte buffer. -/
def applyEnumTagger (T : Type) [Target T] {Prov : Type} :
    List (Offset × (IntType × Int)) →
    SpecList (AbstractByte Prov) → Option (SpecList (AbstractByte Prov))
  | [], buf => some buf
  | (off, (tagTy, tagVal)) :: ts, buf => do
      let tbs ← encodeIntPure T tagTy tagVal
      if off.bytesNat + tbs.length ≤ buf.length then
        applyEnumTagger T ts
          (buf.take off.bytesNat ++ tbs ++ buf.drop (off.bytesNat + tbs.length))
      else none

/-- Fuel-bounded `Discriminator` evaluator matching upstream `decodeDiscriminant`. -/
def evalDiscriminatorAux (T : Type) [Target T] {Prov : Type}
    (bytes : SpecList (AbstractByte Prov)) : Nat → Discriminator → Option Int
  | 0, _ => none
  | _ + 1, .Known d => some d
  | _ + 1, .Invalid => none
  | fuel + 1, .Branch off vty fallback children =>
      if off.bytesNat + vty.size.bytesNat ≤ bytes.length then
        let slice := (bytes.drop off.bytesNat).take vty.size.bytesNat
        match slice.mapM AbstractByte.data with
        | none => none
        | some bs =>
            match runPanic ((Target.endianness T).decode vty.signed bs) with
            | .ok val =>
                match children.entries.find? (fun ((lo, hi), _) => lo ≤ val && val < hi) with
                | some (_, child) => evalDiscriminatorAux T bytes fuel child
                | none => evalDiscriminatorAux T bytes fuel fallback
            | .error _ => none
      else none

def evalDiscriminator (T : Type) [Target T] {Prov : Type}
    (bytes : SpecList (AbstractByte Prov)) (d : Discriminator) : Option Int :=
  evalDiscriminatorAux T bytes 64 d

/-! ## 2. Value Encoding & Decoding (`encodeVal`, `decodeVal`) -/

/-- Fuel-bounded total `encodeVal` for `MiniRustSpec.Ty` (matching upstream `Ty.encode` on
scalars, tuples, arrays, and enums). -/
def encodeValAux (T : Type) [Target T] {Prov : Type} :
    Nat → Ty → Value Prov → Option (SpecList (AbstractByte Prov))
  | 0, _, _ => none
  | _ + 1, .Int it, .Int x => encodeIntPure T it x
  | _ + 1, .Bool, .Bool b => some [.Init (if b then 1 else 0) none]
  | _ + 1, .Ptr p, .Ptr ptr =>
      if p.metaKind == .None && ptr.metadata.isNone then
        ((Target.endianness T).encode .Unsigned (Target.ptrSize T) ptr.thin_pointer.addr).map
          (fun bs => SpecList.mapWithIdx bs fun i b =>
            .Init b (ptr.thin_pointer.provenance.map (fun prov => ⟨prov, i⟩)))
      else none
  | fuel + 1, .PatternedPrim ty _, v => encodeValAux T fuel ty v
  | fuel + 1, .Tuple fields head none, .Tuple vs =>
      if fields.length != vs.length then none
      else
        let (sz, _) := head.headSizeAndAlign
        let init : SpecList (AbstractByte Prov) := List.replicate sz.bytesNat .Uninit
        let rec goFields : List (Offset × Ty) → List (Value Prov) →
            SpecList (AbstractByte Prov) → Option (SpecList (AbstractByte Prov))
          | [], [], buf => some buf
          | (off, fty) :: fs, v :: rest, buf => do
              let fbs ← encodeValAux T fuel fty v
              if off.bytesNat + fbs.length ≤ buf.length then
                goFields fs rest
                  (buf.take off.bytesNat ++ fbs ++ buf.drop (off.bytesNat + fbs.length))
              else none
          | _, _, _ => none
        goFields fields vs init
  | fuel + 1, .Array elem count, .Tuple vs =>
      if Int.ofNat vs.length != count then none
      else
        let rec goElems : List (Value Prov) → Option (SpecList (AbstractByte Prov))
          | [] => some []
          | v :: rest => do
              let bs ← encodeValAux T fuel elem v
              let rbs ← goElems rest
              some (bs ++ rbs)
        goElems vs
  | fuel + 1, .Enum variants _ _ sz _, .Variant disc data => do
      let vinfo ← variants.get disc
      let payloadBytes ← encodeValAux T fuel vinfo.ty data
      if payloadBytes.length != sz.bytesNat then none
      else applyEnumTagger T vinfo.tagger.entries payloadBytes
  | _ + 1, _, _ => none

/-- Pure total `encodeVal` with structural fuel `64`. -/
def encodeVal (T : Type) [Target T] {Prov : Type} (ty : Ty) (v : Value Prov) :
    Option (SpecList (AbstractByte Prov)) :=
  encodeValAux T 64 ty v

/-- Fuel-bounded total `decodeVal` for `MiniRustSpec.Ty` (matching upstream `Ty.decode` on
scalars, tuples, arrays, and enums). -/
def decodeValAux (T : Type) [Target T] {Prov : Type} [BEq Prov] :
    Nat → Ty → SpecList (AbstractByte Prov) → Option (Value Prov)
  | 0, _, _ => none
  | _ + 1, .Int it, bytes =>
      if bytes.length != it.size.bytesNat then none
      else
        match bytes.mapM AbstractByte.data with
        | none => none
        | some bs =>
            match runPanic ((Target.endianness T).decode it.signed bs) with
            | .ok x => if it.canRepresent x then some (.Int x) else none
            | .error _ => none
  | _ + 1, .Bool, bytes =>
      match bytes with
      | [.Init b _] =>
          if b == 0 then some (.Bool false)
          else if b == 1 then some (.Bool true)
          else none
      | _ => none
  | _ + 1, .Ptr p, bytes =>
      if p.metaKind != .None then none
      else
        match runPanic (decodePtr T bytes).run with
        | .ok (some tp) => some (.Ptr (tp.widen none))
        | _ => none
  | fuel + 1, .PatternedPrim ty pat, bytes => do
      let v ← decodeValAux T fuel ty bytes
      match pat, v with
      | .PatternedInt niches, .Int x =>
          if niches.any (fun (lo, hi) => lo ≤ x && x < hi) then none else some v
      | .PatternedPtrNonNull, .Ptr ptr =>
          if ptr.thin_pointer.addr == 0 then none else some v
      | _, _ => none
  | fuel + 1, .Tuple fields head none, bytes =>
      let (sz, _) := head.headSizeAndAlign
      if bytes.length != sz.bytesNat then none
      else
        let rec goFields : List (Offset × Ty) → Option (List (Value Prov))
          | [] => some []
          | (off, fty) :: fs => do
              let lay ← fty.layout? T
              match lay with
              | .Sized fsz _ =>
                  if off.bytesNat + fsz.bytesNat ≤ bytes.length then
                    let slice := (bytes.drop off.bytesNat).take fsz.bytesNat
                    let v ← decodeValAux T fuel fty slice
                    let rest ← goFields fs
                    some (v :: rest)
                  else none
              | _ => none
        (goFields fields).map Value.Tuple
  | fuel + 1, .Array elem count, bytes =>
      if count < 0 then none
      else
        match elem.layout? T with
        | some (.Sized esz _) =>
            let n := count.toNat
            if bytes.length != esz.bytesNat * n then none
            else
              let rec goElems (k : Nat) (rem : SpecList (AbstractByte Prov)) :
                  Option (List (Value Prov)) :=
                match k with
                | 0 => some []
                | k' + 1 => do
                    let v ← decodeValAux T fuel elem (rem.take esz.bytesNat)
                    let rest ← goElems k' (rem.drop esz.bytesNat)
                    some (v :: rest)
              (goElems n bytes).map Value.Tuple
        | _ => none
  | fuel + 1, .Enum variants _ discTree sz _, bytes => do
      if bytes.length != sz.bytesNat then none
      let disc ← evalDiscriminatorAux T bytes fuel discTree
      let vinfo ← variants.get disc
      let data ← decodeValAux T fuel vinfo.ty bytes
      some (.Variant disc data)
  | _ + 1, _, _ => none

/-- Pure total `decodeVal` with structural fuel `64`. -/
def decodeVal (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (ty : Ty) (bytes : SpecList (AbstractByte Prov)) : Option (Value Prov) :=
  decodeValAux T 64 ty bytes

end

/-! ## 3. Kernel-Checked Round-Trip Sanity Lemmas -/

public section

theorem encodeVal_bool_true :
    encodeVal X86_64 (Prov := BasicProv) .Bool (.Bool true) =
      some [.Init 1 none] := by
  simp [encodeVal, encodeValAux]

theorem decodeVal_bool_true :
    decodeVal X86_64 (Prov := BasicProv) .Bool [.Init 1 none] =
      some (.Bool true) := by
  simp [decodeVal, decodeValAux]

theorem encodeVal_u8_42 :
    encodeVal X86_64 (Prov := BasicProv) (.Int IntType.U8) (.Int 42) =
      some [.Init 42 none] := by
  simp [encodeVal, encodeValAux, encodeIntPure, IntType.U8, Target.endianness,
    Endianness.encode, SpecInt.inBounds, SpecInt.bringInBounds, Size.fromBytesConst,
    Size.isZero, SpecInt.shrNat]
  exact ⟨rfl, rfl⟩

theorem decodeVal_u8_42 :
    decodeVal X86_64 (Prov := BasicProv) (.Int IntType.U8) [.Init 42 none] =
      some (.Int 42) := by
  simp [decodeVal, decodeValAux, IntType.U8, IntType.canRepresent,
    SpecInt.inBounds, SpecInt.bringInBounds, Size.fromBytesConst, Size.bytesNat, Size.isZero,
    AbstractByte.data, Target.endianness, Endianness.decode, runPanic, unwrapOptM]
  rfl

end

end LeanQbe.T.Frontend.MiniRustSpec
