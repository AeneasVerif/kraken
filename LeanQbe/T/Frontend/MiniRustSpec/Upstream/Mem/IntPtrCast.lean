/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.Pointer

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

/-- State of the integer-pointer cast subsystem tracking exposed provenances
(`spec/mem/intptrcast.md`). -/
structure IntPtrCast (Prov : Type) where
  exposed : SpecSet Prov
  deriving Repr, BEq

instance {Prov : Type} : Inhabited (IntPtrCast Prov) := ⟨⟨SpecSet.empty⟩⟩

namespace IntPtrCast

def new {Prov : Type} : IntPtrCast Prov :=
  { exposed := SpecSet.empty }

def expose {Prov : Type} [Ord Prov] (self : IntPtrCast Prov) (ptr : ThinPointer Prov) :
    IntPtrCast Prov :=
  match ptr.provenance with
  | some provenance => { exposed := self.exposed.insert provenance }
  | none => self

def int2ptr {Prov : Type} [Ord Prov] (self : IntPtrCast Prov) (addr : Int) :
    NdResultM Prov (ThinPointer Prov) := do
  let provenance ← liftM <| predictOptProv fun prov =>
    match prov with
    | none => true
    | some p => self.exposed.contains p
  return { addr := addr, provenance := provenance }

end IntPtrCast

end

end MiniRust
