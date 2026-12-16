/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base

/-!
# Pure BoringSSL `CBS` & `CBB` Bytestring Reference (`BoringSsl.Ref.Bytestring`)

Pure mathematical specification of BoringSSL `CBS` (cursor over big-endian wire bytes) and
fixed-capacity `CBB` with optional child length framing (`crypto/bytestring/{cbs,cbb}.cc`).
Satisfies `[P-Ref]` purity (`0` theorems/tactics, `0` `Spec`/`Proof`/`Src`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref

@[expose] public section

/-! ## 1. `CbsSpec` (`crypto/bytestring/cbs.cc`) -/

/-- Pure specification of BoringSSL `CBS` (cursor over big-endian wire bytes). -/
structure CbsSpec where
  data : List UInt8
  deriving DecidableEq, Repr

def CbsSpec.init (bs : List UInt8) : CbsSpec := ⟨bs⟩

def CbsSpec.len (s : CbsSpec) : Nat := s.data.length

def CbsSpec.getU8 (s : CbsSpec) : Option (UInt8 × CbsSpec) :=
  match s.data with
  | b0 :: rest => some (b0, ⟨rest⟩)
  | [] => none

def CbsSpec.getU16 (s : CbsSpec) : Option (UInt16 × CbsSpec) :=
  match s.data with
  | b0 :: b1 :: rest =>
    some (UInt16.ofNat (b0.toNat * 256 + b1.toNat), ⟨rest⟩)
  | _ => none

def CbsSpec.getU24 (s : CbsSpec) : Option (UInt32 × CbsSpec) :=
  match s.data with
  | b0 :: b1 :: b2 :: rest =>
    some (UInt32.ofNat (b0.toNat * 65536 + b1.toNat * 256 + b2.toNat), ⟨rest⟩)
  | _ => none

def CbsSpec.getBytes (s : CbsSpec) (n : Nat) : Option (CbsSpec × CbsSpec) :=
  if n ≤ s.data.length then some (⟨s.data.take n⟩, ⟨s.data.drop n⟩) else none

def CbsSpec.getU8LenPrefixed (s : CbsSpec) : Option (CbsSpec × CbsSpec) :=
  match s.getU8 with
  | none => none
  | some (n, rest) => rest.getBytes n.toNat

def CbsSpec.getU16LenPrefixed (s : CbsSpec) : Option (CbsSpec × CbsSpec) :=
  match s.getU16 with
  | none => none
  | some (n, rest) => rest.getBytes n.toNat

def CbsSpec.getU24LenPrefixed (s : CbsSpec) : Option (CbsSpec × CbsSpec) :=
  match s.getU24 with
  | none => none
  | some (n, rest) => rest.getBytes n.toNat

/-! ## 2. `CbbSpec` (`crypto/bytestring/cbb.cc`) -/

/-- Pure specification of BoringSSL fixed-capacity `CBB` with optional child length framing
(`pendingChild? = some (offset, lenLen)` where `lenLen ∈ {1, 2, 3}`). -/
structure CbbSpec where
  buf : List UInt8
  cap : Nat
  err : Bool
  pendingChild? : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

def CbbSpec.initFixed (cap : Nat) : CbbSpec :=
  { buf := [], cap := cap, err := false, pendingChild? := none }

/-- Append `data` to `CbbSpec`: fails closed when an unclosed child exists, `err` is set, or
`data.length > cap - buf.length` (setting sticky `err := true` on capacity overflow). -/
def CbbSpec.addBytes (c : CbbSpec) (data : List UInt8) : Bool × CbbSpec :=
  if c.pendingChild?.isSome || c.err then (false, c)
  else if data.length > c.cap - c.buf.length then
    (false, { c with err := true })
  else
    (true, { c with buf := c.buf ++ data })

def CbbSpec.addU8 (c : CbbSpec) (v : UInt8) : Bool × CbbSpec :=
  c.addBytes [v]

def CbbSpec.addU16 (c : CbbSpec) (v : UInt16) : Bool × CbbSpec :=
  c.addBytes (encodeU16BE v.toNat)

def CbbSpec.addU24 (c : CbbSpec) (v : UInt32) : Bool × CbbSpec :=
  c.addBytes (encodeU24BE v.toNat)

/-- Open a length-prefixed child frame reserving `lenLen` (`1`, `2`, or `3`) length bytes. -/
def CbbSpec.openChild (c : CbbSpec) (lenLen : Nat) : Bool × CbbSpec :=
  if c.pendingChild?.isSome || c.err || (lenLen != 1 && lenLen != 2 && lenLen != 3) then
    (false, c)
  else if lenLen > c.cap - c.buf.length then
    (false, { c with err := true })
  else
    let off := c.buf.length
    (true, { c with
      buf := c.buf ++ List.replicate lenLen 0
      pendingChild? := some (off, lenLen) })

/-- Append bytes inside an active child frame (setting `err := true` on overflow). -/
def CbbSpec.childAddBytes (c : CbbSpec) (data : List UInt8) : Bool × CbbSpec :=
  if c.err || c.pendingChild?.isNone then (false, c)
  else if data.length > c.cap - c.buf.length then
    (false, { c with err := true })
  else
    (true, { c with buf := c.buf ++ data })

/-- Flush an active child frame, backpatching its big-endian length header. -/
def CbbSpec.flush (c : CbbSpec) : Bool × CbbSpec :=
  if c.err then (false, c)
  else match c.pendingChild? with
  | none => (true, c)
  | some (off, lenLen) =>
    if off + lenLen > c.buf.length then (false, { c with err := true })
    else
      let payloadLen := c.buf.length - (off + lenLen)
      if payloadLen ≥ 256 ^ lenLen then (false, { c with err := true })
      else
        let hdr :=
          if lenLen == 1 then [UInt8.ofNat payloadLen]
          else if lenLen == 2 then encodeU16BE payloadLen
          else encodeU24BE payloadLen
        let buf' := c.buf.take off ++ hdr ++ c.buf.drop (off + lenLen)
        (true, { c with buf := buf', pendingChild? := none })

def CbbSpec.addU8LenPrefixed (c : CbbSpec) (data : List UInt8) : Bool × CbbSpec :=
  let (ok1, c1) := c.openChild 1
  if !ok1 then (false, c1)
  else
    let (ok2, c2) := c1.childAddBytes data
    if !ok2 then (false, c2) else c2.flush

def CbbSpec.addU16LenPrefixed (c : CbbSpec) (data : List UInt8) : Bool × CbbSpec :=
  let (ok1, c1) := c.openChild 2
  if !ok1 then (false, c1)
  else
    let (ok2, c2) := c1.childAddBytes data
    if !ok2 then (false, c2) else c2.flush

def CbbSpec.addU24LenPrefixed (c : CbbSpec) (data : List UInt8) : Bool × CbbSpec :=
  let (ok1, c1) := c.openChild 3
  if !ok1 then (false, c1)
  else
    let (ok2, c2) := c1.childAddBytes data
    if !ok2 then (false, c2) else c2.flush

def CbbSpec.finish (c : CbbSpec) : Option (List UInt8) :=
  if c.pendingChild?.isSome || c.err then none else some c.buf

end

end LeanQbe.T.Examples.BoringSsl.Ref
