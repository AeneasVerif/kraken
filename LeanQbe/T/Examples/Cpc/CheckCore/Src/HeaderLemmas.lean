/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
public import LeanQbe.T.Examples.Cpc.Wire.Decode
import Init.Omega

/-!
# `c0_record_bytes!` ↔ `Cpc.Wire.Format` Equivalence Bridges (`Cpc.CheckCore.Src.HeaderLemmas`)

Byte-serialization equivalence theorems (`<= std3`) split out of `Cpc.CheckCore.Src.Header` so
that `meta import Cpc.CheckCore.Src.Header` in C0 translation units pulls zero proof transitives
(`[M1]` / `[M4]` clean).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src

open LeanQbe.T
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.Wire

public section

/-- `Int.toBytes 4 v.toInt` matches `Wire.u32ToBytesLE (UInt32.ofBitVec v)` identically. -/
theorem int_toBytes4_eq_u32ToBytesLE (v : BitVec 32) :
    Int.toBytes 4 v.toInt = u32ToBytesLE (UInt32.ofBitVec v) := by
  rw [toBytes4_bv32]
  dsimp only [u32ToBytesLE]
  have hbyte (s : Nat) (hlt : s < 32) :
      UInt8.ofNat ((v.toNat >>> s) % 256) = ((UInt32.ofBitVec v) >>> s.toUInt32).toUInt8 := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    have hs : (s.toUInt32.toBitVec % 32).toNat = s := by
      change (s % 4294967296) % 32 = s
      omega
    rw [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq']
    dsimp only [UInt32.ofBitVec]
    rw [hs, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight]
    omega
  have h0 : UInt8.ofNat (v.toNat % 256) = (UInt32.ofBitVec v).toUInt8 := by
    have h := hbyte 0 (by decide)
    simpa using h
  rw [h0, hbyte 8 (by decide), hbyte 16 (by decide), hbyte 24 (by decide)]
  rfl

theorem CpcRawRec.toWire_toBytesLE (r : CpcRawRec) :
    r.toWire.toBytesLE = r.toBytes := by
  rcases r with ⟨w0, w1, w2, w3⟩
  unfold CpcRawRec.toWire RawRecord.toBytesLE CpcRawRec.toBytes
  simp only [← int_toBytes4_eq_u32ToBytesLE, List.append_assoc]

theorem CpcRawRec.ofBytesLE?_toBytes (r : CpcRawRec) :
    RawRecord.ofBytesLE? r.toBytes = some r.toWire := by
  rw [← r.toWire_toBytesLE, RawRecord.ofBytesLE?_toBytesLE]

theorem CpcSortRec.ofBytesLE?_toBytes (r : CpcSortRec) :
    SortRec.ofBytesLE? r.toBytes = r.toWire? := by
  rcases r with ⟨s, k, a, b⟩
  have hraw : CpcSortRec.toBytes ⟨s, k, a, b⟩ =
      (CpcRawRec.mk s k a b).toBytes := rfl
  rw [hraw, SortRec.ofBytesLE?, CpcRawRec.ofBytesLE?_toBytes]
  rfl

theorem CpcSymRec.ofBytesLE?_toBytes (r : CpcSymRec) :
    SymRec.ofBytesLE? r.toBytes = r.toWire? := by
  rcases r with ⟨s, ka, rs, off⟩
  have hraw : CpcSymRec.toBytes ⟨s, ka, rs, off⟩ =
      (CpcRawRec.mk s ka rs off).toBytes := rfl
  rw [hraw, SymRec.ofBytesLE?, CpcRawRec.ofBytesLE?_toBytes]
  rfl

theorem CpcNodeRec.ofBytesLE?_toBytes (r : CpcNodeRec) :
    NodeRec.ofBytesLE? r.toBytes = r.toWire? := by
  rcases r with ⟨a0, a1, opAr, sid⟩
  have hraw : CpcNodeRec.toBytes ⟨a0, a1, opAr, sid⟩ =
      (CpcRawRec.mk a0 a1 opAr sid).toBytes := rfl
  rw [hraw, NodeRec.ofBytesLE?, CpcRawRec.ofBytesLE?_toBytes]
  rfl

theorem CpcStepHdr.toWire_toBytesLE (s : CpcStepHdr) :
    s.toWire.toBytesLE = s.toBytes := by
  rcases s with ⟨w0, w1, w2, w3⟩
  have hraw : CpcStepHdr.toBytes ⟨w0, w1, w2, w3⟩ = (CpcRawRec.mk w0 w1 w2 w3).toBytes := rfl
  rw [hraw, StepHeader.toBytesLE, CpcStepHdr.toWire, stepHeader_toRaw_ofRaw]
  exact CpcRawRec.toWire_toBytesLE ⟨w0, w1, w2, w3⟩

theorem CpcStepHdr.ofBytesLE?_toBytes (s : CpcStepHdr) :
    StepHeader.ofBytesLE? s.toBytes = some s.toWire := by
  rw [← s.toWire_toBytesLE, StepHeader.ofBytesLE?_toBytesLE]

theorem CpcScopeEntry.toWire_toBytesLE (e : CpcScopeEntry) :
    e.toWire.toBytesLE = e.toBytes := by
  rcases e with ⟨h, s⟩
  unfold CpcScopeEntry.toWire ScopeEntry.toBytesLE CpcScopeEntry.toBytes
  simp only [← int_toBytes4_eq_u32ToBytesLE]

theorem CpcProbHdr.toWire_toBytes (h : CpcProbHdr) :
    encodeChunks u32ToBytesLE h.toWire.toWords.toList = h.toBytes := by
  rcases h with ⟨m, v, ns, ny, nn, np, nl, na, nle, ndt, pb, rb, r0, r1, r2, r3⟩
  rw [encodeChunks_eq_spec]
  unfold CpcProbHdr.toWire ProbHeader.toWords CpcProbHdr.toBytes
  simp only [encodeChunksSpec, ← int_toBytes4_eq_u32ToBytesLE,
    List.append_nil, List.append_assoc]

theorem CpcCertHdr.toWire_toBytes (h : CpcCertHdr) :
    encodeChunks u32ToBytesLE h.toWire.toWords.toList = h.toBytes := by
  rcases h with ⟨m, v, ns, ny, nn, np, nl, nst, sw, md, sb, ab, r0, r1, r2, r3⟩
  rw [encodeChunks_eq_spec]
  unfold CpcCertHdr.toWire CertHeader.toWords CpcCertHdr.toBytes
  simp only [encodeChunksSpec, ← int_toBytes4_eq_u32ToBytesLE,
    List.append_nil, List.append_assoc]

theorem CpcRomHdr.toWire_toBytes (h : CpcRomHdr) :
    encodeChunks u32ToBytesLE h.toWire.toWords.toList = h.toBytes := by
  rcases h with ⟨m, v, nr, cw⟩
  rw [encodeChunks_eq_spec]
  unfold CpcRomHdr.toWire RomHeader.toWords CpcRomHdr.toBytes
  simp only [encodeChunksSpec, ← int_toBytes4_eq_u32ToBytesLE,
    List.append_nil, List.append_assoc]

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src
