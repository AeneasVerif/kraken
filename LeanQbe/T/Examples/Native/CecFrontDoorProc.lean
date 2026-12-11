/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Notation
public import LeanQbe.T.Examples.Cec.FrontDoor.Link
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
import LeanQbe.T.Examples.Native.CecProc
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free Verified `CecFrontDoor` Procedure (`LeanQbe.T.Examples.Native.CecFrontDoorProc`)

Portable, ISA-free (`0` Amd64 / Arm64 / Build imports, `<= std3`) QBE-IR AIGER-pair checker
(`cec_fd_check_bytes` linking `cecFrontDoorLinkedMod` with `0` new C0 proofs):
- `encodeFdPairPack` / `parseFdPairPack`: canonical `FDP1` wire pack `(aig0Bs, aig1Bs, rmapBs)`.
- `cecFdUnit`, `cecFdInterpRealization` (`@[interp_realization]`), `cecFdInterpRealizationOfChunks`.
- `cecFdAbi`, `cecFdDom` (O(1) `nativeArenaDom`), `cecFdPost`, `cecFdProc`, `cecFdProc_sound`.
- One-shot combinational (`L = 0` → `∀ iv, g0.evalComb iv = g1.evalComb iv`) & 1-step sequential
  (`TraceEquiv` / `MiterNonEquiv`) bridges over `.Post`, `.Returns`, `SizedBytes`, and `.interp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.CecFrontDoorProc

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
open LeanQbe.T.Examples.Cec.FrontDoor.Link LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.Bedrock2.Test

/-! ## 1. `FDP1` Input Pack Wire Format & Round-Trip -/

/-- Little-endian `"FDP1"` magic (`0x31504446`) + version `1` packed as `u64` (`5122311238`). -/
@[expose] public def fdPackMagicVer64 : BitVec 64 := 0x0000000131504446#64

/-- Encode a `BitVec 64` into `8` little-endian bytes. -/
@[expose] public def fdPackWr64 (v : BitVec 64) : List UInt8 :=
  [ UInt8.ofBitVec (v.setWidth 8), UInt8.ofBitVec ((v >>> 8).setWidth 8),
    UInt8.ofBitVec ((v >>> 16).setWidth 8), UInt8.ofBitVec ((v >>> 24).setWidth 8),
    UInt8.ofBitVec ((v >>> 32).setWidth 8), UInt8.ofBitVec ((v >>> 40).setWidth 8),
    UInt8.ofBitVec ((v >>> 48).setWidth 8), UInt8.ofBitVec ((v >>> 56).setWidth 8) ]

/-- Decode `8` little-endian bytes at byte offset `off` into a `BitVec 64`. -/
@[expose] public def fdPackRd64 (bs : List UInt8) (off : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (bs.getD off 0).toNat |||
  (BitVec.ofNat 64 (bs.getD (off + 1) 0).toNat <<< 8) |||
  (BitVec.ofNat 64 (bs.getD (off + 2) 0).toNat <<< 16) |||
  (BitVec.ofNat 64 (bs.getD (off + 3) 0).toNat <<< 24) |||
  (BitVec.ofNat 64 (bs.getD (off + 4) 0).toNat <<< 32) |||
  (BitVec.ofNat 64 (bs.getD (off + 5) 0).toNat <<< 40) |||
  (BitVec.ofNat 64 (bs.getD (off + 6) 0).toNat <<< 48) |||
  (BitVec.ofNat 64 (bs.getD (off + 7) 0).toNat <<< 56)

/-- Pack `(aig0Bs, aig1Bs, rmapBs)` into a self-delimiting `FDP1` buffer (`32`-byte header). -/
@[expose] public def encodeFdPairPack (aig0Bs aig1Bs rmapBs : List UInt8) : List UInt8 :=
  fdPackWr64 fdPackMagicVer64 ++ fdPackWr64 (BitVec.ofNat 64 aig0Bs.length) ++
  fdPackWr64 (BitVec.ofNat 64 aig1Bs.length) ++ fdPackWr64 (BitVec.ofNat 64 rmapBs.length) ++
  aig0Bs ++ aig1Bs ++ rmapBs

/-- Parse an `FDP1` wire buffer into `(aig0Bs, aig1Bs, rmapBs)`. -/
@[expose] public def parseFdPairPack (bs : List UInt8) :
    Option (List UInt8 × List UInt8 × List UInt8) :=
  if bs.length < 32 then none else if fdPackRd64 bs 0 != fdPackMagicVer64 then none
  else
    let l0 := (fdPackRd64 bs 8).toNat; let l1 := (fdPackRd64 bs 16).toNat
    let l2 := (fdPackRd64 bs 24).toNat; let body := bs.drop 32
    if l0 + l1 + l2 != body.length then none
    else let rest1 := body.drop l0; some (body.take l0, rest1.take l1, rest1.drop l1)

private theorem fdPackWr64_length (v : BitVec 64) : (fdPackWr64 v).length = 8 := rfl

/-- Exact O(1) byte length of `encodeFdPairPack` (`32 + |aig0| + |aig1| + |rmap|`). -/
public theorem encodeFdPairPack_length (aig0Bs aig1Bs rmapBs : List UInt8) :
    (encodeFdPairPack aig0Bs aig1Bs rmapBs).length =
      32 + aig0Bs.length + aig1Bs.length + rmapBs.length := by
  unfold encodeFdPairPack; simp only [List.length_append, fdPackWr64_length]

private theorem getLsbD_byteLane (v : BitVec 64) (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (UInt8.ofBitVec ((v >>> (8 * k)).setWidth 8)).toNat <<< (8 * k)).getLsbD i =
      (decide (i / 8 = k) && v.getLsbD i) := by
  rw [BitVec.getLsbD_shiftLeft]; simp only [hi, decide_true, Bool.true_and]
  by_cases hdiv : i / 8 = k
  · have hnot : ¬ i < 8 * k := by omega
    simp only [hnot, decide_false, Bool.not_false, Bool.true_and, hdiv, decide_true,
      BitVec.getLsbD_ofNat, show i - 8 * k < 64 by omega, decide_true]
    change ((v >>> (8 * k)).setWidth 8).getLsbD (i - 8 * k) = v.getLsbD i
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    simp only [show i - 8 * k < 8 by omega, decide_true, Bool.true_and,
      show 8 * k + (i - 8 * k) = i by omega]
  · by_cases hlt : i < 8 * k
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, decide_eq_false hdiv]
    · have hnot : ¬ i - 8 * k < 8 := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hdiv, Bool.false_and,
        BitVec.getLsbD_ofNat, show i - 8 * k < 64 by omega, decide_true]
      change ((v >>> (8 * k)).setWidth 8).getLsbD (i - 8 * k) = false
      rw [BitVec.getLsbD_setWidth]
      simp only [decide_eq_false hnot, Bool.false_and]

private theorem lt8_add {off k len : Nat} (hoff : off + 8 ≤ len) (hk : k < 8) :
    off + k < len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hoff

private theorem fdPackRd64_wr64_at (v : BitVec 64) (bs : List UInt8) (off : Nat)
    (hoff : off + 8 ≤ bs.length)
    (hget : ∀ k (hk : k < 8), bs[off + k]'(lt8_add hoff hk) = (fdPackWr64 v)[k]'hk) :
    fdPackRd64 bs off = v := by
  have hgd : ∀ k (hk : k < 8), bs.getD (off + k) 0 = (fdPackWr64 v)[k]'hk := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt8_add hoff hk),
      Option.getD_some, hget k hk]
  have h0 := hgd 0 (by omega); have h1 := hgd 1 (by omega)
  have h2 := hgd 2 (by omega); have h3 := hgd 3 (by omega)
  have h4 := hgd 4 (by omega); have h5 := hgd 5 (by omega)
  have h6 := hgd 6 (by omega); have h7 := hgd 7 (by omega)
  simp only [Nat.add_zero] at h0; dsimp only [fdPackRd64]; rw [h0, h1, h2, h3, h4, h5, h6, h7]
  dsimp only [fdPackWr64, List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_or]
  have l0 := getLsbD_byteLane v 0 i hi; have l1 := getLsbD_byteLane v 1 i hi
  have l2 := getLsbD_byteLane v 2 i hi; have l3 := getLsbD_byteLane v 3 i hi
  have l4 := getLsbD_byteLane v 4 i hi; have l5 := getLsbD_byteLane v 5 i hi
  have l6 := getLsbD_byteLane v 6 i hi; have l7 := getLsbD_byteLane v 7 i hi
  simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero] at l0
  simp only [Nat.reduceMul] at l1 l2 l3 l4 l5 l6 l7
  rw [l0, l1, l2, l3, l4, l5, l6, l7]
  match hq : i / 8 with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases v.getLsbD i <;> rfl
  | _ + 8 => omega

private theorem fdPackRd64_append (v : BitVec 64) (pfx sfx : List UInt8) :
    fdPackRd64 (pfx ++ fdPackWr64 v ++ sfx) pfx.length = v := by
  have hw := fdPackWr64_length v
  refine fdPackRd64_wr64_at v _ pfx.length
    (by simp only [List.length_append, hw]; omega) (fun k hk => ?_)
  have hr : (pfx ++ (fdPackWr64 v ++ sfx))[pfx.length + k]'(by
      simp only [List.length_append, hw]; omega) = (fdPackWr64 v)[k]'hk := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact List.getElem_append_left (hw ▸ hk)
  simpa only [List.append_assoc] using hr

/-- Canonical `FDP1` round-trip whenever each payload length fits in `u64`. -/
public theorem parseFdPairPack_encodeFdPairPack {aig0Bs aig1Bs rmapBs : List UInt8}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64) :
    parseFdPairPack (encodeFdPairPack aig0Bs aig1Bs rmapBs) = some (aig0Bs, aig1Bs, rmapBs) := by
  let bs := encodeFdPairPack aig0Bs aig1Bs rmapBs
  let wM := fdPackWr64 fdPackMagicVer64; let w0 := fdPackWr64 (BitVec.ofNat 64 aig0Bs.length)
  let w1 := fdPackWr64 (BitVec.ofNat 64 aig1Bs.length)
  let w2 := fdPackWr64 (BitVec.ofNat 64 rmapBs.length)
  have hlen : bs.length = 32 + aig0Bs.length + aig1Bs.length + rmapBs.length :=
    encodeFdPairPack_length aig0Bs aig1Bs rmapBs
  have h32 : ¬ bs.length < 32 := by omega
  have hm : fdPackRd64 bs 0 = fdPackMagicVer64 := by
    simpa only [bs, wM, encodeFdPairPack, List.nil_append, List.append_assoc, List.length_nil]
      using fdPackRd64_append fdPackMagicVer64 [] (w0 ++ w1 ++ w2 ++ aig0Bs ++ aig1Bs ++ rmapBs)
  have hl0 : fdPackRd64 bs 8 = BitVec.ofNat 64 aig0Bs.length := by
    simpa only [bs, wM, w0, encodeFdPairPack, fdPackWr64_length, List.append_assoc] using
      fdPackRd64_append (BitVec.ofNat 64 aig0Bs.length) wM (w1 ++ w2 ++ aig0Bs ++ aig1Bs ++ rmapBs)
  have hl1 : fdPackRd64 bs 16 = BitVec.ofNat 64 aig1Bs.length := by
    simpa only [bs, wM, w0, w1, encodeFdPairPack, fdPackWr64_length, List.length_append,
      List.append_assoc] using fdPackRd64_append (BitVec.ofNat 64 aig1Bs.length) (wM ++ w0)
        (w2 ++ aig0Bs ++ aig1Bs ++ rmapBs)
  have hl2 : fdPackRd64 bs 24 = BitVec.ofNat 64 rmapBs.length := by
    simpa only [bs, wM, w0, w1, w2, encodeFdPairPack, fdPackWr64_length, List.length_append,
      List.append_assoc] using fdPackRd64_append (BitVec.ofNat 64 rmapBs.length)
        (wM ++ w0 ++ w1) (aig0Bs ++ aig1Bs ++ rmapBs)
  have hbody : bs.drop 32 = aig0Bs ++ aig1Bs ++ rmapBs := by
    let hdr := wM ++ w0 ++ w1 ++ w2
    have hhdrLen : hdr.length = 32 := by
      simp only [hdr, wM, w0, w1, w2, List.length_append, fdPackWr64_length]
    have hcat : bs = hdr ++ (aig0Bs ++ aig1Bs ++ rmapBs) := by
      simp only [bs, hdr, wM, w0, w1, w2, encodeFdPairPack, List.append_assoc]
    rw [hcat, List.drop_append, List.drop_of_length_le (Nat.le_of_eq hhdrLen), hhdrLen,
      Nat.sub_self, List.drop_zero, List.nil_append]
  change parseFdPairPack bs = _; unfold parseFdPairPack
  have hbne : (fdPackRd64 bs 0 != fdPackMagicVer64) = false := by
    rw [hm]; exact bne_self_eq_false _
  have hsum : (aig0Bs.length + aig1Bs.length + rmapBs.length !=
      (aig0Bs ++ (aig1Bs ++ rmapBs)).length) = false := by
    rw [bne_eq_false_iff_eq]; simp only [List.length_append, Nat.add_assoc]
  simp only [h32, hbne, Bool.false_eq_true, ↓reduceIte, hl0, hl1, hl2, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, hbody, List.append_assoc,
    List.take_left', List.drop_left', hsum]

/-! ## 2. Verified QBE Wrapper, `QbeUnit`, `InterpRealization`, ABI & Postcondition -/

/-- Minimal `tqbe` adapter unpacking `(FDP1 pack, hints, mutable scratch)` into an 8-byte aligned
64-byte `CecPairDesc` inside `work_ptr` and calling `cec_check_aiger_pair(desc_ptr, hints_ptr,
hints_len)` (`0` new C0 code or C0 proofs). -/
@[expose] public def cecFdCheckBytesFn : Fn :=
  tqbe $cec_fd_check_bytes(%pack_ptr:l, %pack_len:l, %hints_ptr:l, %hints_len:l,
      %work_ptr:l, %work_cap:l) -> l {
    %p0z:b = ceql %pack_ptr, 0
    jnz %p0z, { ret 0 }, {
      %w0z:b = ceql %work_ptr, 0
      jnz %w0z, { ret 0 }, {
        %psmall:b = cultl %pack_len, 32
        jnz %psmall, { ret 0 }, {
          %wsmall:b = cultl %work_cap, 72
          jnz %wsmall, { ret 0 }, {
            %magic:l = load %pack_ptr
            %mok:b = ceql %magic, 5122311238
            jnz %mok, {
              %p_l0:l = add %pack_ptr, 8
              %l0:l = load %p_l0
              %p_l1:l = add %pack_ptr, 16
              %l1:l = load %p_l1
              %p_l2:l = add %pack_ptr, 24
              %l2:l = load %p_l2
              %rem0:l = sub %pack_len, 32
              %bad0:b = cugtl %l0, %rem0
              jnz %bad0, { ret 0 }, {
                %rem1:l = sub %rem0, %l0
                %bad1:b = cugtl %l1, %rem1
                jnz %bad1, { ret 0 }, {
                  %rem2:l = sub %rem1, %l1
                  %ok2:b = ceql %l2, %rem2
                  jnz %ok2, {
                    %rem_al:l = and %work_ptr, 7
                    %neg_al:l = sub 8, %rem_al
                    %pad:l = and %neg_al, 7
                    %desc_ptr:l = add %work_ptr, %pad
                    %used:l = add %pad, 64
                    %iw_ptr:l = add %desc_ptr, 64
                    %iw_cap:l = sub %work_cap, %used
                    %aig0_ptr:l = add %pack_ptr, 32
                    %aig1_ptr:l = add %aig0_ptr, %l0
                    %rmap_ptr:l = add %aig1_ptr, %l1
                    store %aig0_ptr, %desc_ptr
                    %d1:l = add %desc_ptr, 8
                    store %l0, %d1
                    %d2:l = add %desc_ptr, 16
                    store %aig1_ptr, %d2
                    %d3:l = add %desc_ptr, 24
                    store %l1, %d3
                    %d4:l = add %desc_ptr, 32
                    store %rmap_ptr, %d4
                    %d5:l = add %desc_ptr, 40
                    store %l2, %d5
                    %d6:l = add %desc_ptr, 48
                    store %iw_ptr, %d6
                    %d7:l = add %desc_ptr, 56
                    store %iw_cap, %d7
                    %res:l = call $cec_check_aiger_pair(%desc_ptr, %hints_ptr, %hints_len)
                    ret %res
                  }, { ret 0 }
                }
              }
            }, { ret 0 }
          }
        }
      }
    }
  }

/-- Single-function wrapper module linking onto `cecFrontDoorLinkedMod`. -/
@[expose] public def cecFdWrapMod : Module where
  fns := [cecFdCheckBytesFn]
  externs := [⟨"cec_check_aiger_pair", [i64, i64, i64], [i64]⟩]
  exits := []

/-- 1-step sequential `TraceEquiv` acceptance result on `(g0, g1, rm)`. -/
public abbrev FdSeqResult (g0 g1 : AigerSeq) (rm : RMap) (hrm : rm.Wf g0.I g0.L g1.L) : Prop :=
  g0.I = g1.I ∧ g0.O = g1.O ∧ ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel

/-- 1-step sequential `TraceEquiv` acceptance predicate for `(aig0Bs, aig1Bs, rmapBs)`. -/
public abbrev FdStepEquiv (aig0Bs aig1Bs rmapBs : List UInt8) : Prop :=
  ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
    parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
    parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
    FdSeqResult g0 g1 rm hrm

/-- 1-step miter counterexample predicate (`MiterNonEquiv`) for `(aig0Bs, aig1Bs, rmapBs)`. -/
public abbrev FdStepSat (aig0Bs aig1Bs rmapBs : List UInt8) : Prop :=
  ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
    parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
    parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
    MiterNonEquiv p.toMiter

/-- Dual-verdict postcondition over `(ins[0] : FDP1 pack, ins[1] : hintsBs)`. -/
@[expose] public def cecFdPost : NativePost := fun ins obs =>
  (obs.rc = fdAccept64 ∨ obs.rc = fdSat64 ∨ obs.rc = fdReject64) ∧
  (obs.rc = fdAccept64 → (h : 0 < ins.size) → ∃ aig0Bs aig1Bs rmapBs,
    parseFdPairPack ins[0] = some (aig0Bs, aig1Bs, rmapBs) ∧ FdStepEquiv aig0Bs aig1Bs rmapBs) ∧
  (obs.rc = fdSat64 → (h : 0 < ins.size) → ∃ aig0Bs aig1Bs rmapBs,
    parseFdPairPack ins[0] = some (aig0Bs, aig1Bs, rmapBs) ∧ FdStepSat aig0Bs aig1Bs rmapBs)

/-- QBE-IR contract for `cec_fd_check_bytes`. -/
@[expose] public def cecFdCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (packPtr, packLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q _ =>
    ∃ (packBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop),
      packLen.toNat = packBs.length ∧ hintsLen.toNat = hintsBs.length ∧
      workCap.toNat = workBs.length ∧ packPtr.toNat + packBs.length < 2 ^ 64 ∧
      hintsPtr.toNat + hintsBs.length < 2 ^ 64 ∧ workPtr.toNat + workBs.length < 2 ^ 64 ∧
      workBs = List.replicate workCap.toNat 0 ∧
      (bytesMem packPtr packBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ R) m ∧
      ∀ (res : BitVec 64) m', (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) →
        (res = fdAccept64 → ∃ a0 a1 rmBs,
          parseFdPairPack packBs = some (a0, a1, rmBs) ∧ FdStepEquiv a0 a1 rmBs) →
        (res = fdSat64 → ∃ a0 a1 rmBs,
          parseFdPairPack packBs = some (a0, a1, rmBs) ∧ FdStepSat a0 a1 rmBs) → Q (res, ()) m'

/-- Contract environment for `cecFdWrapMod`. -/
@[expose] public def cecFdWrapEnv : Env
  | "cec_fd_check_bytes", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => cecFdCheckBytesSpec
  | "cec_check_aiger_pair", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64]
  | _, _, _ => fun _ _ _ _ => False

private theorem cecFdCheckBytes_wf : Fn.Wf cecFdCheckBytesFn := by t_wf_reify
private theorem cecFdWrapMod_acyclic : cecFdWrapMod.checkAcyclic = true := by t_kernel_rfl

private theorem fdPair_linkedEnv_intro
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
      bytesMem d.rmap_ptr rmapBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m) :
    cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64]
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' => ∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
        (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
          bytesMem d.rmap_ptr rmapBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs' ⋆ R) m' ∧
        (res = fdAccept64 → FdStepEquiv aig0Bs aig1Bs rmapBs) ∧
        (res = fdSat64 → FdStepSat aig0Bs aig1Bs rmapBs)) (fun _ _ _ _ => False) := by
  have hSig : cecCheckAigerPairFn.sig ∈ cecFrontDoorPairModule.fns.map Fn.sig := List.mem_map_of_mem
    (by rw [cecFrontDoorPairModule_fns_split]; exact List.mem_append_right _ List.mem_cons_self)
  refine Env.linkUnion_inr hSig ?_
  refine fdPairEnv_row_at 19 ⟨"cec_check_aiger_pair", [i64, i64, i64], [i64],
    cecCheckAigerPairSpec, true⟩ (by rfl) (by intro _ _ _ _ h; exact h)
    (descPtr, hintsPtr, hintsLen, ()) m _ (fun _ _ _ _ => False) ?_
  refine ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, ?_⟩
  intro res workBs' m' hLen hRes hAcc hSat hm'
  refine ⟨workBs', hLen, hRes, hm', fun hEqAcc => ?_, hSat⟩
  obtain ⟨g0, g1, rm, p, hP0, hP1, hRm, hProb, hMiter⟩ := hAcc hEqAcc
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  exact ⟨g0, g1, rm, p, parseRMap_wf hRm, hP0, hP1, hRm, hProb, hI, hO, hI.symm, hO.symm,
    aigPair_stepMiter_implies_traceEquiv (parseAigerSeq_wf hP0) (parseAigerSeq_wf hP1)
      (parseRMap_wf hRm) hProb hI.symm hO.symm hMiter⟩

private theorem load_pack_u64 (p : BitVec 64) (bs : List UInt8) (off : Nat) (R : Mem 64 → Prop)
    (m : Mem 64) (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytesMem p bs ⋆ R) m) :
    loadVal m i64 (p + BitVec.ofNat 64 off) = some (fdPackRd64 bs off) := by
  have hload := loadVal_bytes_u64 (off := off) hoff hlen (bytesMem_to_bytes_frame hlen hm)
  have hget : ∀ k (hk : k < 8), bs.getD (off + k) 0 = bs[off + k]'(lt8_add hoff hk) :=
    fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt8_add hoff hk), Option.getD_some]
  have h0 : bs.getD off 0 = bs[off]'(lt8_add hoff (k := 0) (by decide)) := by
    simpa only [Nat.add_zero] using hget 0 (by decide)
  rw [hload]; simp only [fdPackRd64, h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
    hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]

private theorem rep_add (a b : Nat) (x : UInt8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
  | succ _ ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem rep64_eq_word8Array (p : BitVec 64) :
    Eq ((List.replicate 64 (0 : UInt8)).At p) = word8Array p (List.replicate 8 0#64) := by
  have hbn : bytesN 8 (List.replicate 8 0#64) = List.replicate 64 (0 : UInt8) := by decide
  rw [word8Array_eq p _ (by decide), hbn]

private theorem sep_rcomm (P Q R : Mem 64 → Prop) : (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← sep_assoc, sep_comm P Q, sep_assoc]

private theorem fd_pack_bytes_split (packPtr : BitVec 64) (packBs : List UInt8)
    (l0 l1 l2 : BitVec 64) (h32le : 32 ≤ packBs.length)
    (h0eq : fdPackRd64 packBs 8 = l0) (h1eq : fdPackRd64 packBs 16 = l1)
    (h2eq : fdPackRd64 packBs 24 = l2) (hmagic : fdPackRd64 packBs 0 = fdPackMagicVer64)
    (hl0le : l0.toNat ≤ packBs.length - 32) (hl1le : l1.toNat ≤ packBs.length - 32 - l0.toNat)
    (hl2eq : l2.toNat = packBs.length - 32 - l0.toNat - l1.toNat) :
    let aig0Bs := (packBs.drop 32).take l0.toNat
    let aig1Bs := ((packBs.drop 32).drop l0.toNat).take l1.toNat
    let rmapBs := ((packBs.drop 32).drop l0.toNat).drop l1.toNat
    parseFdPairPack packBs = some (aig0Bs, aig1Bs, rmapBs) ∧
      aig0Bs.length = l0.toNat ∧ aig1Bs.length = l1.toNat ∧ rmapBs.length = l2.toNat ∧
      bytesMem packPtr packBs = (bytesMem packPtr (packBs.take 32) ⋆
        bytesMem (packPtr + 32#64) aig0Bs ⋆ bytesMem ((packPtr + 32#64) + l0) aig1Bs ⋆
        bytesMem (((packPtr + 32#64) + l0) + l1) rmapBs) := by
  let aig0Bs := (packBs.drop 32).take l0.toNat
  let aig1Bs := ((packBs.drop 32).drop l0.toNat).take l1.toNat
  let rmapBs := ((packBs.drop 32).drop l0.toNat).drop l1.toNat
  have hparsePack : parseFdPairPack packBs = some (aig0Bs, aig1Bs, rmapBs) := by
    have hmagF : (fdPackRd64 packBs 0 != fdPackMagicVer64) = false := by rw [hmagic]; rfl
    have hsum : (l0.toNat + l1.toNat + l2.toNat != (packBs.drop 32).length) = false := by
      rw [bne_eq_false_iff_eq, List.length_drop]; omega
    unfold parseFdPairPack
    rw [ite_eq_right (Nat.not_lt.mpr h32le), ite_eq_right (by rw [hmagF]; exact Bool.false_ne_true)]
    dsimp only; rw [h0eq, h1eq, h2eq]
    rw [ite_eq_right (by rw [hsum]; exact Bool.false_ne_true)]
  have ha0Len : aig0Bs.length = l0.toNat := by
    simp only [aig0Bs, List.length_take, List.length_drop]; omega
  have ha1Len : aig1Bs.length = l1.toNat := by
    simp only [aig1Bs, List.length_take, List.length_drop]; omega
  have hrmLen : rmapBs.length = l2.toNat := by simp only [rmapBs, List.length_drop]; omega
  have hpackSplit : packBs = packBs.take 32 ++ aig0Bs ++ aig1Bs ++ rmapBs := by
    dsimp only [aig0Bs, aig1Bs, rmapBs]
    rw [List.append_assoc (packBs.take 32 ++ _), List.take_append_drop,
      List.append_assoc (packBs.take 32), List.take_append_drop, List.take_append_drop]
  have hpackBytes : bytesMem packPtr packBs = (bytesMem packPtr (packBs.take 32) ⋆
      bytesMem (packPtr + 32#64) aig0Bs ⋆ bytesMem ((packPtr + 32#64) + l0) aig1Bs ⋆
      bytesMem (((packPtr + 32#64) + l0) + l1) rmapBs) := by
    conv => lhs; rw [hpackSplit]; rw [bytesMem_append, bytesMem_append, bytesMem_append]
    have ht : (packBs.take 32).length = 32 := by rw [List.length_take, Nat.min_eq_left h32le]
    rw [show packPtr + BitVec.ofNat 64 (packBs.take 32).length = packPtr + 32#64 by rw [ht],
      show packPtr + BitVec.ofNat 64 (packBs.take 32 ++ aig0Bs).length = (packPtr + 32#64) + l0 by
        rw [List.length_append, ht, ha0Len, BitVec.ofNat_add, BitVec.ofNat_toNat,
          ← BitVec.add_assoc]; rfl,
      show packPtr + BitVec.ofNat 64 ((packBs.take 32 ++ aig0Bs) ++ aig1Bs).length =
          ((packPtr + 32#64) + l0) + l1 by
        rw [List.length_append, List.length_append, ht, ha0Len, ha1Len, BitVec.ofNat_add,
          BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat, ← BitVec.add_assoc,
          ← BitVec.add_assoc]; rfl]
  exact ⟨hparsePack, ha0Len, ha1Len, hrmLen, hpackBytes⟩

private theorem fd_work_bytes_split (workPtr workCap : BitVec 64) (workBs : List UInt8)
    (hw0 : workPtr ≠ 0#64) (h72le : 72 ≤ workCap.toNat)
    (hnwW : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hWRep : workBs = List.replicate workCap.toNat 0) :
    let pad := (8#64 - (workPtr &&& 7#64)) &&& 7#64
    let descPtr := workPtr + pad
    let iwPtr := descPtr + 64#64
    let iwCap := workCap - (pad + 64#64)
    descPtr ≠ 0#64 ∧
      bytesMem workPtr workBs =
        (bytesMem workPtr (List.replicate pad.toNat (0 : UInt8)) ⋆
          word8Array descPtr (List.replicate 8 0#64) ⋆
          bytesMem iwPtr (List.replicate iwCap.toNat (0 : UInt8))) := by
  let remAl := workPtr &&& 7#64; let negAl := 8#64 - remAl; let pad := negAl &&& 7#64
  let descPtr := workPtr + pad; let used := pad + 64#64
  let iwPtr := descPtr + 64#64; let iwCap := workCap - used
  have hpadLt : pad.toNat < 8 := by
    dsimp only [pad, negAl, remAl]
    rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl,
      show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hdescSum : descPtr.toNat = workPtr.toNat + pad.toNat := by
    dsimp only [descPtr]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hdescNz : descPtr ≠ 0#64 := fun heq => by
    have h0 := congrArg BitVec.toNat heq; rw [hdescSum] at h0
    exact hw0 (BitVec.eq_of_toNat_eq
      (by simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h0 ⊢; omega))
  have hused : used.toNat = pad.toNat + 64 := by
    dsimp only [used]; rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hiwCap : iwCap.toNat = workCap.toNat - (pad.toNat + 64) := by
    dsimp only [iwCap]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hused]; omega)), hused]
  let padBs := List.replicate pad.toNat (0 : UInt8)
  let descBs := List.replicate 64 (0 : UInt8); let iwBs := List.replicate iwCap.toNat (0 : UInt8)
  have hworkSplit : workBs = padBs ++ descBs ++ iwBs := by
    rw [hWRep, List.append_assoc, ← rep_add, ← rep_add,
      show pad.toNat + (64 + iwCap.toNat) = workCap.toNat by omega]
  have hdescAt : bytesMem descPtr descBs = word8Array descPtr (List.replicate 8 0#64) := by
    rw [bytesMem_eq_At descPtr descBs (by rw [List.length_replicate]; decide)]
    exact rep64_eq_word8Array descPtr
  refine ⟨hdescNz, ?_⟩
  conv => lhs; rw [hworkSplit]; rw [bytesMem_append, bytesMem_append]
  rw [show workPtr + BitVec.ofNat 64 (padBs ++ descBs).length = iwPtr by
      dsimp only [padBs, descBs, iwPtr, descPtr]; rw [List.length_append, List.length_replicate,
        List.length_replicate, BitVec.ofNat_add, BitVec.ofNat_toNat, ← BitVec.add_assoc]; rfl,
    show workPtr + BitVec.ofNat 64 padBs.length = descPtr by
      dsimp only [padBs, descPtr]; rw [List.length_replicate, BitVec.ofNat_toNat]; rfl,
    hdescAt]

private theorem cec_fd_check_bytes_wp (Γ : Env)
    (hPair : ∀ xs m Q X,
      cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64] xs m Q X →
      Γ "cec_check_aiger_pair" [i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, cecFdCheckBytesSpec xs m Q X →
      Func.wp Γ cecFdCheckBytesFn.body xs m Q X := by
  rintro ⟨packPtr, packLen, hintsPtr, hintsLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨packBs, hintsBs, workBs, R, hPLen, hHLen, hWCap, hnwP, hnwH, hnwW, hWRep, hm, hQ⟩
  dsimp only [Func.wp, cecFdCheckBytesFn]; t_wp_unfold
  have hRej : Q (fdReject64, ()) m :=
    hQ fdReject64 m (Or.inr (Or.inr rfl)) (fun h => by cases h) (fun h => by cases h)
  refine ⟨fun _ => hRej, fun hp0 => ⟨fun _ => hRej, fun hw0 => ⟨fun _ => hRej, fun hpsmall => ?_⟩⟩⟩
  have h32le : 32 ≤ packBs.length := by
    have : ¬ packLen.toNat < 32 := by simpa [BitVec.ult] using hpsmall
    omega
  refine ⟨fun _ => hRej, fun hwsmall => ?_⟩
  have h72le : 72 ≤ workCap.toNat := by
    have : ¬ workCap.toNat < 72 := by simpa [BitVec.ult] using hwsmall
    omega
  have hm_pack : (bytesMem packPtr packBs ⋆ (bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆
      R)) m := by simpa only [sep_assoc] using hm
  have hbl : packBs.length ≤ 2 ^ 64 := Nat.le_of_lt (hPLen ▸ packLen.isLt)
  have hm0 := load_pack_u64 packPtr packBs 0 _ m (Nat.le_trans (by decide) h32le) hbl hm_pack
  refine ⟨_, by simpa only [BitVec.add_zero] using hm0, ⟨fun hmok => ?_, fun _ => hRej⟩⟩
  have hmagicEq : fdPackRd64 packBs 0 = fdPackMagicVer64 := hmok
  have hle32 : ∀ k, k ≤ 32 → k ≤ packBs.length := fun k hk => Nat.le_trans hk h32le
  refine ⟨_, load_pack_u64 packPtr packBs 8 _ m (hle32 16 (by decide)) hbl hm_pack,
    ⟨_, load_pack_u64 packPtr packBs 16 _ m (hle32 24 (by decide)) hbl hm_pack,
    ⟨_, load_pack_u64 packPtr packBs 24 _ m h32le hbl hm_pack, ?_⟩⟩⟩
  let l0 := fdPackRd64 packBs 8; let l1 := fdPackRd64 packBs 16; let l2 := fdPackRd64 packBs 24
  have h32bv : (32#64 : BitVec 64) ≤ packLen := BitVec.le_def.mpr
    (by rw [show (32#64 : BitVec 64).toNat = 32 from rfl, hPLen]; exact h32le)
  have hrem0 : (packLen - 32#64).toNat = packBs.length - 32 := by
    rw [BitVec.toNat_sub_of_le h32bv, show (32#64 : BitVec 64).toNat = 32 from rfl, hPLen]
  refine ⟨fun _ => hRej, fun hbad0 => ?_⟩
  have hl0le : l0.toNat ≤ packBs.length - 32 := by
    have : ¬ (packLen - 32#64).toNat < l0.toNat := by simpa [BitVec.ult] using hbad0
    omega
  have hrem1 : (packLen - 32#64 - l0).toNat = packBs.length - 32 - l0.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hrem0]; exact hl0le)), hrem0]
  refine ⟨fun _ => hRej, fun hbad1 => ?_⟩
  have hl1le : l1.toNat ≤ packBs.length - 32 - l0.toNat := by
    have : ¬ (packLen - 32#64 - l0).toNat < l1.toNat := by simpa [BitVec.ult] using hbad1
    omega
  have hrem2 : (packLen - 32#64 - l0 - l1).toNat = packBs.length - 32 - l0.toNat - l1.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hrem1]; exact hl1le)), hrem1]
  refine ⟨fun hok2 => ?_, fun _ => hRej⟩
  have hl2eq : l2.toNat = packBs.length - 32 - l0.toNat - l1.toNat := by
    rw [← hrem2]; exact congrArg BitVec.toNat hok2
  obtain ⟨hparsePack, ha0Len, ha1Len, hrmLen, hpackBytes⟩ := fd_pack_bytes_split packPtr packBs
    l0 l1 l2 h32le rfl rfl rfl hmagicEq hl0le hl1le hl2eq
  obtain ⟨hdescNz, hworkBytes⟩ := fd_work_bytes_split workPtr workCap workBs hw0 h72le
    (hWCap ▸ hnwW) hWRep
  let pad := (8#64 - (workPtr &&& 7#64)) &&& 7#64
  let descPtr := workPtr + pad; let iwPtr := descPtr + 64#64; let iwCap := workCap - (pad + 64#64)
  let aig0Bs := (packBs.drop 32).take l0.toNat
  let aig1Bs := ((packBs.drop 32).drop l0.toNat).take l1.toNat
  let rmapBs := ((packBs.drop 32).drop l0.toNat).drop l1.toNat
  let padBs := List.replicate pad.toNat (0 : UInt8)
  let iwBs := List.replicate iwCap.toNat (0 : UInt8)
  let aig0Ptr := packPtr + 32#64; let aig1Ptr := aig0Ptr + l0; let rmapPtr := aig1Ptr + l1
  let d : CecPairDescState :=
    { aig0_ptr := aig0Ptr, aig0_len := l0, aig1_ptr := aig1Ptr, aig1_len := l1
    , rmap_ptr := rmapPtr, rmap_len := l2, work_ptr := iwPtr, work_cap := iwCap }
  have hmArr : (word8Array descPtr (List.replicate 8 0#64) ⋆
      (bytesMem aig0Ptr aig0Bs ⋆ bytesMem aig1Ptr aig1Bs ⋆ bytesMem rmapPtr rmapBs ⋆
       bytesMem hintsPtr hintsBs ⋆ bytesMem iwPtr iwBs ⋆
       bytesMem packPtr (packBs.take 32) ⋆ bytesMem workPtr padBs ⋆ R)) m := by
    rw [hpackBytes, hworkBytes] at hm; simp only [sep_assoc] at hm
    rw [sep_rcomm (bytesMem workPtr padBs) _, sep_rcomm (bytesMem hintsPtr hintsBs) _,
      sep_rcomm (bytesMem rmapPtr rmapBs) _, sep_rcomm (bytesMem aig1Ptr aig1Bs) _,
      sep_rcomm (bytesMem aig0Ptr aig0Bs) _, sep_rcomm (bytesMem packPtr (packBs.take 32)) _,
      sep_rcomm (bytesMem workPtr padBs) _, sep_rcomm (bytesMem packPtr (packBs.take 32)) _,
      sep_rcomm (bytesMem packPtr (packBs.take 32)) _,
      sep_rcomm (bytesMem packPtr (packBs.take 32)) _,
      sep_rcomm (bytesMem packPtr (packBs.take 32)) _,
      sep_rcomm (bytesMem packPtr (packBs.take 32)) _] at hm
    simpa only [sep_assoc] using hm
  let x0 : List (BitVec 64) := List.replicate 8 0#64
  let x1 := x0.set 0 aig0Ptr; let x2 := x1.set 1 l0; let x3 := x2.set 2 aig1Ptr
  let x4 := x3.set 3 l1; let x5 := x4.set 4 rmapPtr; let x6 := x5.set 5 l2; let x7 := x6.set 6 iwPtr
  have hl0 : x0.length = 8 := List.length_replicate ..
  have hl1 : x1.length = 8 := (List.length_set ..).trans hl0
  have hl2 : x2.length = 8 := (List.length_set ..).trans hl1
  have hl3 : x3.length = 8 := (List.length_set ..).trans hl2
  have hl4 : x4.length = 8 := (List.length_set ..).trans hl3
  have hl5 : x5.length = 8 := (List.length_set ..).trans hl4
  have hl6 : x6.length = 8 := (List.length_set ..).trans hl5
  have hl7 : x7.length = 8 := (List.length_set ..).trans hl6
  have s0 := store_word8Array (xs := x0) aig0Ptr (i := 0) (hl0 ▸ by decide) hmArr
  rw [show descPtr + BitVec.ofNat 64 (8 * 0) = descPtr by
    simp only [Nat.mul_zero, BitVec.add_zero]] at s0
  have s1 := store_word8Array (xs := x1) l0 (i := 1) (hl1 ▸ by decide) s0.2
  have s2 := store_word8Array (xs := x2) aig1Ptr (i := 2) (hl2 ▸ by decide) s1.2
  have s3 := store_word8Array (xs := x3) l1 (i := 3) (hl3 ▸ by decide) s2.2
  have s4 := store_word8Array (xs := x4) rmapPtr (i := 4) (hl4 ▸ by decide) s3.2
  have s5 := store_word8Array (xs := x5) l2 (i := 5) (hl5 ▸ by decide) s4.2
  have s6 := store_word8Array (xs := x6) iwPtr (i := 6) (hl6 ▸ by decide) s5.2
  have s7 := store_word8Array iwCap (i := 7) (hl7 ▸ by decide) s6.2
  refine ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, ?_⟩
  have hdMem : word8Array descPtr (x7.set 7 iwCap) = cecPairDescMem descPtr d := by
    rw [← array64_eq_word8Array]; rfl
  rw [hdMem] at s7
  have hcall := hPair _ _ _ _ (fdPair_linkedEnv_intro descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs iwBs
    (bytesMem packPtr (packBs.take 32) ⋆ bytesMem workPtr padBs ⋆ R)
    _ hdescNz ha0Len ha1Len hrmLen hHLen.symm (List.length_replicate ..)
    (by simpa only [sep_assoc] using s7.2))
  dsimp only [wp, vals, Arg.val]
  refine ⟨_, fun _ _ _ _ => False, hcall, fun ⟨res, ⟨⟩⟩ m' hpost => ?_,
    fun _ _ _ _ hx => nomatch hx⟩
  obtain ⟨_, _, hRes, _, hAcc, hSat⟩ := hpost
  exact hQ res m' hRes (fun h20 => ⟨aig0Bs, aig1Bs, rmapBs, hparsePack, hAcc h20⟩)
    (fun h10 => ⟨aig0Bs, aig1Bs, rmapBs, hparsePack, hSat h10⟩)

/-- Closed `ModuleOk` for the 1-function wrapper module `cecFdWrapMod`. -/
public theorem cecFdWrap_moduleOk : ModuleOk cecFdWrapEnv cecFdWrapMod :=
  Module.moduleOk_of_checkAcyclic cecFdWrapMod_acyclic
    (fun _ h => by
      simp only [cecFdWrapMod, List.mem_singleton] at h; subst h; exact cecFdCheckBytes_wf)
    (fun _ h xs m Q X hc => by
      simp only [cecFdWrapMod, List.mem_singleton] at h; subst h
      exact cec_fd_check_bytes_wp cecFdWrapEnv (fun _ _ _ _ h => h) xs m Q X hc)

private theorem fd_wrap_disjoint :
    ∀ s ∈ cecFdWrapMod.fns.map Fn.name, s ∉ cecFrontDoorLinkedMod.names := by
  have hbool : (cecFdWrapMod.fns.map Fn.name).all
      (fun s => !cecFrontDoorLinkedMod.names.elem s) = true := by t_kernel_rfl
  intro s hs hmem; have hall := List.all_eq_true.mp hbool s hs
  rw [List.elem_eq_true_of_mem hmem] at hall; cases hall

private theorem fd_wrap_extern_sub :
    ∀ s ∈ cecFdWrapMod.externs.map Extern.sig, s ∈ cecFrontDoorLinkedMod.sigs := by
  intro s hs; rcases List.mem_singleton.mp hs with rfl
  exact List.mem_append_left _ (List.mem_map_of_mem cecFrontDoorLinkedMod_fn_mem)

/-- Closed `577`-fn linked module (`cecFrontDoorLinkedMod` + `cec_fd_check_bytes`). -/
@[expose] public def cecFdMod : Module := cecFrontDoorLinkedMod.link cecFdWrapMod
/-- Closed linked environment for `cecFdMod`. -/
@[expose] public def cecFdEnv : Env :=
  Env.linkUnion cecFrontDoorLinkedMod cecFrontDoorLinkedEnv cecFdWrapMod cecFdWrapEnv

/-- Closed `ModuleOk` certificate for `cecFdMod` (`577` fns, `0` externs, `0` exits). -/
public theorem cecFdMod_ok : ModuleOk cecFdEnv cecFdMod :=
  ModuleOk.link cecFrontDoorLinked_moduleOk cecFdWrap_moduleOk rfl rfl
    fd_wrap_disjoint fd_wrap_extern_sub
    (fun e he _ _ _ _ h => by rcases List.mem_singleton.mp he with rfl; exact h)

/-- Verified `QbeUnit` for closed `CecFrontDoor` (`577` fns, `0` externs, `0` exits). -/
@[expose] public def cecFdUnit : QbeUnit := ⟨cecFdMod, cecFdEnv, cecFdMod_ok⟩
/-- `cecFdUnit` has zero externs. -/
public theorem cecFdUnit_externs : cecFdUnit.mod.externs = [] := rfl
/-- `cecFdUnit` has zero exits. -/
public theorem cecFdUnit_exits : cecFdUnit.mod.exits = [] := rfl

private theorem cecFdMod_noStackAlloc : cecFdMod.noStackAlloc = true := by
  have hPlan : LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod.noStackAlloc = true :=
    (inferInstance :
      ModuleNoStackAlloc LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod).noStackAlloc
  have hPair : cecFrontDoorPairModule.noStackAlloc = true :=
    (ModuleNoStackAlloc.of_opsDet (Module.opsDet_of_exprOpsDet
      (fun fn hfn => cecFrontDoorPair_moduleOk.wf_mem hfn) (by t_kernel_rfl))).noStackAlloc
  have hWrap : cecFdWrapMod.noStackAlloc = true :=
    (ModuleNoStackAlloc.of_opsDet (Module.opsDet_of_exprOpsDet
      (fun fn hfn => cecFdWrap_moduleOk.wf_mem hfn) (by t_kernel_rfl))).noStackAlloc
  simp only [cecFdMod, cecFrontDoorLinkedMod, Module.link,
    Module.noStackAlloc, List.all_append, Bool.and_eq_true]
  exact ⟨⟨hPlan, hPair⟩, hWrap⟩

/-- `cecFdMod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance : ModuleNoStackAlloc cecFdMod := ⟨cecFdMod_noStackAlloc⟩

/-- `cecFdUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance : ModuleNoStackAlloc cecFdUnit.mod := ⟨cecFdMod_noStackAlloc⟩
/-- Exact fn count (`541`). -/
public theorem cecFdMod_fns_length : cecFdUnit.mod.fns.length = 541 := by
  simp only [cecFdUnit, cecFdMod, Module.link, cecFrontDoorLinkedMod_fns_length, cecFdWrapMod,
    List.length_append, List.length_singleton]

/-- Certified interpreter realization of `cecFdUnit` (`0` externs, `<= std3`). -/
@[expose, interp_realization] public def cecFdInterpRealization : InterpRealization cecFdUnit :=
  InterpRealization.ofUnit cecFdUnit cecFdUnit_externs

/-- Sharded `InterpRealization.ofFnChunks` constructor for pre-materialized slices. -/
@[expose] public def cecFdInterpRealizationOfChunks (flatNat : Nat)
    (chunks : List (List Fn × ByteChunk))
    (hpart : (chunks.map Prod.fst).flatten = cecFdUnit.mod.fns)
    (hslices : ∀ p ∈ chunks, encodeFnSliceChunk p.1 = p.2)
    (hflat : flatNat = combineFnSliceChunks cecFdUnit.mod.fns.length (chunks.map Prod.snd)) :
    InterpRealization cecFdUnit :=
  InterpRealization.ofFnChunks cecFdUnit flatNat cecFdUnit_externs chunks hpart hslices hflat

/-- Workspace scratch presets (`Smoke=4K`, `Default=16K`, `Kitten=1M`, `Solver=64M`). -/
@[expose] public def cecFdWorkCapSmoke : Nat := 4096
@[expose] public def cecFdWorkCapDefault : Nat := 16384
@[expose] public def cecFdWorkCapKitten : Nat := 0x100000
@[expose] public def cecFdWorkCapSolver : Nat := 0x4000000

/-- Byte-buffer C ABI for `cec_fd_check_bytes`. -/
@[expose] public def cecFdAbi (workCap : Nat := cecFdWorkCapDefault) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workCap]

/-- O(1) kernel-fast length-only input domain for `cec_fd_check_bytes` (`nativeArenaDom`). -/
@[expose] public def cecFdDom (workCap : Nat := cecFdWorkCapDefault) : NativeDom :=
  nativeArenaDom (cecFdAbi workCap) maxNativeArenaBytes

/-! ## 3. Arch-Free `QbeCallSpec`, `NativeProc`, Consistency & Totality -/

/-- Arch-free `QbeCallSpec` proof for `cec_fd_check_bytes` at any scratch capacity `workCap`. -/
public theorem cecFd_callSpec (workCap : Nat := cecFdWorkCapDefault) :
    QbeCallSpec cecFdUnit "cec_fd_check_bytes" (cecFdAbi workCap) (cecFdDom workCap)
      cecFdPost := by
  refine ⟨cecFdCheckBytesFn.body, ?_, rfl, fun _ h => h, ?_⟩
  · dsimp only [cecFdUnit, cecFdMod, Module.link, nativeSig, cecFdAbi, NativeAbi.ofArgs,
      List.toList_toArray, List.map]
    exact List.mem_append_right _ (by simp [cecFdWrapMod]; rfl)
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (cecFdAbi workCap).guardDom (fun ins => decide ((ins.toList.map List.length).sum +
      (cecFdAbi workCap).scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hinsLen : 2 ≤ ins.size := by
    have hwf := NativeAbi.wellFormed_of_guardDom hdom'
    simp only [NativeAbi.wellFormed, cecFdAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hwf
    omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by
    change scrBufs.length = #[workCap].size at hscrLen
    exact hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · cases hinLen2
  · cases hinLen2; contradiction
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
    · cases hscrLen1
    · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) List.mem_cons_self
      have hnw1 : p1.toNat + b1.length < 2 ^ 64 :=
        hnwi (p1, b1) (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) List.mem_cons_self
      have hb2eq : b2 = List.replicate workCap 0 := hscrEq 0 Nat.zero_lt_one
      have hb2len : b2.length = workCap := by rw [hb2eq, List.length_replicate]
      have hnat : ∀ n, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n :=
        fun n hn => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      have hplen := hnat b0.length (by omega); have hhlen := hnat b1.length (by omega)
      have hwlen := hnat b2.length (by omega)
      have hm' : (bytesMem p0 b0 ⋆ bytesMem p1 b1 ⋆ bytesMem p2 b2 ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
        exact sep_cast hm (by
          rw [← bytesMem_eq_At p0 b0 (by omega), ← bytesMem_eq_At p1 b1 (by omega),
            ← bytesMem_eq_At p2 b2 (by omega), sep_assoc (bytesMem p0 b0),
            sep_assoc (bytesMem p1 b1), sep_comm (arenaMem inRest) (bytesMem p2 b2)]
          simp only [sep_assoc])
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_append_right
        cecFrontDoorLinkedMod.fns (show cecFdCheckBytesFn ∈ cecFdWrapMod.fns from .head _))
      refine (cecFdUnit.modOk.fnsOk pre cecFdCheckBytesFn post hsplit).2.2 _ m _ _ ?_
      refine Env.linkUnion_inr (List.mem_map_of_mem List.mem_cons_self) ?_
      refine ⟨b0, b1, b2, arenaMem inRest, hplen, hhlen, hwlen, hnw0, hnw1, hnw2,
        by change b2 = List.replicate (BitVec.ofNat 64 b2.length).toNat 0
           rw [hwlen, hb2len, hb2eq],
        hm', fun res _ hrc hacc hsat => ⟨#[], ArenaReadsOuts.empty, hrc,
          fun h20 hpos => by have hb0 : b0 = ins[0] := hinEq 0 hpos; rw [← hb0]; exact hacc h20,
          fun h10 hpos => by have hb0 : b0 = ins[0] := hinEq 0 hpos; rw [← hb0]; exact hsat h10⟩⟩
    · cases hscrLen1

/-- Alias for `cecFd_callSpec`: QBE-level soundness contract of `cecFdProc`. -/
public theorem cecFdProc_sound (workCap : Nat := cecFdWorkCapDefault) :
    QbeCallSpec cecFdUnit "cec_fd_check_bytes" (cecFdAbi workCap) (cecFdDom workCap)
      cecFdPost := cecFd_callSpec workCap

/-- Arch-free `NativeProc` for `cec_fd_check_bytes` with scratch capacity `workCap`. -/
@[expose] public def cecFdProc (workCap : Nat := cecFdWorkCapDefault) : NativeProc :=
  ⟨cecFdUnit, "cec_fd_check_bytes", cecFdAbi workCap, cecFdDom workCap, cecFdPost,
    cecFd_callSpec workCap⟩

/-- `(cecFdProc workCap).unit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance (workCap : Nat) : ModuleNoStackAlloc (cecFdProc workCap).unit.mod :=
  ⟨cecFdMod_noStackAlloc⟩

/-- Convenience `NativeProc` pre-configured with `1 MiB` Kitten-enabled scratch capacity. -/
@[expose] public def cecFdProcKitten : NativeProc := cecFdProc cecFdWorkCapKitten

/-- O(1) domain validity helper for any `(packBs, hintsBs)` pair within `maxNativeArenaBytes`. -/
public theorem cecFdDom_of_len_le {w : Nat} {packBs hintsBs : List UInt8}
    (hle : packBs.length + hintsBs.length + w ≤ maxNativeArenaBytes) :
    cecFdDom w #[packBs, hintsBs] = true := by
  simp only [cecFdDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨rfl, ?_⟩
  simp only [cecFdAbi, NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; omega

/-- O(1) domain validity helper for `encodeFdPairPack aig0Bs aig1Bs rmapBs`. -/
public theorem cecFdDom_pack_of_le {w : Nat} {aig0Bs aig1Bs rmapBs hintsBs : List UInt8}
    (hle : 32 + aig0Bs.length + aig1Bs.length + rmapBs.length + hintsBs.length + w ≤
      maxNativeArenaBytes) :
    cecFdDom w #[encodeFdPairPack aig0Bs aig1Bs rmapBs, hintsBs] = true :=
  cecFdDom_of_len_le (by rw [encodeFdPairPack_length]; exact hle)

/-- O(1) domain validity helper for combinational (`rmapBs = []`) AIGER pairs. -/
public theorem cecFdDom_comb_of_le {w : Nat} {aig0Bs aig1Bs hintsBs : List UInt8}
    (hle : 32 + aig0Bs.length + aig1Bs.length + hintsBs.length + w ≤ maxNativeArenaBytes) :
    cecFdDom w #[encodeFdPairPack aig0Bs aig1Bs [], hintsBs] = true :=
  cecFdDom_pack_of_le (by rwa [List.length_nil, Nat.add_zero])

/-- Domain validity of NV-1 fixtures (`combAccept`, `combCex`, `seqAccept`). -/
public theorem cecFdDom_nvCombAccept :
    cecFdDom cecFdWorkCapSmoke #[encodeFdPairPack combGoldBs combImplBs [], []] = true :=
  cecFdDom_comb_of_le (by decide)
public theorem cecFdDom_nvCombCex :
    cecFdDom cecFdWorkCapSmoke #[encodeFdPairPack combGoldBs neImplBs [], neCexHintsBs] = true :=
  cecFdDom_comb_of_le (by decide)
public theorem cecFdDom_nvSeqAccept :
    cecFdDom cecFdWorkCapSmoke #[encodeFdPairPack seqGoldBs seqImplBs seqRmapBs, []] = true :=
  cecFdDom_pack_of_le (by decide)

/-- Machine-free consistency of `cecFdProc`. -/
public theorem cecFdProc_consistent {workCap : Nat} {ins : NativeInputs}
    (hdom : cecFdDom workCap ins = true) :
    ¬ QbeCallSpec cecFdUnit "cec_fd_check_bytes" (cecFdAbi workCap) (cecFdDom workCap)
        (fun _ _ => False) ∧
    ¬ QbeCallSpec cecFdUnit "cec_fd_check_bytes" (cecFdAbi workCap) (cecFdDom workCap)
        (fun ins' _ => ins' ≠ ins) :=
  nativeProc_consistent_closed (P := cecFdProc workCap) cecFdUnit_externs hdom

/-- Machine-free totality of `cecFdProc`. -/
public theorem cecFdProc_exists_returns {workCap : Nat} {ins : NativeInputs}
    (hdom : cecFdDom workCap ins = true) :
    ∃ obs, (cecFdProc workCap).Returns ins obs ∧ cecFdPost ins obs :=
  interpModule_exists_returns (P := cecFdProc workCap) cecFdUnit_externs hdom

/-! ## 4. Verified Interpreter Bridges (`Interp` / `InterpRealization` → `NativeProc.Returns`) -/

/-- Lift `interpFlatCall`, `interpFlatCallBA`, and `interpFlatCallKernel` to `.Returns`. -/
public theorem cecFd_interp_returns {workCap fuel : Nat} {fm : FlatModule}
    (href : fm.Refines cecFdUnit.mod) {packBs hintsBs : List UInt8} {obs : NativeObs}
    (hdom : cecFdDom workCap #[packBs, hintsBs] = true)
    (hrun : interpFlatCall fm "cec_fd_check_bytes" (cecFdAbi workCap) #[packBs, hintsBs]
      fuel = .ok obs) : (cecFdProc workCap).Returns #[packBs, hintsBs] obs :=
  interpFlatCall_returns (P := cecFdProc workCap) cecFdUnit_externs hdom hrun href

public theorem cecFd_interpBA_returns {workCap fuel : Nat} {fm : FlatModule}
    (href : fm.Refines cecFdUnit.mod) {packBs hintsBs : List UInt8} {obs : NativeObs}
    (hdom : cecFdDom workCap #[packBs, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_fd_check_bytes" (cecFdAbi workCap)
      (inputsToByteArrays #[packBs, hintsBs]) fuel).toCallResult = .ok obs) :
    (cecFdProc workCap).Returns #[packBs, hintsBs] obs := by
  rw [interpFlatCallBA_eq_interpFlatCall] at hrun; exact cecFd_interp_returns href hdom hrun

public theorem cecFd_interpKernel_returns {workCap fuel : Nat} {fm : FlatModule}
    (href : fm.Refines cecFdUnit.mod) {packBs hintsBs : List UInt8} {obs : NativeObs}
    (hdom : cecFdDom workCap #[packBs, hintsBs] = true)
    (hrun : interpFlatCallKernel fm "cec_fd_check_bytes" (cecFdAbi workCap) #[packBs, hintsBs]
      fuel = .ok obs) : (cecFdProc workCap).Returns #[packBs, hintsBs] obs := by
  rw [interpFlatCallKernel_eq_interpFlatCall] at hrun; exact cecFd_interp_returns href hdom hrun

/-- Lift `interpFlatCallBA` over any decoded `InterpRealization cecFdUnit` to `.Returns`. -/
public theorem cecFd_interpReal_returns {workCap fuel : Nat} (r : InterpRealization cecFdUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm)
    {packBs hintsBs : List UInt8} {obs : NativeObs}
    (hdom : cecFdDom workCap #[packBs, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_fd_check_bytes" (cecFdAbi workCap)
      (inputsToByteArrays #[packBs, hintsBs]) fuel).toCallResult = .ok obs) :
    (cecFdProc workCap).Returns #[packBs, hintsBs] obs := by
  rcases r.refines with ⟨fm', hdec', href'⟩; rw [hdec] at hdec'; cases hdec'
  exact cecFd_interpBA_returns href' hdom hrun

/-! ## 5. One-Shot Sequential (`TraceEquiv`) & Combinational (`evalComb`) Bridges -/

/-- Extract 1-step `FdStepEquiv` / `FdStepSat` from `cecFdPost` at `20#64` / `10#64`. -/
private theorem fd_sizedInputs_pair (a b : SizedBytes) :
    sizedInputs #[a, b] = #[a.toList, b.toList] := by
  apply Array.ext'
  simp only [sizedInputs, Array.toList_map, List.map_cons, List.map_nil]

public theorem traceEquiv_of_cecFdPost {aig0Bs aig1Bs rmapBs hintsBs : List UInt8}
    {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hpost : cecFdPost #[encodeFdPairPack aig0Bs aig1Bs rmapBs, hintsBs] ⟨fdAccept64, outs⟩) :
    FdStepEquiv aig0Bs aig1Bs rmapBs := by
  obtain ⟨a0, a1, rmBs, hpack, hEq⟩ := hpost.2.1 rfl Nat.zero_lt_two
  change parseFdPairPack (encodeFdPairPack aig0Bs aig1Bs rmapBs) = _ at hpack
  rw [parseFdPairPack_encodeFdPairPack h0 h1 h2, Option.some.injEq, Prod.mk.injEq,
    Prod.mk.injEq] at hpack
  rcases hpack with ⟨rfl, rfl, rfl⟩; exact hEq

public theorem miterNonEquiv_of_cecFdPost {aig0Bs aig1Bs rmapBs hintsBs : List UInt8}
    {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hpost : cecFdPost #[encodeFdPairPack aig0Bs aig1Bs rmapBs, hintsBs] ⟨fdSat64, outs⟩) :
    FdStepSat aig0Bs aig1Bs rmapBs := by
  obtain ⟨a0, a1, rmBs, hpack, hM⟩ := hpost.2.2 rfl Nat.zero_lt_two
  change parseFdPairPack (encodeFdPairPack aig0Bs aig1Bs rmapBs) = _ at hpack
  rw [parseFdPairPack_encodeFdPairPack h0 h1 h2, Option.some.injEq, Prod.mk.injEq,
    Prod.mk.injEq] at hpack
  rcases hpack with ⟨rfl, rfl, rfl⟩; exact hM

/-- Extract existential combinational (`L = 0`, empty RMAP) `evalComb` agreement. -/
public theorem combEquiv_of_cecFdPost {aig0Bs aig1Bs hintsBs : List UInt8} {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64)
    (hpost : cecFdPost #[encodeFdPairPack aig0Bs aig1Bs [], hintsBs] ⟨fdAccept64, outs⟩) :
    ∃ g0 g1 : AigerSeq, parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
      g0.I = g1.I ∧ g0.O = g1.O ∧
      (g0.L = 0 ∧ g1.L = 0 → ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv) := by
  obtain ⟨g0, g1, rm, _, hrm, hP0, hP1, hRm, _, hI, hO, _, _, hTe⟩ :=
    traceEquiv_of_cecFdPost h0 h1 (by decide) hpost
  exact ⟨g0, g1, hP0, hP1, hI, hO, fun ⟨hL0, hL1⟩ =>
    evalComb_eq_of_traceEquiv hrm hL0 hL1 (parseRMap_empty_piConsts hRm) hTe⟩

/-- Combinational (`L = 0`) `evalComb` equivalence from `Post`, `.Returns`, `SizedBytes`. -/
public theorem cecFdProveCombEquivOfPost {aig0Bs aig1Bs hintsBs : List UInt8}
    {g0 g1 : AigerSeq} {outs : NativeOutputs} (h0 : aig0Bs.length < 2 ^ 64)
    (h1 : aig1Bs.length < 2 ^ 64) (hP0 : parseAigerSeq aig0Bs = some g0)
    (hP1 : parseAigerSeq aig1Bs = some g1) (hL0 : g0.L = 0) (hL1 : g1.L = 0)
    (hpost : cecFdPost #[encodeFdPairPack aig0Bs aig1Bs [], hintsBs] ⟨fdAccept64, outs⟩) :
    g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv := by
  obtain ⟨g0', g1', hP0', hP1', hI, hO, hComb⟩ := combEquiv_of_cecFdPost h0 h1 hpost
  rw [hP0, Option.some.injEq] at hP0'; rw [hP1, Option.some.injEq] at hP1'; subst hP0' hP1'
  exact ⟨hI, hO, hComb ⟨hL0, hL1⟩⟩

public theorem cecFdProveCombEquiv {workCap : Nat} {aig0Bs aig1Bs hintsBs : List UInt8}
    {g0 g1 : AigerSeq} {outs : NativeOutputs} (h0 : aig0Bs.length < 2 ^ 64)
    (h1 : aig1Bs.length < 2 ^ 64) (hP0 : parseAigerSeq aig0Bs = some g0)
    (hP1 : parseAigerSeq aig1Bs = some g1) (hL0 : g0.L = 0) (hL1 : g1.L = 0)
    (hret : (cecFdProc workCap).Returns #[encodeFdPairPack aig0Bs aig1Bs [], hintsBs]
      ⟨fdAccept64, outs⟩) :
    g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv :=
  cecFdProveCombEquivOfPost h0 h1 hP0 hP1 hL0 hL1 (NativeProc.post_of_returns hret)

public theorem cecFdProveCombEquivOfSized {aig0Bs aig1Bs : List UInt8} {g0 g1 : AigerSeq}
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs} (h0 : aig0Bs.length < 2 ^ 64)
    (h1 : aig1Bs.length < 2 ^ 64) (hP0 : parseAigerSeq aig0Bs = some g0)
    (hP1 : parseAigerSeq aig1Bs = some g1) (hL0 : g0.L = 0) (hL1 : g1.L = 0)
    (hsb0 : sb0.toList = encodeFdPairPack aig0Bs aig1Bs [])
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, outs⟩) :
    g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv :=
  cecFdProveCombEquivOfPost h0 h1 hP0 hP1 hL0 hL1
    (by rw [fd_sizedInputs_pair, hsb0] at hpost; exact hpost)

/-- One-shot combinational (`L = 0`, empty RMAP) AIGER equivalence via live `.interp`. -/
public theorem cecFdProveCombEquivOfInterpBA {workCap fuel : Nat} (r : InterpRealization cecFdUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm)
    {aig0Bs aig1Bs hintsBs : List UInt8} {g0 g1 : AigerSeq}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64)
    (hP0 : parseAigerSeq aig0Bs = some g0) (hP1 : parseAigerSeq aig1Bs = some g1)
    (hL0 : g0.L = 0) (hL1 : g1.L = 0)
    (hdom : cecFdDom workCap #[encodeFdPairPack aig0Bs aig1Bs [], hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_fd_check_bytes" (cecFdAbi workCap)
      (inputsToByteArrays #[encodeFdPairPack aig0Bs aig1Bs [], hintsBs]) fuel).toCallResult =
      .ok ⟨fdAccept64, #[]⟩) :
    g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv :=
  cecFdProveCombEquiv h0 h1 hP0 hP1 hL0 hL1 (cecFd_interpReal_returns r hdec hdom hrun)

/-- Concrete 1-step sequential `TraceEquiv` on pre-parsed `(g0, g1, rm)` from `cecFdPost`. -/
public theorem cecFdProveSeqEquivOfPost {aig0Bs aig1Bs rmapBs hintsBs : List UInt8}
    {g0 g1 : AigerSeq} {rm : RMap} {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hP0 : parseAigerSeq aig0Bs = some g0) (hP1 : parseAigerSeq aig1Bs = some g1)
    (hRm : parseRMap rmapBs g0.I g0.L g1.L = some rm)
    (hpost : cecFdPost #[encodeFdPairPack aig0Bs aig1Bs rmapBs, hintsBs] ⟨fdAccept64, outs⟩) :
    FdSeqResult g0 g1 rm (parseRMap_wf hRm) := by
  obtain ⟨g0', g1', rm', _, _, hP0', hP1', hRm', _, hRes⟩ :=
    traceEquiv_of_cecFdPost h0 h1 h2 hpost
  rw [hP0, Option.some.injEq] at hP0'; rw [hP1, Option.some.injEq] at hP1'; subst hP0' hP1'
  rw [hRm, Option.some.injEq] at hRm'; subst hRm'; exact hRes

/-- Concrete 1-step sequential `TraceEquiv` from `(cecFdProc workCap).Returns` at `20#64`. -/
public theorem cecFdProveSeqEquiv {workCap : Nat} {aig0Bs aig1Bs rmapBs hintsBs : List UInt8}
    {g0 g1 : AigerSeq} {rm : RMap} {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hP0 : parseAigerSeq aig0Bs = some g0) (hP1 : parseAigerSeq aig1Bs = some g1)
    (hRm : parseRMap rmapBs g0.I g0.L g1.L = some rm)
    (hret : (cecFdProc workCap).Returns #[encodeFdPairPack aig0Bs aig1Bs rmapBs, hintsBs]
      ⟨fdAccept64, outs⟩) : FdSeqResult g0 g1 rm (parseRMap_wf hRm) :=
  cecFdProveSeqEquivOfPost h0 h1 h2 hP0 hP1 hRm (NativeProc.post_of_returns hret)

/-- `SizedBytes` 1-step sequential `TraceEquiv` from `cecFdPost` returning `20#64`. -/
public theorem cecFdProveSeqEquivOfSized {aig0Bs aig1Bs rmapBs : List UInt8} {g0 g1 : AigerSeq}
    {rm : RMap} {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hP0 : parseAigerSeq aig0Bs = some g0) (hP1 : parseAigerSeq aig1Bs = some g1)
    (hRm : parseRMap rmapBs g0.I g0.L g1.L = some rm)
    (hsb0 : sb0.toList = encodeFdPairPack aig0Bs aig1Bs rmapBs)
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, outs⟩) :
    FdSeqResult g0 g1 rm (parseRMap_wf hRm) :=
  cecFdProveSeqEquivOfPost h0 h1 h2 hP0 hP1 hRm
    (by rw [fd_sizedInputs_pair, hsb0] at hpost; exact hpost)

/-- One-shot 1-step sequential `TraceEquiv` directly via live `.interp` (`interpFlatCallBA`). -/
public theorem cecFdProveSeqEquivOfInterpBA {workCap fuel : Nat} (r : InterpRealization cecFdUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm)
    {aig0Bs aig1Bs rmapBs hintsBs : List UInt8} {g0 g1 : AigerSeq} {rm : RMap}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hP0 : parseAigerSeq aig0Bs = some g0) (hP1 : parseAigerSeq aig1Bs = some g1)
    (hRm : parseRMap rmapBs g0.I g0.L g1.L = some rm)
    (hdom : cecFdDom workCap #[encodeFdPairPack aig0Bs aig1Bs rmapBs, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_fd_check_bytes" (cecFdAbi workCap)
      (inputsToByteArrays #[encodeFdPairPack aig0Bs aig1Bs rmapBs, hintsBs]) fuel).toCallResult =
      .ok ⟨fdAccept64, #[]⟩) : FdSeqResult g0 g1 rm (parseRMap_wf hRm) :=
  cecFdProveSeqEquiv h0 h1 h2 hP0 hP1 hRm (cecFd_interpReal_returns r hdec hdom hrun)

/-- One-shot step-miter counterexample (`10#64 → MiterNonEquiv`) from `.Returns`. -/
public theorem cecFdProveNonEquiv {workCap : Nat} {aig0Bs aig1Bs rmapBs hintsBs : List UInt8}
    {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hret : (cecFdProc workCap).Returns #[encodeFdPairPack aig0Bs aig1Bs rmapBs, hintsBs]
      ⟨fdSat64, outs⟩) : FdStepSat aig0Bs aig1Bs rmapBs :=
  miterNonEquiv_of_cecFdPost h0 h1 h2 (NativeProc.post_of_returns hret)

/-- One-shot step-miter counterexample (`10#64 → MiterNonEquiv`) via live `.interp`. -/
public theorem cecFdProveNonEquivOfInterpBA {workCap fuel : Nat} (r : InterpRealization cecFdUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm)
    {aig0Bs aig1Bs rmapBs hintsBs : List UInt8}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hdom : cecFdDom workCap #[encodeFdPairPack aig0Bs aig1Bs rmapBs, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_fd_check_bytes" (cecFdAbi workCap)
      (inputsToByteArrays #[encodeFdPairPack aig0Bs aig1Bs rmapBs, hintsBs]) fuel).toCallResult =
      .ok ⟨fdSat64, #[]⟩) : FdStepSat aig0Bs aig1Bs rmapBs :=
  cecFdProveNonEquiv h0 h1 h2 (cecFd_interpReal_returns r hdec hdom hrun)

end LeanQbe.T.Examples.Native.CecFrontDoorProc
