/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.Rodata
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.CT.SmoothCTAlloc
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfSyntax
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness & SmoothCTAlloc Proof for `rec_build_nonce`
(`Proofs.Ssl.SslAeadCtx.rec_build_nonce`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

/-- Functional WP proof for `rec_build_nonce(nonce12, fixed12, seq)` against `recBuildNonceSpec ro`:
supports BOTH disjoint (`region noncePtr 12` + `FrameBytesReadable` RAM/`.rodata`) AND exact
in-place (`noncePtr = fixedPtr`) computation of `Tls13.tls13RecordNonce fixedBs seq`. -/
public theorem rec_build_nonce_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hStoreU64 : Γ.Has "bssl_store_u64_be" bsslStoreU64BeSpec) :
    ∀ xs m Q X, recBuildNonceSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ rec_build_nonce_body xs m Q X := by
  rintro ⟨noncePtr, fixedPtr, seq, ⟨⟩⟩ m Q X ⟨fixedBs, R, hfxL, hmode, hQ⟩
  dsimp only [Func.wpRoInd, rec_build_nonce_body]
  let seqBs := Tls13.u64ToBEBytes (UInt64.ofBitVec seq)
  have hseqL : seqBs.length = 8 := rfl
  have hCopyPre : bsslMemcpyU8Spec ro (noncePtr, fixedPtr, 12#64, ()) m
      (fun _ m1 => (Eq (fixedBs.At noncePtr) ⋆ R) m1) (fun _ _ _ _ => False) := by
    rcases hmode with ⟨rfl, hmSelf⟩ | ⟨hmDisj, hRd⟩
    · refine Or.inr (Or.inl ⟨rfl, ?_, hmSelf⟩)
      have hreg : (region noncePtr 12 ⋆ R) m :=
        sep_mono (fun _ h => ⟨fixedBs, hfxL, h.symm⟩) hmSelf
      exact sep_mono (fun _ _ => trivial) (by fperm hreg : (R ⋆ region noncePtr 12) m)
        |> fun h => by fperm h
    · exact Or.inr (Or.inr ⟨fixedBs, R, hfxL, hmDisj, hRd, fun _ h => h⟩)
  refine ⟨_, _, hMemcpy _ _ _ _ hCopyPre, fun _ m1 hm1 => ?_, fun _ _ _ _ h => False.elim h⟩
  refine FC.Head.head_wpRoInd_stackalloc hm1 ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
  intro p seg _ hsegL _ mAll hmAll done hdone
  sym =>
    fsteps_nogrp
    fcall! hStoreU64
    ftactic =>
      rw [encodeU64BE_eq_u64ToBEBytes seq] at hm
    fsteps_nogrp
    ftactic =>
      refine aead_wpRoInd_loop1 (ts := [i64])
        (fun n (xs : Tup Val [i64]) ml =>
          let i := xs.1
          i.toNat ≤ 8 ∧ n = 8 - i.toNat ∧
          let cur := fixedBs.take 4 ++
            (List.range i.toNat).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
            fixedBs.drop (4 + i.toNat)
          (bytes noncePtr cur ⋆ bytes p seqBs ⋆ R) ml)
        ?_ ?_
      · intro J n ⟨i, ⟨⟩⟩ ml ih ⟨hiLe, hn, hml⟩
        dsimp only at hiLe hn hml
        let cur := fixedBs.take 4 ++
          (List.range i.toNat).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
          fixedBs.drop (4 + i.toNat)
        have hcurL : cur.length = 12 := by dsimp only [cur]; simp [hfxL]; omega
        dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
          lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
        constructor
        · intro hltB
          have hiLt : i.toNat < 8 := by
            have hltB' : BitVec.ult i 8#64 = true := hltB
            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hltB'; omega
          have haddr1 : noncePtr + (4#64 + i) = noncePtr + BitVec.ofNat 64 (4 + i.toNat) :=
            congrArg (noncePtr + ·) (BitVec.eq_of_toNat_eq (by wnf; omega))
          have haddr2 : p + i = p + BitVec.ofNat 64 i.toNat := by simp
          have hb1 : loadVal (roLoadMem ro.mem ml) i8 (noncePtr + (4#64 + i)) =
              some (cur.getD (4 + i.toNat) 0).toBitVec :=
            loadVal_roLoadMem_of_mem (bytes_load_u8 (by omega) (by omega) haddr1 (by framecalc))
          have hb2 : loadVal (roLoadMem ro.mem ml) i8 (p + i) =
              some (seqBs.getD i.toNat 0).toBitVec :=
            loadVal_roLoadMem_of_mem (bytes_load_u8 (by omega) (by omega) haddr2 (by framecalc))
          refine ⟨(cur.getD (4 + i.toNat) 0).toBitVec, hb1,
            (seqBs.getD i.toNat 0).toBitVec, hb2, ?_⟩
          let xByte : BitVec 8 :=
            (cur.getD (4 + i.toNat) 0).toBitVec ^^^ (seqBs.getD i.toNat 0).toBitVec
          have hxor : BitVec.setWidth 8
              (BitVec.setWidth 32 (cur.getD (4 + i.toNat) 0).toBitVec ^^^
               BitVec.setWidth 32 (seqBs.getD i.toNat 0).toBitVec) = xByte :=
            xor_byte_zext_trunc _ _
          obtain ⟨hst, hmSt⟩ := bytes_store_u8 xByte (by omega) (by omega) haddr1
            (by framecalc : (bytes noncePtr cur ⋆ (bytes p seqBs ⋆ R)) ml)
          refine ⟨hst, ?_⟩
          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
            i8, i32, i64]
          rw [hxor]
          have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
            wnf; omega
          apply ih (8 - (i.toNat + 1)) (i + BitVec.signExtend 64 (1 : BitVec 32), ())
            (storeMem ml i8 (noncePtr + (4#64 + i)) xByte) (by omega)
          dsimp only; refine ⟨by omega, by rw [hi1], ?_⟩
          rw [hi1]
          have hnext := nonce_xor_step fixedBs seqBs i.toNat hfxL hseqL hiLt
          have hxU8 : UInt8.ofBitVec xByte =
              cur.getD (4 + i.toNat) 0 ^^^ seqBs.getD i.toNat 0 := by
            dsimp only [xByte]; simp [UInt8.ofBitVec_xor]
          rw [hxU8, hnext] at hmSt; fperm hmSt
        · intro hgeB
          have hgeB' : BitVec.ult i 8#64 = false := hgeB
          have hi8 : i.toNat = 8 := by
            simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hgeB'; omega
          rw [hi8, show (4 : Nat) + 8 = 12 from rfl,
            nonce_xor_final fixedBs (UInt64.ofBitVec seq) hfxL] at hml
          apply hdone
          obtain ⟨m_out, hsep⟩ : ∃ m_out, (Eq m_out ⋆ region p 8) ml ∧
              (Eq ((Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)).At noncePtr) ⋆ R)
                m_out := by
            have hml' : ((Eq ((Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)).At noncePtr) ⋆
                R) ⋆ region p 8) ml := by framecalc
            obtain ⟨m_out, mp, hu, hd, hmo, hmp⟩ := sep_iff.mp hml'
            exact ⟨m_out, sep_iff.mpr ⟨m_out, mp, hu, hd, rfl, hmp⟩, hmo⟩
          exact ⟨m_out, hsep.1, hQ m_out hsep.2⟩
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            apply hJ 8 (BitVec.signExtend 64 (0 : BitVec 32), ()) _
            have hz : (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 := by decide
            dsimp only; refine ⟨by omega, by omega, ?_⟩
            rw [hz]
            simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
              List.take_append_drop]
            framecalc

/-! ## SmoothCTAlloc Constant-Time Security Theorem for `rec_build_nonce` -/

/-- Exact public leakage trace for the 8-iteration XOR loop inside `rec_build_nonce`. -/
@[expose] public def recBuildNonceLoopLeak (noncePtr seqBePtr : BitVec 64) :
    Nat → CT.LeakTrace
  | 0 => [CT.LeakEvent.branch false]
  | k + 1 =>
      let idx : BitVec 64 := BitVec.ofNat 64 (7 - k)
      [ CT.LeakEvent.branch true,
        CT.LeakEvent.load i8 (noncePtr + (4#64 + idx)),
        CT.LeakEvent.load i8 (seqBePtr + idx),
        CT.LeakEvent.store i8 (noncePtr + (4#64 + idx)) ] ++
      recBuildNonceLoopLeak noncePtr seqBePtr k

/-- Exact public leakage trace for `rec_build_nonce(noncePtr, fixedPtr, seq)` given `1` stack
allocation `seqBePtr`, strictly independent of secret `fixedBs` and `seq`. -/
@[expose] public def recBuildNonceLeak
    (copyLeak : BitVec 64 → BitVec 64 → CT.LeakTrace)
    (store64Leak : BitVec 64 → CT.LeakTrace)
    (pub : BitVec 64 × BitVec 64) : List (BitVec 64) → CT.LeakTrace
  | [seqBePtr] =>
      [CT.LeakEvent.call "bssl_memcpy_u8"] ++ copyLeak pub.1 pub.2 ++
      [CT.LeakEvent.store i64 seqBePtr, CT.LeakEvent.call "bssl_store_u64_be"] ++
      store64Leak seqBePtr ++ recBuildNonceLoopLeak pub.1 seqBePtr 8 ++ [CT.LeakEvent.retFn]
  | _ => []

/-- `rec_build_nonce_ct`: `Func.IsSmoothCTAlloc` proof that `rec_build_nonce` computes
`Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)` while leaking ONLY public pointers
`(noncePtr, fixedPtr, seqBePtr)` — strictly independent of secret `fixedBs` and `seq`! -/
public theorem rec_build_nonce_ct (Γ : WpEnvG CT.AllocWorld)
    (copyLeak : BitVec 64 → BitVec 64 → CT.LeakTrace)
    (store64Leak : BitVec 64 → CT.LeakTrace)
    (hMemcpy : ∀ noncePtr fixedPtr oldNonce fixedBs R m tr bs Q X,
      oldNonce.length = 12 → fixedBs.length = 12 →
      (bytes noncePtr oldNonce ⋆ bytes fixedPtr fixedBs ⋆ R) m →
      (∀ m', (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs ⋆ R) m' →
        Q () m' (tr ++ copyLeak noncePtr fixedPtr, bs)) →
      Γ.call "bssl_memcpy_u8" [i64, i64, i64] [] (noncePtr, fixedPtr, 12#64, ()) m (tr, bs) Q X)
    (hStore64 : ∀ p seq old R m tr bs Q X,
      old.length = 8 → (bytes p old ⋆ R) m →
      (∀ m', (bytes p (Tls13.u64ToBEBytes (UInt64.ofBitVec seq)) ⋆ R) m' →
        Q () m' (tr ++ store64Leak p, bs)) →
      Γ.call "bssl_store_u64_be" [i64, i64] [] (p, seq, ()) m (tr, bs) Q X) :
    Func.IsSmoothCTAlloc .portable Γ rec_build_nonce_body
      (fun (pub : BitVec 64 × BitVec 64)
           (sec : List UInt8 × List UInt8 × BitVec 64 × Mem 64) =>
        (pub.1, pub.2, sec.2.2.1, ()))
      (fun _ sec => sec.2.2.2)
      (fun pub sec =>
        sec.1.length = 12 ∧ sec.2.1.length = 12 ∧
        (bytes pub.1 sec.1 ⋆ bytes pub.2 sec.2.1) sec.2.2.2)
      (fun pub sec _ m' =>
        (bytes pub.1 (Tls13.tls13RecordNonce sec.2.1 (UInt64.ofBitVec sec.2.2.1)) ⋆
          bytes pub.2 sec.2.1) m')
      (fun _ => 1)
      (recBuildNonceLeak copyLeak store64Leak) := by
  rintro ⟨noncePtr, fixedPtr⟩ ⟨oldNonce, fixedBs, seq, m0⟩ tr₀ bs₀ ⟨hnoL, hfxL, hm0⟩
  dsimp only at hnoL hfxL hm0
  let seqBs := Tls13.u64ToBEBytes (UInt64.ofBitVec seq)
  have hseqL : seqBs.length = 8 := rfl
  dsimp only [Func.wpCtAlloc, Func.wpGen, rec_build_nonce_body]
  change ∃ P E,
    Γ.call "bssl_memcpy_u8" [i64, i64, i64] [] (noncePtr, fixedPtr, 12#64, ()) m0
      (tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"], bs₀) P E ∧
    (∀ r m1 w1, P r m1 w1 → wpGen (ObsSem.ctAlloc .portable) Γ _ _ _ m1 w1) ∧
    (∀ g cs ys m1 w1, E g cs ys m1 w1 → False)
  refine ⟨fun _ m1 w1 =>
      (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs ⋆ emp) m1 ∧
      w1 = ((tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"]) ++ copyLeak noncePtr fixedPtr, bs₀),
    fun _ _ _ _ _ => False,
    hMemcpy noncePtr fixedPtr oldNonce fixedBs emp m0
      (tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"]) bs₀ _ _ hnoL hfxL (by framecalc)
      (fun m1 hm1 => ⟨hm1, rfl⟩),
    ?_, fun _ _ _ _ _ h => False.elim h⟩
  rintro ⟨⟩ m1 ⟨tr1, bs1⟩ ⟨hm1, hw1⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw1
  refine wpCtAlloc_stackalloc (prof := .portable) (size := 8) (align := 1)
    ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
  intro seqBePtr seg _ hsegL mAll hmAll done hdone
  have hmAllC : (cell64 seqBePtr (BitVec.ofInt 64 (Int.ofBytes seg)) ⋆
      (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs)) mAll := by
    have h1 : (bytes seqBePtr seg ⋆ (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs)) mAll := by
      have hm1' : (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs) m1 := by framecalc
      obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hmAll
      exact sep_iff.mpr ⟨mr, ml, (union_comm_of_disjoint mr ml (disjoint_symm hd)).trans hu,
        disjoint_symm hd, hmr, hml ▸ hm1'⟩
    framecalc
  obtain ⟨hs0, hm2⟩ := store_cell64 0#64 hmAllC
  have hzeroAdd : seqBePtr + BitVec.signExtend 64 (0 : BitVec 32) = seqBePtr := by simp
  have hm2b : (bytes seqBePtr (Int.toBytes 8 (0#64).toInt) ⋆
      (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs)) (storeMem mAll i64 seqBePtr 0#64) := by
    framecalc
  change storeOk mAll i64 seqBePtr ∧
    wpGen (ObsSem.ctAlloc .portable) Γ _ _ _ (storeMem mAll i64 seqBePtr 0#64) _
  refine ⟨hs0, ?_⟩
  change wpGen (ObsSem.ctAlloc .portable) Γ _ _
    (.call (as := [i64, i64]) (bs := []) "bssl_store_u64_be"
      (Arg.var (seqBePtr + BitVec.signExtend 64 (0 : BitVec 32)), Arg.var seq, ()) _) _ _
  rw [hzeroAdd]
  let trPre := (tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"] ++ copyLeak noncePtr fixedPtr ++
    [CT.LeakEvent.store i64 seqBePtr] ++ [CT.LeakEvent.call "bssl_store_u64_be"] ++
    store64Leak seqBePtr)
  refine ⟨fun _ m3 w3 =>
      (bytes seqBePtr seqBs ⋆ (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs)) m3 ∧
      w3 = (((((tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"]) ++ copyLeak noncePtr fixedPtr) ++
        [CT.LeakEvent.store i64 seqBePtr] ++ [] ++ []) ++
        [CT.LeakEvent.call "bssl_store_u64_be"]) ++ store64Leak seqBePtr, bs1 ++ [seqBePtr]),
    fun _ _ _ _ _ => False,
    hStore64 seqBePtr seq (Int.toBytes 8 (0#64).toInt)
      (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs) _ _ _ _ _ (by decide) hm2b
      (fun m3 hm3 => ⟨hm3, rfl⟩),
    ?_, fun _ _ _ _ _ h => False.elim h⟩
  rintro ⟨⟩ m3 ⟨tr3, bs3⟩ ⟨hm3, hw3⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw3
  have htr3 : (((((tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"]) ++ copyLeak noncePtr fixedPtr) ++
      [CT.LeakEvent.store i64 seqBePtr] ++ [] ++ []) ++
      [CT.LeakEvent.call "bssl_store_u64_be"]) ++ store64Leak seqBePtr) ++ [] = trPre := by
    dsimp only [trPre]; simp [List.append_assoc]
  change wpGen (ObsSem.ctAlloc .portable) Γ _ _ (.group _ _) m3
    ((((((tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"]) ++ copyLeak noncePtr fixedPtr) ++
      [CT.LeakEvent.store i64 seqBePtr] ++ [] ++ []) ++
      [CT.LeakEvent.call "bssl_store_u64_be"]) ++ store64Leak seqBePtr) ++ [], bs1 ++ [seqBePtr])
  rw [htr3]
  refine wpCtAlloc_loop_group (prof := .portable) (ts := [i64])
    (fun n (xs : Tup Val [i64]) ml w =>
      let i := xs.1
      i.toNat ≤ 8 ∧ n = 8 - i.toNat ∧
      let cur := fixedBs.take 4 ++
        (List.range i.toNat).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
        fixedBs.drop (4 + i.toNat)
      (bytes noncePtr cur ⋆ bytes fixedPtr fixedBs ⋆ bytes seqBePtr seqBs) ml ∧
      w.2 = bs1 ++ [seqBePtr] ∧
      w.1 ++ recBuildNonceLoopLeak noncePtr seqBePtr n =
        trPre ++ recBuildNonceLoopLeak noncePtr seqBePtr 8)
    ?_ ?_
  · intro J n ⟨i, ⟨⟩⟩ ml ⟨trL, bsL⟩ ih ⟨hiLe, hn, hml, hbsL, htrL⟩
    dsimp only at hiLe hn hml hbsL htrL; subst hbsL
    dsimp only [wpGen, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32, i64, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases, OpCode.leakEvents]
    constructor
    · intro hltB; dsimp only [liftCmp, CmpOp.evalBits] at hltB
      have hiLt : i.toNat < 8 := by simpa [BitVec.ult] using hltB
      have hnPos : n = (8 - (i.toNat + 1)) + 1 := by omega
      let cur := fixedBs.take 4 ++
        (List.range i.toNat).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
        fixedBs.drop (4 + i.toNat)
      have hcurL : cur.length = 12 := by dsimp only [cur]; simp [hfxL]; omega
      have haddr1 : noncePtr + (4#64 + i) = noncePtr + BitVec.ofNat 64 (4 + i.toNat) :=
        congrArg (noncePtr + ·) (BitVec.eq_of_toNat_eq (by wnf; omega))
      have hb1 : loadVal ml i8 (noncePtr + (4#64 + i)) = some (cur.getD (4 + i.toNat) 0).toBitVec :=
        bytes_load_u8 (by omega) (by omega) haddr1 (by framecalc)
      have hb2 : loadVal ml i8 (seqBePtr + i) = some (seqBs.getD i.toNat 0).toBitVec :=
        bytes_load_u8 (p := seqBePtr) (by omega) (by omega) (by simp) (by framecalc)
      refine ⟨(cur.getD (4 + i.toNat) 0).toBitVec, hb1, (seqBs.getD i.toNat 0).toBitVec, hb2, ?_⟩
      let xByte : BitVec 8 :=
        (cur.getD (4 + i.toNat) 0).toBitVec ^^^ (seqBs.getD i.toNat 0).toBitVec
      obtain ⟨hst, hmSt⟩ := bytes_store_u8 xByte (by omega) (by omega) haddr1
        (by framecalc : (bytes noncePtr cur ⋆ (bytes fixedPtr fixedBs ⋆ bytes seqBePtr seqBs)) ml)
      refine ⟨hst, ?_⟩
      dsimp only [wpGen, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
        ObsSem.stackAllocBases, OpCode.leakEvents]
      have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by wnf; omega
      rw [xor_byte_zext_trunc]
      apply ih (8 - (i.toNat + 1)) (i + BitVec.signExtend 64 (1 : BitVec 32), ())
        (storeMem ml i8 (noncePtr + (4#64 + i)) xByte) _ (by omega)
      dsimp only; refine ⟨by omega, by rw [hi1], ?_, rfl, ?_⟩
      · rw [hi1]
        have hxU8 : UInt8.ofBitVec xByte = cur.getD (4 + i.toNat) 0 ^^^ seqBs.getD i.toNat 0 := by
          dsimp only [xByte]; simp [UInt8.ofBitVec_xor]
        rw [hxU8, nonce_xor_step fixedBs seqBs i.toNat hfxL hseqL hiLt] at hmSt; fperm hmSt
      · rw [hnPos, recBuildNonceLoopLeak] at htrL
        rw [show BitVec.ofNat 64 (7 - (8 - (i.toNat + 1))) = i from
          BitVec.eq_of_toNat_eq (by simp; omega)] at htrL
        rw [show BitVec.ult i (8 : BitVec 64) = true from hltB]
        simpa [List.append_assoc, List.append_nil] using htrL
    · intro hgeB
      have hi8 : i.toNat = 8 := by
        have h : (i.ult 8#64) = false := hgeB
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h; omega
      have hn0 : n = 0 := by omega
      subst hn0; rw [recBuildNonceLoopLeak] at htrL
      rw [hi8, show (4 : Nat) + 8 = 12 from rfl,
        nonce_xor_final fixedBs (UInt64.ofBitVec seq) hfxL] at hml
      apply hdone
      obtain ⟨mOut, mp, hu, hd, hmOut, hmp⟩ := sep_iff.mp
        (by framecalc : ((bytes noncePtr (Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)) ⋆
          bytes fixedPtr fixedBs) ⋆ region seqBePtr 8) ml)
      refine ⟨mOut, sep_iff.mpr ⟨mOut, mp, hu, hd, rfl, hmp⟩, ?_⟩
      dsimp only [wpGen, vals, Arg.val, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
        ObsSem.stackAllocBases]
      refine ⟨hmOut, [seqBePtr], rfl, rfl, ?_⟩
      dsimp only [recBuildNonceLeak]
      rw [show (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 i (8 : BitVec 64)) =
        false from hgeB]
      have htrFinal : (trL ++ [CT.LeakEvent.branch false]) ++ [CT.LeakEvent.retFn] =
          trPre ++ recBuildNonceLoopLeak noncePtr seqBePtr 8 ++ [CT.LeakEvent.retFn] := by rw [htrL]
      simpa [trPre, List.append_assoc, List.append_nil] using htrFinal
  · intro J hJ
    apply hJ 8 (BitVec.signExtend 64 (0 : BitVec 32), ()) m3 (trPre, bs1 ++ [seqBePtr])
    dsimp only; refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    rw [show (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 from rfl]
    simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero, List.take_append_drop]
    framecalc

#assert_std3 rec_build_nonce_wp
#assert_std3 rec_build_nonce_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
