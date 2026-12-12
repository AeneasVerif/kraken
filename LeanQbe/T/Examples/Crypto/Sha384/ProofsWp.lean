/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Crypto.Sha384.CoreProofs
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.FastInterp.KitLemmas
import Kraken.Mem

/-!
# Streaming, Composite, & Module-Level WP Proofs (`Sha384.ProofsWp`)
Proves (`<= std3`, `0` sorry, `0` warnings): `Func.wp` contracts for streaming SHA-384
(`sha384_ctx_update`, `sha384_ctx_final`), SHA-384 hash, HMAC-SHA384 (+ verify), HKDF-SHA384,
`sha384_fi_exec`, `sha384Env`, and `sha384Mod_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha384

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Spec LeanQbe.T.Examples.Crypto.Sha384.Spec
open Std.ExtHashMap

/-! ### Streaming SHA-384 Context (`sha384_ctx_update` & `sha384_ctx_final`) -/
private theorem sep_swap2 {A B C : Mem 64 → Prop} :
    ∀ m, (A ⋆ (B ⋆ C)) m → (B ⋆ (A ⋆ C)) m := fun _ h => by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem sep_lift {X P Q : Mem 64 → Prop} (f : ∀ m, P m → Q m) :
    ∀ m, (X ⋆ P) m → (X ⋆ Q) m := fun _ hm => sep_mono_r f hm
private theorem sw_k {X Y P Q : Mem 64 → Prop} (f : ∀ m, P m → Q m) :
    ∀ m, (X ⋆ (Y ⋆ P)) m → (X ⋆ (Y ⋆ Q)) m := sep_lift (sep_lift f)
private theorem s0 {A B C : Mem 64 → Prop} :
    ∀ m, (A ⋆ (B ⋆ C)) m → (B ⋆ (A ⋆ C)) m := sep_swap2
private theorem s1 {X A B C : Mem 64 → Prop} :
    ∀ m, (X ⋆ (A ⋆ (B ⋆ C))) m → (X ⋆ (B ⋆ (A ⋆ C))) m := sep_lift s0
private theorem s2 {X0 X1 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (A ⋆ (B ⋆ C)))) m → (X0 ⋆ (X1 ⋆ (B ⋆ (A ⋆ C)))) m := sep_lift s1
private theorem s3 {X0 X1 X2 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (A ⋆ (B ⋆ C))))) m → (X0 ⋆ (X1 ⋆ (X2 ⋆ (B ⋆ (A ⋆ C))))) m := sep_lift s2
private theorem s4 {X0 X1 X2 X3 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (A ⋆ (B ⋆ C)))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (B ⋆ (A ⋆ C)))))) m := sep_lift s3
private theorem s5 {X0 X1 X2 X3 X4 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (A ⋆ (B ⋆ C))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (B ⋆ (A ⋆ C))))))) m := sep_lift s4
private theorem s6 {X0 X1 X2 X3 X4 X5 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (A ⋆ (B ⋆ C)))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (B ⋆ (A ⋆ C)))))))) m := sep_lift s5
private theorem s7 {X0 X1 X2 X3 X4 X5 X6 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (A ⋆ (B ⋆ C))))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (B ⋆ (A ⋆ C))))))))) m := sep_lift s6
private theorem s8 {X0 X1 X2 X3 X4 X5 X6 X7 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (A ⋆ (B ⋆ C)))))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (B ⋆ (A ⋆ C)))))))))) m := sep_lift s7
private theorem s9 {X0 X1 X2 X3 X4 X5 X6 X7 X8 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (X8 ⋆ (A ⋆ (B ⋆ C))))))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (X8 ⋆ (B ⋆ (A ⋆ C))))))))))) m :=
  sep_lift s8
private theorem s10 {X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (X8 ⋆ (X9 ⋆ (A ⋆ (B ⋆ C)))))))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (X8 ⋆ (X9 ⋆ (B ⋆ (A ⋆ C)))))))))))) m :=
  sep_lift s9
private theorem s11 {X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (X8 ⋆ (X9 ⋆ (X10 ⋆ (A ⋆ (B ⋆ C)))))))))))))
      m → (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (X8 ⋆ (X9 ⋆ (X10 ⋆
      (B ⋆ (A ⋆ C))))))))))))) m := sep_lift s10
@[expose] public def sha384CtxUpdateSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, total, data, len, kptr, ()) m Q _ =>
    ∃ (acc sbs : List UInt8) (R : Mem 64 → Prop),
      total.toNat = acc.length ∧ len.toNat ≤ sbs.length ∧ sbs.length ≤ 2 ^ 64 ∧
      acc.length + len.toNat < 2 ^ 61 ∧
      (Sha384CtxMem acc ctx ⋆ bytes data sbs ⋆ array64 kptr k512Words ⋆ R) m ∧
      ∀ m', (Sha384CtxMem (acc ++ sbs.take len.toNat) ctx ⋆
        bytes data sbs ⋆ array64 kptr k512Words ⋆ R) m' →
        Q (BitVec.ofNat 64 (acc.length + len.toNat), ()) m'
public theorem sha384CtxUpdate_wp {Γ : Env} (hCopy : Γ.Has "sha384_copy_bytes" sha384CopyBytesSpec)
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hCompB : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec) :
    ∀ xs m Q X, sha384CtxUpdateSpec xs m Q X → Func.wp Γ sha384CtxUpdateFn.body xs m Q X := by
  rintro ⟨ctx, total, data, len, kptr, ⟨⟩⟩ m Q X
    ⟨acc, sbs, R, htotEq, hlenLe, hsFit, htotBound, hm, hQ⟩
  let bs := sbs.take len.toNat; let sbsRest := sbs.drop len.toNat
  have hbsLen : bs.length = len.toNat := List.length_take_of_le hlenLe
  have htotBv : total = BitVec.ofNat 64 acc.length :=
    BitVec.eq_of_toNat_eq (by rw [htotEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hlenBv : len = BitVec.ofNat 64 bs.length :=
    BitVec.eq_of_toNat_eq (by rw [hbsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hEqSbs : bytes data sbs =
      (bytes data bs ⋆ bytes (data + BitVec.ofNat 64 bs.length) sbsRest) := by
    conv => lhs; rw [← List.take_append_drop len.toNat sbs]
    exact bytes_append_sep data bs sbsRest
      (by rw [← List.length_append]; dsimp only [bs, sbsRest]
          rw [List.take_append_drop]; exact hsFit)
  let R0 := bytes (data + BitVec.ofNat 64 bs.length) sbsRest ⋆ R
  have hm0 : (Sha384CtxMem acc ctx ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ R0) m := by
    rw [hEqSbs] at hm; dsimp only [R0]; exact sep_ac hm
  have hQ0 : ∀ m', (Sha384CtxMem (acc ++ bs) ctx ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ R0) m'
      → Q (BitVec.ofNat 64 (acc.length + bs.length), ()) m' := by
    intro m' hm'; have hmRe : (Sha384CtxMem (acc ++ bs) ctx ⋆ (bytes data bs ⋆ bytes (data +
      BitVec.ofNat 64 bs.length) sbsRest) ⋆ array64 kptr k512Words ⋆ R) m' := by
      dsimp only [R0] at hm'; exact sep_ac hm'
    rw [← hEqSbs] at hmRe; rw [hbsLen]; exact hQ m' hmRe
  rw [htotBv, hlenBv]; dsimp only [Func.wp, sha384CtxUpdateFn]; t_wp_unfold
  refine wp_join_group (fun (totA, datA, lenA, ()) mA => ∃ (accA bsA : List UInt8)
      (RA : Mem 64 → Prop), accA.length % 128 = 0 ∧ totA = BitVec.ofNat 64 accA.length ∧
      lenA = BitVec.ofNat 64 bsA.length ∧ bsA.length ≤ 2 ^ 64 ∧ accA.length + bsA.length =
      acc.length + bs.length ∧ accA ++ bsA = acc ++ bs ∧ (Sha384CtxMem accA ctx ⋆ bytes datA bsA ⋆
      array64 kptr k512Words ⋆ RA) mA ∧ (∀ m', (Sha384CtxMem (accA ++ bsA) ctx ⋆ bytes datA bsA ⋆
      array64 kptr k512Words ⋆ RA) m' → (Sha384CtxMem (acc ++ bs) ctx ⋆ bytes data bs ⋆
      array64 kptr k512Words ⋆ R0) m')) ?_ ?_
  · rintro _ ⟨totA, datA, lenA, ⟨⟩⟩ mA ⟨accA, bsA, RA, halA, rfl, rfl, hbsAFit, hsumA, _, hmA, hcA⟩
    dsimp only [Blocks.get_here]; t_wp_unfold; let q := bsA.length / 128; let rA := bsA.length % 128
    rw [bv64_lshr7_nat bsA.length (by omega), bv64_and127_nat bsA.length (by omega)]
    rw [sha384CtxMem_aligned halA] at hmA; let RB := region (ctx + 64) 128 ⋆ RA
    have hqbv : (BitVec.ofNat 64 q).toNat = q := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine stepCompB384_wp hCompB (init := sha384Chain accA) (bs := bsA) hqbv (by omega) hbsAFit
      (R := RB) (by
        dsimp only [RB]
        rw [show ctx + 64 = ctx + BitVec.ofNat 64 64 from rfl,
          show ctx + 192 = ctx + BitVec.ofNat 64 192 from rfl] at hmA ⊢
        exact sep_ac hmA) fun m1 hm1 => ?_
    t_wp_unfold; rw [bv64_shl7_nat q (by omega)]
    let fullA := bsA.take (128 * q); let tailA := bsA.drop (128 * q)
    have hfullALen : fullA.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
    have htailALen : tailA.length = rA := by dsimp [tailA, rA]; rw [List.length_drop]; omega
    have hEqBsA : bytes datA bsA =
        (bytes datA fullA ⋆ bytes (datA + BitVec.ofNat 64 (128 * q)) tailA) := by
      conv => lhs; rw [← List.take_append_drop (128 * q) bsA]
      rw [bytes_append_sep datA fullA tailA
        (by rw [← List.length_append]; dsimp only [fullA, tailA]
            rw [List.take_append_drop]; exact hbsAFit),
        hfullALen]
    have hreg128 : region (ctx + 64) 128 =
        (region (ctx + 64) rA ⋆ region (ctx + 64 + BitVec.ofNat 64 rA) (128 - rA)) := by
      have hs := region_split (a := ctx + 64) (n1 := rA) (n2 := 128 - rA) (by omega)
      rwa [show rA + (128 - rA) = 128 by omega] at hs
    let RC := region (ctx + 64 + BitVec.ofNat 64 rA) (128 - rA) ⋆ array64 ctx (sha512CompressBlocks
      q (sha384Chain accA) bsA 0).toList ⋆ bytes datA fullA ⋆ array64 kptr k512Words ⋆
      region (ctx + 192) 128 ⋆ RA
    have hrbv : (BitVec.ofNat 64 rA).toNat = rA := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine stepCopy384_wp hCopy hrbv (by rw [htailALen]; exact Nat.le_refl _) (by omega) (R := RC)
      (by dsimp only [RB] at hm1; rw [hEqBsA, hreg128] at hm1; dsimp only [RC, q, rA] at hm1 ⊢
          rw [show ctx + 64 = ctx + BitVec.ofNat 64 64 from rfl,
            show ctx + 192 = ctx + BitVec.ofNat 64 192 from rfl] at hm1 ⊢
          exact sep_ac hm1) fun m2 hm2 => ?_
    t_wp_unfold; rw [List.take_of_length_le (by rw [htailALen]; exact Nat.le_refl _)] at hm2
    rw [bv64_add_nat accA.length bsA.length (by omega), hsumA]
    have ⟨hChainEq, hTailEq⟩ := sha384Chain_append_aligned accA bsA halA
    have hmodEq : (accA ++ bsA).length % 128 = rA := by rw [List.length_append]; dsimp [rA]; omega
    refine hQ0 m2 (hcA m2 ?_); dsimp only [Sha384CtxMem]; rw [hmodEq, hChainEq, hTailEq, hEqBsA]
    dsimp only [RC, tailA, q, rA] at hm2 ⊢; exact sep_ac hm2
  · intro JAligned hJ; t_wp_unfold; let r := acc.length % 128
    rw [bv64_and127_nat acc.length (by omega)]
    by_cases hr0 : r = 0
    · refine ⟨fun _ => ?_, fun hne => absurd (by dsimp [r] at hr0; rw [hr0]; rfl) hne⟩
      exact hJ (BitVec.ofNat 64 acc.length, data, BitVec.ofNat 64 bs.length, ()) m
        ⟨acc, bs, R0, hr0, rfl, rfl, by omega, rfl, rfl, hm0, fun _ h => h⟩
    · have hrNe : BitVec.ofNat 64 r ≠ 0 := fun h => hr0 (by
        have := congrArg BitVec.toNat h
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
      refine ⟨fun heq => absurd heq hrNe, fun _ => ?_⟩; let need := 128 - r
      rw [show (128 : BitVec 64) - BitVec.ofNat 64 r = BitVec.ofNat 64 need from
        bv64_sub_nat 128 r (by omega) (by decide)]
      by_cases hcan : need ≤ bs.length
      · rw [bv64_ule_nat need bs.length (by omega) (by omega), decide_eq_true hcan]
        refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
        have hneedBv : (BitVec.ofNat 64 need).toNat = need := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only [Sha384CtxMem] at hm0
        let Rfill := array64 ctx (sha384Chain acc).toList ⋆ bytes (ctx + 64) (sha384Tail acc) ⋆
          region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R0
        have hhm0 : (region (ctx + 64 + BitVec.ofNat 64 (acc.length % 128)) need ⋆ bytes data bs ⋆
            Rfill) m := by dsimp only [Rfill, need, r]; exact sep_ac hm0
        refine stepCopy384_wp hCopy hneedBv hcan (by omega) (R := Rfill)
          hhm0 fun m1 hm1 => ?_
        let fullBlk := sha384Tail acc ++ bs.take need
        have hfullBlkLen : fullBlk.length = 128 := by
          simp [fullBlk, sha384Tail_length, List.length_take_of_le hcan]; omega
        have hEqFull : bytes (ctx + 64) fullBlk = (bytes (ctx + 64) (sha384Tail acc) ⋆
            bytes (ctx + 64 + BitVec.ofNat 64 r) (bs.take need)) := by
          dsimp only [fullBlk]; rw [bytes_append_sep (ctx + 64) (sha384Tail acc) (bs.take need)
            (by rw [sha384Tail_length, List.length_take_of_le hcan]; omega), sha384Tail_length]
        have hmComp : (array64 ctx (sha384Chain acc).toList ⋆ bytes (ctx + 64) fullBlk ⋆
            array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ (bytes data bs ⋆ R0)) m1 := by
          dsimp only [Rfill] at hm1
          have hm1' : (array64 ctx (sha384Chain acc).toList ⋆ (bytes (ctx + 64) (sha384Tail acc) ⋆
            bytes (ctx + 64 + BitVec.ofNat 64 r) (bs.take need)) ⋆ array64 kptr k512Words ⋆
            region (ctx + 192) 128 ⋆ (bytes data bs ⋆ R0)) m1 := by
            dsimp only [r]
            simp only [sep_assoc] at hm1 ⊢
            have h1 := sep_swap2 _ (sep_lift sep_swap2 _ hm1)
            have h2 := sep_lift sep_swap2 _ (sw_k sep_swap2 _ h1)
            have h3 := sep_lift (sw_k sep_swap2) _ h2
            have h4 := sw_k (sw_k sep_swap2) _ h3
            have h5 := sep_lift (sw_k sep_swap2) _ h4
            exact h5
          rwa [← hEqFull] at hm1'
        refine wp_compressW_call hCompW ctx (ctx + 64) kptr (ctx + 192) (sha384Chain acc) fullBlk
          (bytes data bs ⋆ R0) hfullBlkLen hmComp fun m2 hm2 => ?_
        t_wp_unfold; let acc1 := acc ++ bs.take need; let bs1 := bs.drop need
        have ⟨hal1, hChain1, happ1⟩ := sha384Chain_fill_partial acc bs hcan
        have hacc1Len : acc1.length = acc.length + need := by
          simp [acc1, List.length_take_of_le hcan]
        have hbs1Len : bs1.length = bs.length - need := by simp [bs1]
        rw [bv64_add_nat acc.length need (by omega), bv64_sub_nat bs.length need hcan (by omega),
          ← hacc1Len, ← hbs1Len]
        have hEqBs1 : bytes data bs =
            (bytes data (bs.take need) ⋆ bytes (data + BitVec.ofNat 64 need) bs1) := by
          conv => lhs; rw [← List.take_append_drop need bs]
          rw [bytes_append_sep data (bs.take need) bs1
              (by rw [← List.length_append]; dsimp only [bs1]; rw [List.take_append_drop]; omega),
            List.length_take_of_le hcan]
        have hmReg := sep_bytes_to_region (a := ctx + 64) (n := 128) (R := array64 ctx
          (sha512Compress (sha384Chain acc) (Block512.ofBytesBE fullBlk)).toList ⋆
          array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ bytes data bs ⋆ R0)
          hfullBlkLen (sep_ac hm2)
        have hCh : sha384Chain acc1 =
            sha512Compress (sha384Chain acc) (Block512.ofBytesBE fullBlk 0) := by
          dsimp only [acc1, fullBlk, need, r]; exact hChain1
        have hmCtx1 : (Sha384CtxMem acc1 ctx ⋆ bytes (data + BitVec.ofNat 64 need) bs1 ⋆
            array64 kptr k512Words ⋆ (bytes data (bs.take need) ⋆ R0)) m2 := by
          rw [sha384CtxMem_aligned hal1, hCh]; rw [hEqBs1] at hmReg; exact sep_ac hmReg
        have happ' : acc1 ++ bs1 = acc ++ bs := by dsimp only [acc1, bs1, need, r]; exact happ1
        exact hJ _ m2 ⟨acc1, bs1, bytes data (bs.take need) ⋆ R0, hal1, rfl, rfl, by omega,
          by omega, happ', hmCtx1, fun m3 hm3 => by
            rw [← happ']
            have hm3' : (Sha384CtxMem (acc1 ++ bs1) ctx ⋆ (bytes data (bs.take need) ⋆
              bytes (data + BitVec.ofNat 64 need) bs1) ⋆ array64 kptr k512Words ⋆ R0) m3 :=
              sep_ac hm3
            rwa [← hEqBs1] at hm3'⟩
      · rw [bv64_ule_nat need bs.length (by omega) (by omega), decide_eq_false hcan]
        refine ⟨fun hfalse => Bool.noConfusion hfalse, fun _ => ?_⟩
        have hbsBv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only [Sha384CtxMem] at hm0
        have hregSplit : region (ctx + 64 + BitVec.ofNat 64 r) (128 - r) = (region (ctx + 64 +
            BitVec.ofNat 64 r) bs.length ⋆ region (ctx + 64 + BitVec.ofNat 64 (r + bs.length))
            (128 - (r + bs.length))) := by
          have hs := region_split (a := ctx + 64 + BitVec.ofNat 64 r) (n1 := bs.length)
            (n2 := 128 - (r + bs.length)) (by omega)
          rw [show bs.length + (128 - (r + bs.length)) = 128 - r by omega,
            BitVec.add_assoc (ctx + 64), ← BitVec.ofNat_add] at hs; exact hs
        let Rshort := region (ctx + 64 + BitVec.ofNat 64 (r + bs.length)) (128 - (r + bs.length)) ⋆
          array64 ctx (sha384Chain acc).toList ⋆ bytes (ctx + 64) (sha384Tail acc) ⋆
          region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R0
        have hm0s : (region (ctx + 64 + BitVec.ofNat 64 (acc.length % 128)) bs.length ⋆
            bytes data bs ⋆ Rshort) m := by
          rw [show acc.length % 128 = r from rfl, hregSplit] at hm0
          dsimp only [Rshort, r] at hm0 ⊢; exact sep_ac hm0
        refine stepCopy384_wp hCopy (n := bs.length) hbsBv (Nat.le_refl _) (by omega) (R := Rshort)
          hm0s fun m1 hm1 => ?_
        t_wp_unfold; rw [List.take_of_length_le (Nat.le_refl _)] at hm1
        rw [bv64_add_nat acc.length bs.length (by omega)]
        have ⟨hChainS, hTailS⟩ := sha384Chain_append_short acc bs (by omega)
        have hmodS : (acc ++ bs).length % 128 = r + bs.length := by
          rw [List.length_append]; dsimp [r] at *; omega
        have hEqTailS : bytes (ctx + 64) (sha384Tail (acc ++ bs)) = (bytes (ctx + 64)
            (sha384Tail acc) ⋆ bytes (ctx + 64 + BitVec.ofNat 64 r) bs) := by
          rw [hTailS,
            bytes_append_sep (ctx + 64) (sha384Tail acc) bs (by rw [sha384Tail_length]; omega),
            sha384Tail_length]
        refine hQ0 m1 ?_; dsimp only [Sha384CtxMem]; rw [hmodS, hChainS, hEqTailS]
        dsimp only [Rshort, r] at hm1 ⊢
        simp only [sep_assoc] at hm1 ⊢
        -- hm1: Bnew ⋆ data_bs ⋆ regRem ⋆ A_ctx ⋆ B_tail ⋆ reg192 ⋆ K ⋆ R0
        have h1 := s0 _ (s1 _ (s2 _ hm1))
        have h2 := s1 _ (s2 _ (s3 _ h1))
        have h3 := s4 _ (s3 _ h2)
        exact h3
private theorem collapse_ctx320 {ctx : BitVec 64} {stW : List (BitVec 64)} {blkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hst : stW.length = 8) (hblk : blkBs.length = 128)
    (hm : (array64 ctx stW ⋆ bytes (ctx + 64) blkBs ⋆ region (ctx + 192) 128 ⋆ R) m) :
    (region ctx 320 ⋆ R) m := by
  have h1 := sep_array64_to_region (a := ctx) (n := 8)
    (R := bytes (ctx + 64) blkBs ⋆ region (ctx + 192) 128 ⋆ R) hst (by decide) (sep_ac hm)
  have h2 := sep_bytes_to_region (a := ctx + 64) (n := 128)
    (R := region ctx 64 ⋆ region (ctx + 192) 128 ⋆ R) hblk (sep_ac h1)
  have h3 := sep_region_merge (a := ctx) (n1 := 64) (n2 := 128) (R := region (ctx + 192) 128 ⋆ R)
    (by decide) (by rw [show BitVec.ofNat 64 64 = 64#64 from rfl]; exact sep_ac h2)
  rw [show (64 + 128 : Nat) = 192 from rfl] at h3
  exact sep_region_merge (a := ctx) (n1 := 192) (n2 := 128) (R := R) (by decide)
    (by rw [show BitVec.ofNat 64 192 = 192#64 from rfl]; exact sep_ac h3)
private theorem ctxFinal_finish_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) (hStoreBe : Γ.Has "sha384_store_be"
      sha384StoreBeSpec) (hZero : Γ.Has "sha384_memzero" sha384MemzeroSpec)
    {out ctx kptr : BitVec 64} {s1 : State512} {pfx sfx : List UInt8}
    {hi lo : BitVec 64} {acc : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hp : pfx.length = 112)
    (hs : sfx.length = 16) (hfin : sha512Compress s1 (Block512.ofBytesBE (pfx ++ u64ToBytesBE hi ++
      u64ToBytesBE lo)) = sha384State acc) (hm : (bytes (ctx + 64) (pfx ++ sfx) ⋆ (array64 ctx
      s1.toList ⋆ array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ region out 48 ⋆ R)) m) (hQ :
      ∀ m', (bytes out (sha384 acc) ⋆ region ctx 320 ⋆ array64 kptr k512Words ⋆ R) m' → Q () m') :
    let m1 := storeMem m i64 (ctx + 64#64 + 112#64) (bswapBits hi)
    storeOk m i64 (ctx + 64#64 + 112#64) ∧ storeOk m1 i64 (ctx + 64#64 + 120#64) ∧ wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w" (.var ctx, .var (ctx +
        64#64), .var kptr, .var (ctx + 192#64), ()) fun _ => .call (as := [i64, i64]) (bs := [])
        "sha384_store_be" (.var out, .var ctx, ()) fun _ => .call (as := [i64, i64]) (bs := [])
        "sha384_memzero" (.var ctx, .imm 320, ()) fun _ => .ret ())
      (storeMem m1 i64 (ctx + 64#64 + 120#64) (bswapBits lo)) := by
  obtain ⟨hok1, hok2, hm3⟩ := store_u64_be_112_120 (buf := ctx + 64#64) hp hs (hi := hi) (lo := lo)
    hm
  let blk := pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo
  have hblkLen : blk.length = 128 := by simp [blk, hp, u64ToBytesBE_length]
  refine ⟨hok1, hok2, wp_compressW_call hCompW ctx (ctx + 64#64) kptr (ctx + 192#64) s1 blk
    (region out 48 ⋆ R) hblkLen (by dsimp only [blk]; exact sep_ac hm3) fun m4 hm4 => ?_⟩
  rw [hfin] at hm4
  refine wp_call_has hStoreBe (fun () m5 => (bytes out (sha384 acc) ⋆ array64 ctx (sha384State
      acc).toList ⋆ (bytes (ctx + 64) blk ⋆ region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R))
      m5) ⟨sha384State acc, bytes (ctx + 64) blk ⋆ region (ctx + 192) 128 ⋆ array64 kptr
        k512Words ⋆ R, by dsimp only [vals, Arg.val]; exact sep_ac hm4, fun _ h => h⟩
    fun () m5 hm5 => ?_
  have hm5r := collapse_ctx320 (ctx := ctx) (stW := (sha384State acc).toList) (blkBs := blk)
    (state512_toList_length _) hblkLen (R := bytes out (sha384 acc) ⋆ array64 kptr k512Words ⋆ R)
    (sep_ac hm5)
  refine stepMemzero384_wp hZero (n := 320) rfl hm5r fun m6 hm6 => ?_
  t_wp_unfold
  exact hQ m6 (sep_ac (sep_bytes_to_region (a := ctx) (n := 320) List.length_replicate hm6))
@[expose] public def sha384CtxFinalSpec : Spec [i64, i64, i64, i64] [] :=
  fun (out, ctx, total, kptr, ()) m Q _ =>
    ∃ (acc : List UInt8) (R : Mem 64 → Prop), total.toNat = acc.length ∧ acc.length < 2 ^ 61 ∧
      (region out 48 ⋆ Sha384CtxMem acc ctx ⋆ array64 kptr k512Words ⋆ R) m ∧
      ∀ m', (bytes out (sha384 acc) ⋆ region ctx 320 ⋆ array64 kptr k512Words ⋆ R) m' → Q () m'
public theorem sha384CtxFinal_wp {Γ : Env} (hStoreBe : Γ.Has "sha384_store_be" sha384StoreBeSpec)
    (hZero : Γ.Has "sha384_memzero" sha384MemzeroSpec)
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) :
    ∀ xs m Q X, sha384CtxFinalSpec xs m Q X → Func.wp Γ sha384CtxFinalFn.body xs m Q X := by
  rintro ⟨out, ctx, total, kptr, ⟨⟩⟩ m Q X ⟨acc, R, htotEq, haccLt, hm, hQ⟩
  rw [show total = BitVec.ofNat 64 acc.length from
    BitVec.eq_of_toNat_eq (by rw [htotEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
  let r := acc.length % 128; let tail := sha384Tail acc
  have htailLen : tail.length = r := sha384Tail_length acc
  have hrLt : r < 128 := Nat.mod_lt _ (by decide)
  let hi := BitVec.ofNat 64 (8 * acc.length / 2 ^ 64); let lo := BitVec.ofNat 64 (8 * acc.length)
  have hhi_eq : (BitVec.ofNat 64 acc.length >>> 61 : BitVec 64) = hi := by
    rw [bv64_ushiftRight61_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlo_eq : (BitVec.ofNat 64 acc.length <<< 3 : BitVec 64) = lo := by
    apply BitVec.eq_of_toNat_eq; simp only [lo, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64), Nat.shiftLeft_eq, Nat.mul_comm 8]
  dsimp only [Func.wp, sha384CtxFinalFn]; t_wp_unfold
  rw [bv64_and127_nat acc.length (by omega)]; dsimp only [Sha384CtxMem] at hm
  have hreg1 : region (ctx + 64 + BitVec.ofNat 64 r) (128 - r) = (region (ctx + 64 +
      BitVec.ofNat 64 r) 1 ⋆ region (ctx + 64 + BitVec.ofNat 64 r + 1) (127 - r)) := by
    have hs := region_split (a := ctx + 64 + BitVec.ofNat 64 r) (n1 := 1) (n2 := 127 - r) (by omega)
    rwa [show 1 + (127 - r) = 128 - r by omega] at hs
  rw [show acc.length % 128 = r from rfl, show sha384Tail acc = tail from rfl, hreg1] at hm
  obtain ⟨hok80, hm1⟩ := store_region1_u8 0x80 (sep_ac hm : (region (ctx + 64 + BitVec.ofNat 64 r) 1
    ⋆ (region out 48 ⋆ array64 ctx (sha384Chain acc).toList ⋆ bytes (ctx + 64) tail ⋆ region (ctx +
      64 + BitVec.ofNat 64 r + 1) (127 - r) ⋆ region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆
      R)) m)
  refine ⟨hok80, ?_⟩
  rw [show (BitVec.ofNat 64 r).ult 112 = decide (r < 112) by
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]]
  have hstream := sha384_eq_stream_final acc; dsimp only at hstream
  rw [show sha384Tail acc = tail from rfl, show tail.length = r from htailLen] at hstream
  have hpad80 : ∀ k, tail.length + 1 + k ≤ 128 → bytes (ctx + 64) (tail ++ [0x80] ++
      List.replicate k 0) = (bytes (ctx + 64) tail ⋆ bytes (ctx + 64 + BitVec.ofNat 64 r) [0x80] ⋆
      bytes (ctx + 64 + BitVec.ofNat 64 r + 1) (List.replicate k 0)) := fun k hk => by
    have hlen1 : (tail ++ [0x80]).length = r + 1 := by simp [htailLen]
    have haddr1 : ctx + 64 + BitVec.ofNat 64 (r + 1) =
        ctx + 64 + BitVec.ofNat 64 r + 1 := by
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc (ctx + 64),
        bv64_add_nat r 1 (by omega)]
    rw [bytes_append_sep (ctx + 64) (tail ++ [0x80]) (List.replicate k 0) (by simp; omega),
      hlen1, haddr1, bytes_append_sep (ctx + 64) tail [0x80] (by simp [htailLen]; omega), htailLen]
  have htotNat : (BitVec.ofNat 64 acc.length).toNat = acc.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hhi_eq, htotNat, show BitVec.ofNat 64 (8 * acc.length) = lo from rfl,
    show acc.length % 128 = r from rfl]
  by_cases hr112 : r < 112
  · rw [decide_eq_true hr112]; refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
    rw [show (111 : BitVec 64) = BitVec.ofNat 64 111 from rfl, bv64_sub_nat 111 r (by omega)
      (by decide)]
    have hz1Bv : (BitVec.ofNat 64 (111 - r)).toNat = 111 - r := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hreg111 : region (ctx + 64 + BitVec.ofNat 64 r + 1) (127 - r) = (region (ctx + 64 +
        BitVec.ofNat 64 r + 1) (111 - r) ⋆ region (ctx + 64 + 112) 16) := by
      have hs := region_split (a := ctx + 64 + BitVec.ofNat 64 r + 1) (n1 := 111 - r) (n2 := 16)
        (by omega)
      have hp112 : ctx + 64 + BitVec.ofNat 64 r + 1 + BitVec.ofNat 64 (111 - r) =
          ctx + 64 + 112 := by
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc (ctx + 64),
          bv64_add_nat r 1 (by omega), BitVec.add_assoc (ctx + 64), bv64_add_nat (r + 1) (111 - r)
          (by omega), show r + 1 + (111 - r) = 112 by omega]; rfl
      rw [show (111 - r) + 16 = 127 - r by omega, hp112] at hs; exact hs
    rw [hreg111] at hm1
    let Rz1 := region (ctx + 64 + 112) 16 ⋆ bytes (ctx + 64 + BitVec.ofNat 64 r) [0x80] ⋆
      bytes (ctx + 64) tail ⋆ region out 48 ⋆ array64 ctx (sha384Chain acc).toList ⋆
      region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R
    refine stepMemzero384_wp hZero hz1Bv (R := Rz1) (by
      dsimp only [Rz1]; simp only [sep_assoc] at hm1 ⊢
      -- hm1: p80 ⋆ out ⋆ st ⋆ tail ⋆ reg111 ⋆ reg16 ⋆ reg192 ⋆ K ⋆ R
      have a1 := s0 _ (s1 _ (s2 _ (s3 _ hm1)))
      have a2 := s1 _ (s2 _ (s3 _ (s4 _ a1)))
      exact s3 _ (s4 _ a2)) fun m2 hm2 => ?_
    t_wp_unfold; dsimp only [Rz1] at hm2
    have hm2_n : (region (ctx + 64 + 112) 16 ⋆ (bytes (ctx + 64 + BitVec.ofNat 64 r + 1)
        (List.replicate (111 - r) 0) ⋆ bytes (ctx + 64 + BitVec.ofNat 64 r) [0x80] ⋆
        bytes (ctx + 64) tail ⋆ region out 48 ⋆ array64 ctx (sha384Chain acc).toList ⋆
        region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R)) m2 := by
      simp only [sep_assoc] at hm2 ⊢; exact sep_swap2 _ hm2
    obtain ⟨sfx, hsfxLen, hm2s⟩ := sep_region_to_bytes (a := ctx + 64 + 112) (n := 16)
      (R := bytes (ctx + 64 + BitVec.ofNat 64 r + 1) (List.replicate (111 - r) 0) ⋆
        bytes (ctx + 64 + BitVec.ofNat 64 r) [0x80] ⋆ bytes (ctx + 64) tail ⋆ region out 48 ⋆
        array64 ctx (sha384Chain acc).toList ⋆ region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R)
      hm2_n
    let rawPfx := tail ++ [0x80] ++ List.replicate (111 - r) 0
    have hrawP : rawPfx.length = 112 := by simp [rawPfx, htailLen]; omega
    have hEqPfx : bytes (ctx + 64) (rawPfx ++ sfx) = (bytes (ctx + 64) tail ⋆ bytes (ctx + 64 +
        BitVec.ofNat 64 r) [0x80] ⋆ bytes (ctx + 64 + BitVec.ofNat 64 r + 1) (List.replicate
        (111 - r) 0) ⋆ bytes (ctx + 64 + 112) sfx) := by
      rw [bytes_append_sep (ctx + 64) rawPfx sfx (by simp [hrawP, hsfxLen]), hrawP,
        hpad80 (111 - r) (by omega), show ctx + 64 + BitVec.ofNat 64 112 = ctx + 64 + 112 from rfl]
    exact ctxFinal_finish_wp hCompW hStoreBe hZero hrawP hsfxLen (by
      have hf := finalizeTail_bytes_short tail (htailLen.symm ▸ hr112) hi lo; dsimp only at hf
      rw [show 111 - tail.length = 111 - r by rw [htailLen]] at hf
      change sha512Compress (sha384Chain acc) (Block512.ofBytesBE (rawPfx ++ u64ToBytesBE hi ++
        u64ToBytesBE lo) 0) = _; rw [hf, ← hstream, ite_eq_left hr112])
      (by
        rw [hEqPfx]; simp only [sep_assoc] at hm2s ⊢
        -- hm2s: sfx ⋆ zero ⋆ p80 ⋆ tail ⋆ out ⋆ st ⋆ reg192 ⋆ K ⋆ R
        have z1 := s0 _ (s1 _ (s2 _ hm2s))
        have z2 := s1 _ (s2 _ z1)
        have z3 := s2 _ z2
        have z4 := s6 _ (s5 _ (s4 _ z3))
        exact s5 _ z4) hQ
  · rw [decide_eq_false hr112]; refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    rw [show (127 : BitVec 64) = BitVec.ofNat 64 127 from rfl, bv64_sub_nat 127 r (by omega)
      (by decide)]
    have hz2Bv : (BitVec.ofNat 64 (127 - r)).toNat = 127 - r := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let Rz2 := bytes (ctx + 64 + BitVec.ofNat 64 r) [0x80] ⋆ bytes (ctx + 64) tail ⋆ region out 48
      ⋆ array64 ctx (sha384Chain acc).toList ⋆ region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R
    refine stepMemzero384_wp hZero hz2Bv (R := Rz2) (by
      dsimp only [Rz2]; simp only [sep_assoc] at hm1 ⊢
      -- hm1: p80 ⋆ out ⋆ st ⋆ tail ⋆ reg127 ⋆ reg192 ⋆ K ⋆ R
      have w1 := s0 _ (s1 _ (s2 _ (s3 _ hm1)))
      exact s2 _ (s3 _ w1)) fun m2 hm2 => ?_
    let blk1 := tail ++ [0x80] ++ List.replicate (127 - r) 0
    have hblk1Len : blk1.length = 128 := by simp [blk1, htailLen]; omega
    refine wp_compressW_call hCompW ctx (ctx + 64) kptr (ctx + 192) (sha384Chain acc) blk1
      (region out 48 ⋆ R) hblk1Len (by
        dsimp only [Rz2] at hm2
        rw [show bytes (ctx + 64) blk1 = _ from hpad80 (127 - r) (by omega)]
        simp only [sep_assoc] at hm2 ⊢
        -- hm2: zero ⋆ p80 ⋆ tail ⋆ out ⋆ st ⋆ reg192 ⋆ K ⋆ R
        have u1 := sep_swap2 _ (sep_lift sep_swap2 _ hm2)
        have u2 := sep_lift sep_swap2 _ u1
        -- tail ⋆ p80 ⋆ zero ⋆ out ⋆ st ⋆ reg192 ⋆ K ⋆ R
        have u3 := sw_k (sep_lift sep_swap2) _ u2
        -- tail ⋆ p80 ⋆ zero ⋆ st ⋆ out ⋆ reg192 ⋆ K ⋆ R
        have u4 := sep_swap2 _ (sep_lift sep_swap2 _ (sw_k sep_swap2 _ u3))
        -- st ⋆ tail ⋆ p80 ⋆ zero ⋆ out ⋆ reg192 ⋆ K ⋆ R
        have u5 := sw_k (sw_k (sep_lift sep_swap2)) _ (sw_k (sw_k sep_swap2) _ u4)
        exact s4 _ u5)
      fun m3 hm3 => ?_
    let st1 := sha512Compress (sha384Chain acc) (Block512.ofBytesBE blk1)
    have hm3r := sep_bytes_to_region (a := ctx + 64) (n := 128) (R := array64 ctx st1.toList ⋆
      array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ region out 48 ⋆ R) hblk1Len (sep_ac hm3)
    have hreg112 := sep_region_split (a := ctx + 64) (n1 := 112) (n2 := 16) (R := array64 ctx
      st1.toList ⋆ array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ region out 48 ⋆ R)
      (by decide) (by rw [show (112 + 16 : Nat) = 128 from rfl]; exact hm3r)
    let Rz112 := region (ctx + 64 + 112) 16 ⋆ array64 ctx st1.toList ⋆
      array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ region out 48 ⋆ R
    refine stepMemzero384_wp hZero (n := 112) rfl (R := Rz112)
      (by dsimp only [Rz112]
          rw [show ctx + 64 + BitVec.ofNat 64 112 = ctx + 64 + 112 from rfl] at hreg112
          exact sep_ac hreg112) fun m4 hm4 => ?_
    t_wp_unfold; dsimp only [Rz112] at hm4
    obtain ⟨sfx2, hsfx2Len, hm4s⟩ := sep_region_to_bytes (a := ctx + 64 + 112) (n := 16)
      (R := bytes (ctx + 64) (List.replicate 112 0) ⋆ array64 ctx st1.toList ⋆
        array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ region out 48 ⋆ R) (sep_ac hm4)
    have hEqPfx2 : bytes (ctx + 64) (List.replicate 112 0 ++ sfx2) =
        (bytes (ctx + 64) (List.replicate 112 0) ⋆ bytes (ctx + 64 + 112) sfx2) := by
      rw [bytes_append_sep (ctx + 64) (List.replicate 112 0) sfx2 (by simp [hsfx2Len]),
        List.length_replicate]; rfl
    exact ctxFinal_finish_wp hCompW hStoreBe hZero List.length_replicate hsfx2Len (by
      have hf1 := finalizeTail_bytes_long tail (htailLen.symm ▸ hrLt)
      have hf2 := lenOnlyBlock_ofBytesBE hi lo; dsimp only at hf1 hf2
      rw [show 127 - tail.length = 127 - r by rw [htailLen]] at hf1
      change sha512Compress (sha512Compress (sha384Chain acc) (Block512.ofBytesBE blk1 0))
        (Block512.ofBytesBE (List.replicate 112 (0 : UInt8) ++ u64ToBytesBE hi ++ u64ToBytesBE lo)
        0) = _; rw [hf1, hf2, ← hstream, ite_eq_right hr112])
      (by rw [hEqPfx2]; exact sep_ac hm4s) hQ

/-! ## 4. One-Shot SHA-384, HMAC-SHA384, HKDF-SHA384, & `sha384_fi_exec` -/
private theorem wp_initIv384_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (h : Γ.Has "sha384_init_iv" sha384InitIvSpec) (st : BitVec 64) (R : Mem 64 → Prop)
    {m : Mem 64} {k : Unit → Expr Val Cont rs} (hm : (region st 64 ⋆ R) m) (hk : ∀ m', (array64
      st initState384.toList ⋆ R) m' → wp Γ Q X (k ()) m') : wp Γ Q X (.call (as := [i64]) (bs :=
      []) "sha384_init_iv" (.var st, ()) k) m :=
  wp_call_has h (fun _ m' => (array64 st initState384.toList ⋆ R) m') ⟨R, hm, fun _ h => h⟩
    fun _ => hk
private theorem wp_initK_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (h : Γ.Has "sha512_init_k" sha512InitKSpec) (kptr : BitVec 64) (R : Mem 64 → Prop)
    {m : Mem 64} {k : Unit → Expr Val Cont rs} (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m',
      (array64 kptr k512Words ⋆ R) m' → wp Γ Q X (k ()) m') : wp Γ Q X (.call (as := [i64]) (bs :=
      []) "sha512_init_k" (.var kptr, ()) k) m :=
  wp_call_has h (fun _ m' => (array64 kptr k512Words ⋆ R) m') ⟨R, hm, fun _ h => h⟩ fun _ => hk
private theorem wp_sha384_fin_store {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hFin : Γ.Has "sha512_finalize_tail" sha512FinalizeTailSpec) (hStore : Γ.Has "sha384_store_be"
      sha384StoreBeSpec) {out st data tailp rem tot kptr wk256 : BitVec 64} {pfxLen : Nat}
    {s1 : State512} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (htail : tailp = data +
      BitVec.ofNat 64 (128 * (bs.length / 128))) (hrem : rem.toNat = (bs.drop (128 * (bs.length /
      128))).length) (hdrop : (bs.drop (128 * (bs.length / 128))).length < 128) (htot : tot.toNat =
      bs.length + pfxLen) (hle : bs.length ≤ 2 ^ 64) (hm : (array64 st s1.toList ⋆ bytes tailp
      (bs.drop (128 * (bs.length / 128))) ⋆ array64 kptr k512Words ⋆ region wk256
      finalizeWorkBytes ⋆ (bytes data (bs.take (128 * (bs.length / 128))) ⋆ region out 48 ⋆ R)) m)
    {k : Unit → Expr Val Cont rs}
    (hk : ∀ st2 m', st2 = sha512FinalizeTail s1 (bs.drop (128 * (bs.length / 128)))
        (bs.length + pfxLen) →
      (bytes out st2.toBytesBE48 ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
        region wk256 256 ⋆ array64 st st2.toList ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
      "sha512_finalize_tail" (.var st, .var tailp, .var rem, .var tot, .var kptr, .var wk256, ())
      fun _ => Expr.call (as := [i64, i64]) (bs := []) "sha384_store_be" (.var out, .var st, ())
      k) m := by
  let st2 := sha512FinalizeTail s1 (bs.drop (128 * (bs.length / 128))) (bs.length + pfxLen)
  refine wp_call_has hFin (fun _ m1 => (array64 st st2.toList ⋆ bytes tailp (bs.drop (128 *
      (bs.length / 128))) ⋆ array64 kptr k512Words ⋆ region wk256 finalizeWorkBytes ⋆ (bytes data
      (bs.take (128 * (bs.length / 128))) ⋆ region out 48 ⋆ R)) m1) ⟨s1, _, _, hrem, hdrop, hm,
      fun m1 hm1 => by dsimp only [st2]; rw [← htot]; exact hm1⟩ ?_
  rintro ⟨⟩ m1 hm1
  have hsp_bs := bytes_split_at data bs (128 * (bs.length / 128)) (Nat.mul_div_le _ _) hle
  rw [htail] at hm1
  have hm1_st : (region out 48 ⋆ array64 st st2.toList ⋆ (bytes data bs ⋆ array64 kptr k512Words
      ⋆ region wk256 256 ⋆ R)) m1 := by rw [hsp_bs]; exact sep_ac hm1
  exact wp_call_has hStore (fun _ m2 => (bytes out st2.toBytesBE48 ⋆ array64 st st2.toList ⋆
      (bytes data bs ⋆ array64 kptr k512Words ⋆ region wk256 256 ⋆ R)) m2)
    ⟨st2, _, hm1_st, fun _ h => h⟩ fun _ m2 hm2 => hk st2 m2 rfl (sep_ac hm2)
private theorem wp_sha384_stream_k {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBlk : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec)
    (hFin : Γ.Has "sha512_finalize_tail" sha512FinalizeTailSpec)
    (hStore : Γ.Has "sha384_store_be" sha384StoreBeSpec)
    {out st data dlen kptr wk256 tot : BitVec 64} {pfxLen : Nat} {s0 : State512}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = dlen.toNat)
    (htot : tot.toNat = bs.length + pfxLen)
    (hm : (array64 st s0.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
      region wk256 256 ⋆ region out 48 ⋆ R) m)
    {k : Unit → Expr Val Cont rs}
    (hk : ∀ st2 m',
      let q := bs.length / 128; let st1 := sha512CompressBlocks q s0 bs 0
      st2 = sha512FinalizeTail st1 (bs.drop (128 * q)) (bs.length + pfxLen) →
      (bytes out st2.toBytesBE48 ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
        region wk256 256 ⋆ array64 st st2.toList ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := []) "sha512_compress_blocks"
      (.var st, .var data, .var (dlen >>> 7), .var kptr, .var wk256, ()) fun _ =>
      .let_ (op1 (.not i64) (.imm 127)) fun (mask, _) =>
      .let_ (op2 (.and i64) (.var dlen) (.var mask)) fun (al, _) =>
      .let_ (op2 (.add i64) (.var data) (.var al)) fun (tailp, _) =>
      .let_ (op2 (.and i64) (.var dlen) (.imm 127)) fun (rem, _) =>
      Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "sha512_finalize_tail"
        (.var st, .var tailp, .var rem, .var tot, .var kptr, .var wk256, ()) fun _ =>
      Expr.call (as := [i64, i64]) (bs := []) "sha384_store_be" (.var out, .var st, ()) k) m := by
  obtain ⟨hq, hrem_s, halign_s⟩ := bv64_stream_split dlen
  have hsp := sep_region_split (a := wk256) (n1 := 128) (n2 := 128)
    (R := array64 st s0.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ region out 48 ⋆ R)
    (by decide) (by rw [show (128 + 128 : Nat) = 256 from rfl]; exact sep_ac hm)
  let q := bs.length / 128; let st1 := sha512CompressBlocks q s0 bs 0
  have hbs_lt : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt dlen.isLt
  have hnb : 128 * (dlen >>> 7 : BitVec 64).toNat ≤ bs.length := by
    rw [hq, ← hlen]; exact Nat.mul_div_le _ _
  refine wp_call_has hBlk (fun _ m1 => (array64 st st1.toList ⋆ bytes data bs ⋆ array64 kptr
      k512Words ⋆ region wk256 128 ⋆ (region (wk256 + 128) 128 ⋆ region out 48 ⋆ R)) m1)
    ⟨s0, bs, region (wk256 + 128) 128 ⋆ region out 48 ⋆ R, hnb, hbs_lt, by
      dsimp only [vals, Arg.val]
      rw [show wk256 + BitVec.ofNat 64 128 = wk256 + 128 from rfl] at hsp
      exact sep_ac hsp, fun m1 hm1 => by simpa [q, hq, ← hlen, st1] using hm1⟩ ?_
  rintro ⟨⟩ m1 hm1
  have hm1_w := sep_region_merge (a := wk256) (n1 := 128) (n2 := 128)
    (R := array64 st st1.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ region out 48 ⋆ R)
    (by decide) (by rw [show wk256 + BitVec.ofNat 64 128 = wk256 + 128 from rfl]; exact sep_ac hm1)
  rw [show (128 + 128 : Nat) = finalizeWorkBytes from rfl,
    bytes_split_at data bs (128 * q) (by omega) hbs_lt] at hm1_w; t_wp_unfold
  have hrem : (dlen &&& (127 : BitVec 64)).toNat =
      (bs.drop (128 * (bs.length / 128))).length := by
    rw [hrem_s, ← hlen, List.length_drop]; have := Nat.div_add_mod bs.length 128; omega
  rw [show data + (dlen &&& ~~~(127 : BitVec 64)) = data + BitVec.ofNat 64 (128 * (bs.length / 128))
    by rw [halign_s, ← hlen]]
  dsimp only [q, st1] at hm1_w
  exact wp_sha384_fin_store hFin hStore (out := out) (pfxLen := pfxLen) (s1 := st1) (R := R) rfl
    hrem (by rw [← hrem, hrem_s]; exact Nat.mod_lt _ (by decide)) htot hbs_lt (sep_ac hm1_w) hk
@[expose] public def sha384HashKSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, kptr, work, ()) m Q _ =>
    if mlen.toNat < maxMsgBytes then
      ∃ bs R, bs.length = mlen.toNat ∧
        (region out 48 ⋆ bytes msg bs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆ R) m ∧
        ∀ m', (bytes out (sha384 bs) ⋆ bytes msg bs ⋆ array64 kptr k512Words ⋆
          region work 320 ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
public theorem sha384HashK_wp {Γ : Env} (hIv : Γ.Has "sha384_init_iv" sha384InitIvSpec)
    (hBlk : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec) (hFin : Γ.Has
      "sha512_finalize_tail" sha512FinalizeTailSpec) (hStore : Γ.Has "sha384_store_be"
      sha384StoreBeSpec) : ∀ xs m Q X, sha384HashKSpec xs m Q X →
      Func.wp Γ sha384HashKFn.body xs m Q X := by
  rintro ⟨out, msg, mlen, kptr, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, sha384HashKFn]; t_wp_unfold
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · rwa [sha384HashKSpec, ite_eq_right ((bv64_ule_maxMsg mlen).1 hge)] at hspec
  · have hok := (bv64_ule_maxMsg mlen).2 hlt; rw [sha384HashKSpec, ite_eq_left hok] at hspec
    rcases hspec with ⟨bs, R, hbs, hm, hQ⟩
    have hsp := sep_region_split (a := work) (n1 := 64) (n2 := 256)
      (R := region out 48 ⋆ bytes msg bs ⋆ array64 kptr k512Words ⋆ R) (by decide)
      (by rw [show (64 + 256 : Nat) = 320 from rfl]; exact sep_ac hm)
    refine wp_initIv384_call hIv work
      (region (work + 64) 256 ⋆ region out 48 ⋆ bytes msg bs ⋆ array64 kptr k512Words ⋆ R)
      (by rw [show work + BitVec.ofNat 64 64 = work + 64 from rfl] at hsp; exact sep_ac hsp)
      fun m1 hm1 => ?_; t_wp_unfold
    refine wp_sha384_stream_k hBlk hFin hStore (out := out) (st := work) (wk256 := work + 64)
      (s0 := initState384) (tot := mlen) (pfxLen := 0) (R := R) hbs (by rw [hbs, Nat.add_zero])
      (sep_ac hm1) fun st2 m3 hst2 hm3 => ?_
    t_wp_unfold; have hst_eq := sha384Stream_eq [] bs (by simp)
    simp only [List.nil_append, List.length_nil, Nat.zero_div, Nat.zero_add] at hst_eq
    have hm3_r := sep_array64_to_region (a := work) (xs := st2.toList) (n := 8)
      (state512_toList_length st2) (R := bytes out _ ⋆ bytes msg bs ⋆ array64 kptr k512Words ⋆
        region (work + 64) 256 ⋆ R) (by decide) (sep_ac hm3)
    have hm3_m := sep_region_merge (a := work) (n1 := 64) (n2 := 256) (R := bytes out _ ⋆
      bytes msg bs ⋆ array64 kptr k512Words ⋆ R) (by decide) (sep_ac hm3_r)
    rw [show st2.toBytesBE48 = sha384 bs by rw [hst2]; exact hst_eq] at hm3_m
    exact hQ m3 (sep_ac hm3_m)
@[expose] public def sha384HashSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, work, ()) m Q _ =>
    if mlen.toNat < maxMsgBytes then ∃ bs R, bs.length = mlen.toNat ∧
      (region out 48 ⋆ bytes msg bs ⋆ region work sha384HashWorkBytes ⋆ R) m ∧
      ∀ m', (bytes out (sha384 bs) ⋆ bytes msg bs ⋆
        bytes work (List.replicate sha384HashWorkBytes 0) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
public theorem sha384Hash_wp {Γ : Env} (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hHashK : Γ.Has "sha384_hash_k" sha384HashKSpec) (hZero : Γ.Has "sha384_memzero"
      sha384MemzeroSpec) : ∀ xs m Q X, sha384HashSpec xs m Q X →
      Func.wp Γ sha384HashFn.body xs m Q X := by
  rintro ⟨out, msg, mlen, work, ⟨⟩⟩ m Q X hspec; dsimp only [Func.wp, sha384HashFn]; t_wp_unfold
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · rwa [sha384HashSpec, ite_eq_right ((bv64_ule_maxMsg mlen).1 hge)] at hspec
  · have hok := (bv64_ule_maxMsg mlen).2 hlt; rw [sha384HashSpec, ite_eq_left hok] at hspec
    rcases hspec with ⟨bs, R, hbs, hm, hQ⟩
    have hsp := sep_region_split (a := work) (n1 := 640) (n2 := 320)
      (R := region out 48 ⋆ bytes msg bs ⋆ R) (by decide)
      (by rw [show (640 + 320 : Nat) = sha384HashWorkBytes from rfl]; exact sep_ac hm)
    refine wp_initK_call hInitK work
      (region (work + 640) 320 ⋆ region out 48 ⋆ bytes msg bs ⋆ R)
      (by rw [show work + BitVec.ofNat 64 640 = work + 640 from rfl] at hsp; exact sep_ac hsp)
      fun m1 hm1 => ?_
    t_wp_unfold
    refine wp_call_has hHashK (fun r m2 => r = (1#64, ()) ∧ (bytes out (sha384 bs) ⋆
        bytes msg bs ⋆ array64 work k512Words ⋆ region (work + 640) 320 ⋆ R) m2)
      (by dsimp only [vals, Arg.val]; rw [sha384HashKSpec, ite_eq_left hok]
          exact ⟨bs, R, hbs, sep_ac hm1, fun _ h => ⟨rfl, h⟩⟩) ?_
    rintro _ m2 ⟨rfl, hm2⟩
    have hm2_r := sep_array64_to_region (a := work) (n := 80)
      (R := bytes out (sha384 bs) ⋆ bytes msg bs ⋆ region (work + 640) 320 ⋆ R)
      k512Words_length (by decide) (sep_ac hm2)
    have hm2_m := sep_region_merge (a := work) (n1 := 640) (n2 := 320)
      (R := bytes out (sha384 bs) ⋆ bytes msg bs ⋆ R) (by decide)
      (by rw [show work + BitVec.ofNat 64 640 = work + 640 from rfl]; exact sep_ac hm2_r)
    rw [show (640 + 320 : Nat) = sha384HashWorkBytes from rfl] at hm2_m
    refine stepMemzero384_wp hZero (n := sha384HashWorkBytes) rfl hm2_m fun m3 hm3 => ?_
    t_wp_unfold; exact hQ m3 (sep_ac hm3)
@[expose] public def hmacNormKey384Spec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (kblk, key, klen, kptr, work, ()) m Q _ =>
    ∃ (kbs : List UInt8) (R : Mem 64 → Prop), klen.toNat = kbs.length ∧ kbs.length < maxMsgBytes ∧
      (region kblk 128 ⋆ bytes key kbs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆ R) m ∧
      ∀ m', (bytes kblk (hmacNormalizeKey384 kbs) ⋆ bytes key kbs ⋆ array64 kptr k512Words ⋆
        region work 320 ⋆ R) m' → Q () m'
public theorem hmacNormKey384_wp {Γ : Env} (hZero : Γ.Has "sha384_memzero" sha384MemzeroSpec)
    (hHashK : Γ.Has "sha384_hash_k" sha384HashKSpec)
    (hCopy : Γ.Has "sha384_copy_bytes" sha384CopyBytesSpec) :
    ∀ xs m Q X, hmacNormKey384Spec xs m Q X → Func.wp Γ hmacNormKey384Fn.body xs m Q X := by
  rintro ⟨kblk, key, klen, kptr, work, ⟨⟩⟩ m Q X ⟨kbs, R, hklen, hkok, hm, hQ⟩
  dsimp only [Func.wp, hmacNormKey384Fn]
  let Rz := bytes key kbs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆ R
  refine stepMemzero384_wp hZero (n := 128) rfl (R := Rz) (by dsimp only [Rz]; exact sep_ac hm)
    fun m1 hm1 => ?_
  t_wp_unfold; rw [show (128 : BitVec 64).ult klen = decide (128 < kbs.length) by
    simp [BitVec.ult, hklen]]
  by_cases hlong : 128 < kbs.length
  · rw [decide_eq_true hlong]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    have hsp48 : bytes kblk (List.replicate 128 (0 : UInt8)) =
        (bytes kblk (List.replicate 48 0) ⋆ bytes (kblk + 48) (List.replicate 80 0)) := by
      rw [show List.replicate 128 (0 : UInt8) = List.replicate 48 0 ++ List.replicate 80 0 from rfl,
        bytes_append_sep kblk _ _ (by decide), List.length_replicate]; rfl
    rw [hsp48] at hm1
    have hmR48 := sep_bytes_to_region (a := kblk) (n := 48)
      (R := bytes (kblk + 48) (List.replicate 80 0) ⋆ Rz) List.length_replicate (sep_ac hm1)
    let Rhi := bytes (kblk + 48) (List.replicate 80 0) ⋆ R
    refine wp_call_has hHashK (fun r m2 => r = (1#64, ()) ∧ (bytes kblk (sha384 kbs) ⋆
        bytes key kbs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆ Rhi) m2) (by
      dsimp only [vals, Arg.val]; rw [sha384HashKSpec, ite_eq_left (hklen.symm ▸ hkok)]
      exact ⟨kbs, Rhi, hklen.symm, by dsimp only [Rz, Rhi] at hmR48 ⊢; exact sep_ac hmR48,
        fun _ h => ⟨rfl, h⟩⟩) ?_
    rintro _ m2 ⟨rfl, hm2⟩; t_wp_unfold
    have hEqNorm : bytes kblk (hmacNormalizeKey384 kbs) = (bytes kblk (sha384 kbs) ⋆ bytes (kblk +
        48) (List.replicate 80 0)) := by rw [show hmacNormalizeKey384 kbs = sha384 kbs ++
      List.replicate 80 0 by simp [hmacNormalizeKey384, hlong], bytes_append_sep kblk (sha384 kbs) _
      (by simp [sha384_length]), sha384_length]; rfl
    have hm2' : ((bytes kblk (sha384 kbs) ⋆ bytes (kblk + 48) (List.replicate 80 0)) ⋆ bytes key
        kbs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆ R) m2 := by
      dsimp only [Rhi] at hm2; exact sep_ac hm2
    rw [← hEqNorm] at hm2'; exact hQ m2 (sep_ac hm2')
  · rw [decide_eq_false hlong]; refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    have hkLe : kbs.length ≤ 128 := Nat.le_of_not_lt hlong
    have hspK : bytes kblk (List.replicate 128 (0 : UInt8)) =
        (bytes kblk (List.replicate kbs.length 0) ⋆
          bytes (kblk + BitVec.ofNat 64 kbs.length) (List.replicate (128 - kbs.length) 0)) := by
      rw [show List.replicate 128 (0 : UInt8) =
          List.replicate kbs.length 0 ++ List.replicate (128 - kbs.length) 0 by
        rw [← replicate_add]; congr 1; omega,
        bytes_append_sep kblk _ _ (by simp; omega), List.length_replicate]
    rw [hspK] at hm1
    have hmRk := sep_bytes_to_region (a := kblk) (n := kbs.length)
      (R := bytes (kblk + BitVec.ofNat 64 kbs.length) (List.replicate (128 - kbs.length) 0) ⋆ Rz)
      List.length_replicate (sep_ac hm1)
    let Rpad := bytes (kblk + BitVec.ofNat 64 kbs.length) (List.replicate (128 - kbs.length) 0) ⋆
      array64 kptr k512Words ⋆ region work 320 ⋆ R
    refine stepCopy384_wp hCopy hklen (Nat.le_refl _) (by omega) (R := Rpad)
      (by dsimp only [Rz, Rpad] at hmRk ⊢; exact sep_ac hmRk) fun m2 hm2 => ?_
    t_wp_unfold; rw [List.take_of_length_le (Nat.le_refl _)] at hm2
    have hEqNorm : bytes kblk (hmacNormalizeKey384 kbs) = (bytes kblk kbs ⋆ bytes (kblk +
        BitVec.ofNat 64 kbs.length) (List.replicate (128 - kbs.length) 0)) := by rw [show
      hmacNormalizeKey384 kbs = kbs ++ List.replicate (128 - kbs.length) 0 by simp
      [hmacNormalizeKey384, hlong], bytes_append_sep kblk kbs _ (by simp; omega)]
    have hm2' : ((bytes kblk kbs ⋆ bytes (kblk + BitVec.ofNat 64 kbs.length) (List.replicate (128 -
        kbs.length) 0)) ⋆ bytes key kbs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆ R) m2 := by
      dsimp only [Rpad] at hm2; exact sep_ac hm2
    rw [← hEqNorm] at hm2'; exact hQ m2 (sep_ac hm2')
private theorem stepNormKey384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hNormK : Γ.Has "hmac_norm_key384" hmacNormKey384Spec) {kblk key klen kptr work : BitVec 64}
    {kbs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hklen : klen.toNat = kbs.length) (hkok : kbs.length < maxMsgBytes)
    (hm : (region kblk 128 ⋆ bytes key kbs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆ R) m)
    (hk : ∀ m', (bytes kblk (hmacNormalizeKey384 kbs) ⋆ bytes key kbs ⋆ array64 kptr k512Words ⋆
      region work 320 ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "hmac_norm_key384" (as := [i64, i64, i64, i64, i64]) (bs := [])
      (.var kblk, .var key, .var klen, .var kptr, .var work, ()) k) m :=
  wp_call_has hNormK (fun () m' => (bytes kblk (hmacNormalizeKey384 kbs) ⋆ bytes key kbs ⋆
    array64 kptr k512Words ⋆ region work 320 ⋆ R) m')
    ⟨kbs, R, hklen, hkok, hm, fun _ h => h⟩ (fun () => hk)
@[expose] public def hmacOuterHash384Spec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (out, opad, idig, kptr, ctx, ()) m Q _ =>
    ∃ (opadBs idigBs : List UInt8) (R : Mem 64 → Prop), opadBs.length = 128 ∧ idigBs.length = 48 ∧
      (region out 48 ⋆ bytes opad opadBs ⋆ bytes idig idigBs ⋆
        array64 kptr k512Words ⋆ region ctx 320 ⋆ R) m ∧
      ∀ m', (bytes out (sha384 (opadBs ++ idigBs)) ⋆ bytes opad opadBs ⋆
        bytes idig idigBs ⋆ array64 kptr k512Words ⋆ region ctx 320 ⋆ R) m' → Q () m'
private theorem stepInitCtx384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hIv : Γ.Has "sha384_init_iv" sha384InitIvSpec) {ctx : BitVec 64}
    (R : Mem 64 → Prop) {k : Tup Val [] → Expr Val Cont rs} (hm : (region ctx 320 ⋆ R) m)
    (hk : ∀ m', (Sha384CtxMem [] ctx ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha384_init_iv" (as := [i64]) (bs := []) (.var ctx, ()) k) m := by
  have hm_sp := sep_region_split (a := ctx) (n1 := 64) (n2 := 256) (R := R) (by decide)
    (by rw [show (64 + 256 : Nat) = 320 from rfl]; exact hm)
  refine wp_call_has hIv (fun () m' => (array64 ctx initState384.toList ⋆
      region (ctx + BitVec.ofNat 64 64) 256 ⋆ R) m')
    ⟨region (ctx + BitVec.ofNat 64 64) 256 ⋆ R, by dsimp only [vals, Arg.val]; exact sep_ac hm_sp,
      by dsimp only [vals, Arg.val]; exact fun _ h => sep_ac h⟩ fun () m' hm' => ?_
  have hsp := region_split (a := ctx + BitVec.ofNat 64 64) (n1 := 128) (n2 := 128) (by decide)
  rw [show (128 + 128 : Nat) = 256 by decide, BitVec.add_assoc, ← BitVec.ofNat_add] at hsp
  rw [hsp] at hm'
  exact hk m' (by rw [sha384CtxMem_nil]; exact sep_ac hm')
private theorem stepFinal384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hFin : Γ.Has "sha384_ctx_final" sha384CtxFinalSpec) {out ctx tot kptr : BitVec 64}
    (acc : List UInt8) (R : Mem 64 → Prop) (htot : tot.toNat = acc.length)
    (hlt : acc.length < 2 ^ 61)
    (hm : (region out 48 ⋆ Sha384CtxMem acc ctx ⋆ array64 kptr k512Words ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ m', (bytes out (sha384 acc) ⋆ region ctx 320 ⋆ array64 kptr k512Words ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha384_ctx_final" (as := [i64, i64, i64, i64]) (bs := [])
      (.var out, .var ctx, .var tot, .var kptr, ()) k) m :=
  wp_call_has hFin (fun () m' => (bytes out (sha384 acc) ⋆ region ctx 320 ⋆ array64 kptr
      k512Words ⋆ R) m') ⟨acc, R, htot, hlt, hm, fun _ h => h⟩ (fun () => hk)
private theorem stepUpdate384_full_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hUpd : Γ.Has "sha384_ctx_update" sha384CtxUpdateSpec)
    {ctx tot data len kptr : BitVec 64} (acc sbs : List UInt8) (R : Mem 64 → Prop)
    (htot : tot.toNat = acc.length)
    (hlen : len.toNat = sbs.length) (hfit : sbs.length ≤ 2 ^ 64)
    (hbound : acc.length + sbs.length < 2 ^ 61) (hm : (Sha384CtxMem acc ctx ⋆ bytes data sbs ⋆
      array64 kptr k512Words ⋆ R) m) (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (Sha384CtxMem (acc ++ sbs) ctx ⋆ bytes data sbs ⋆ array64 kptr k512Words ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 (acc.length + sbs.length), ())) m') :
    wp Γ Q X (.call "sha384_ctx_update" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (.var ctx, .var tot, .var data, .var len, .var kptr, ()) k) m :=
  wp_call_has hUpd (fun r m' => r = (BitVec.ofNat 64 (acc.length + sbs.length), ()) ∧
      (Sha384CtxMem (acc ++ sbs) ctx ⋆ bytes data sbs ⋆ array64 kptr k512Words ⋆ R) m')
    ⟨acc, sbs, R, htot, Nat.le_of_eq hlen, hfit, hlen ▸ hbound, hm, fun m' hm' => by
      dsimp only [vals, Arg.val] at hm' ⊢
      rw [hlen] at hm' ⊢; rw [List.take_of_length_le (Nat.le_refl _)] at hm'; exact ⟨rfl, hm'⟩⟩
    fun ⟨_, ⟨⟩⟩ m' ⟨hr, hm'⟩ => hr ▸ hk m' hm'
public theorem hmacOuterHash384_wp {Γ : Env} (hInitIv : Γ.Has "sha384_init_iv" sha384InitIvSpec)
    (hUpdate : Γ.Has "sha384_ctx_update" sha384CtxUpdateSpec)
    (hFinal : Γ.Has "sha384_ctx_final" sha384CtxFinalSpec) :
    ∀ xs m Q X, hmacOuterHash384Spec xs m Q X → Func.wp Γ hmacOuterHash384Fn.body xs m Q X := by
  rintro ⟨out, opad, idig, kptr, ctx, ⟨⟩⟩ m Q X ⟨opadBs, idigBs, R, hopLen, hidLen, hm, hQ⟩
  dsimp only [Func.wp, hmacOuterHash384Fn]
  refine stepInitCtx384_wp hInitIv
    (bytes opad opadBs ⋆ bytes idig idigBs ⋆ array64 kptr k512Words ⋆ region out 48 ⋆ R)
    (sep_ac hm) fun m1 hm1 => ?_
  refine stepUpdate384_full_wp hUpdate [] opadBs (bytes idig idigBs ⋆ region out 48 ⋆ R) rfl
    (by simp [hopLen]) (by rw [hopLen]; decide) (by simp [hopLen]) (sep_ac hm1) _ fun m2 hm2 => ?_
  refine stepUpdate384_full_wp hUpdate opadBs idigBs (bytes opad opadBs ⋆ region out 48 ⋆ R)
    (by dsimp [Arg.val]; simp [hopLen]) (by simp [hidLen]) (by rw [hidLen]; decide)
    (by simp [hopLen, hidLen]) (sep_ac hm2) _ fun m3 hm3 => ?_
  refine stepFinal384_wp hFinal (opadBs ++ idigBs) (bytes opad opadBs ⋆ bytes idig idigBs ⋆ R)
    (by dsimp [Arg.val]; rw [List.length_append, hopLen, hidLen]; rfl)
    (by rw [List.length_append, hopLen, hidLen]; decide) (sep_ac hm3) fun m4 hm4 => ?_
  t_wp_unfold; exact hQ m4 (sep_ac hm4)

namespace Detail
public theorem region_hmacWorkBytes384 (wk : BitVec 64) :
    region wk hmacSha384WorkBytes = region wk 640 ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆
      region (wk + 1088) 48 ⋆ region (wk + 1136) 16 := by
  rw [show hmacSha384WorkBytes = 640 + (64 + (256 + (128 + (48 + 16)))) by decide,
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ← sep_assoc]; rfl
public theorem split_work1360 (ws : BitVec 64) : region ws hkdfExpandWorkBytes384 =
    (region ws 640 ⋆ region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆
      region (ws + 1088) 128 ⋆ region (ws + 1216) 48 ⋆ region (ws + 1264) 48 ⋆
      region (ws + 1312) 1 ⋆ region (ws + 1313) 47) := by
  rw [show hkdfExpandWorkBytes384 = 640 + (320 + (128 + (128 + (48 + (48 + (1 + 47)))))) from rfl,
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩
public theorem fi_split_po (po : BitVec 64) (outL wkL cap : Nat)
    (h1 : outL + wkL ≤ cap) (h2 : cap ≤ 2 ^ 64) :
    region po cap = (region po outL ⋆ region (po + BitVec.ofNat 64 outL) wkL ⋆
      region (po + BitVec.ofNat 64 (outL + wkL)) (cap - outL - wkL)) := by
  have hs1 : region po (outL + (cap - outL)) = region po outL ⋆ region (po + BitVec.ofNat 64 outL)
      (cap - outL) := region_split (by omega)
  have hs2 : region (po + BitVec.ofNat 64 outL) (wkL + (cap - outL - wkL)) = region (po +
      BitVec.ofNat 64 outL) wkL ⋆ region (po + BitVec.ofNat 64 (outL + wkL)) (cap - outL - wkL) :=
    by rw [region_split (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show outL + (cap - outL) = cap by omega] at hs1
  rw [show wkL + (cap - outL - wkL) = cap - outL by omega] at hs2; rw [hs1, hs2]; ac_rfl

end Detail
open Detail
private theorem stepXor384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hXor : Γ.Has "sha384_xor_pad128" sha384XorPad128Spec) {dst src padW : BitVec 64}
    (pad : UInt8) {sbs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hpw : padW = repByteWord64 pad) (hs : sbs.length = 128) (hm : (region dst 128 ⋆ bytes src
      sbs ⋆ R) m) (hk : ∀ m', (bytes dst (xorPad sbs pad) ⋆ bytes src sbs ⋆ R) m' → wp Γ Q X (k
      ()) m') : wp Γ Q X (.call "sha384_xor_pad128" (as := [i64, i64, i64]) (bs := [])
      (.var dst, .var src, .var padW, ()) k) m :=
  wp_call_has hXor (fun () m' => (bytes dst (xorPad sbs pad) ⋆ bytes src sbs ⋆ R) m')
    ⟨sbs, pad, R, hpw, hs, hm, fun _ h => h⟩ (fun () => hk)
private theorem stepOuterHash384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hOut : Γ.Has "hmac_outer_hash384" hmacOuterHash384Spec) {out opad idig kptr ctx : BitVec 64}
    {opadBs idigBs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hop : opadBs.length = 128) (hid : idigBs.length = 48) (hm : (region out 48 ⋆ bytes opad opadBs
      ⋆ bytes idig idigBs ⋆ array64 kptr k512Words ⋆ region ctx 320 ⋆ R) m) (hk : ∀ m', (bytes out
      (sha384 (opadBs ++ idigBs)) ⋆ bytes opad opadBs ⋆ bytes idig idigBs ⋆ array64 kptr k512Words ⋆
      region ctx 320 ⋆ R) m' → wp Γ Q X (k ()) m') : wp Γ Q X (.call "hmac_outer_hash384" (as :=
      [i64, i64, i64, i64, i64]) (bs := []) (.var out, .var opad, .var idig, .var kptr, .var ctx,
      ()) k) m :=
  wp_call_has hOut (fun () m' => (bytes out (sha384 (opadBs ++ idigBs)) ⋆ bytes opad opadBs ⋆
      bytes idig idigBs ⋆ array64 kptr k512Words ⋆ region ctx 320 ⋆ R) m')
    ⟨opadBs, idigBs, R, hop, hid, hm, fun _ h => h⟩ (fun () => hk)
private theorem wp_hmac_pad_compress384 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hXor : Γ.Has "sha384_xor_pad128" sha384XorPad128Spec) (hIv : Γ.Has "sha384_init_iv"
      sha384InitIvSpec) (hCw : Γ.Has "sha512_compress_w" sha512CompressWSpec) {wk : BitVec 64}
    (pad : UInt8) {k0 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hk0 : k0.length = 128) (hm :
      (region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ bytes (wk + 960) k0 ⋆ array64 wk k512Words
      ⋆ R) m) {k : Unit → Expr Val Cont rs} (hk : ∀ s1 m', s1 = sha512Compress initState384
      (Block512.ofBytesBE (xorPad k0 pad)) → (array64 (wk + 640) s1.toList ⋆ region (wk + 704) 256
      ⋆ bytes (wk + 960) k0 ⋆ array64 wk k512Words ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "sha384_xor_pad128" (.var (wk + 832),
      .var (wk + 960), .var (repByteWord64 pad), ()) fun _ => Expr.call (as := [i64]) (bs := [])
      "sha384_init_iv" (.var (wk + 640), ()) fun _ => Expr.call (as := [i64, i64, i64, i64])
      (bs := []) "sha512_compress_w" (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704),
      ()) k) m := by
  have hsp := sep_region_split (a := wk + 704) (n1 := 128) (n2 := 128)
    (R := region (wk + 640) 64 ⋆ bytes (wk + 960) k0 ⋆ array64 wk k512Words ⋆ R) (by decide)
    (by rw [show (128 + 128 : Nat) = 256 from rfl]; exact sep_ac hm)
  rw [show wk + 704 + BitVec.ofNat 64 128 = wk + 832 from by
    rw [BitVec.add_assoc]; rfl] at hsp
  let R1 := region (wk + 704) 128 ⋆ region (wk + 640) 64 ⋆ array64 wk k512Words ⋆ R
  refine stepXor384_wp hXor pad rfl hk0 (R := R1)
    (by dsimp only [R1]; exact sep_ac hsp) fun m1 hm1 => ?_
  let R2 := bytes (wk + 832) (xorPad k0 pad) ⋆ region (wk + 704) 128 ⋆ bytes (wk + 960) k0 ⋆
    array64 wk k512Words ⋆ R
  refine wp_initIv384_call hIv (wk + 640) R2
    (by dsimp only [R1] at hm1; dsimp only [R2]; exact sep_ac hm1) fun m2 hm2 => ?_
  refine wp_compressW_call hCw (wk + 640) (wk + 832) wk (wk + 704) initState384 (xorPad k0 pad)
    (bytes (wk + 960) k0 ⋆ R) (by simp [xorPad, hk0])
    (by dsimp only [R2] at hm2; exact sep_ac hm2) fun m3 hm3 => ?_
  have hm3_b := sep_bytes_to_region (a := wk + 832) (bs := xorPad k0 pad) (n := 128)
    (R := array64 (wk + 640)
        (sha512Compress initState384 (Block512.ofBytesBE (xorPad k0 pad))).toList
      ⋆ array64 wk k512Words ⋆ region (wk + 704) 128 ⋆ bytes (wk + 960) k0 ⋆ R)
    (by simp [xorPad, hk0]) (sep_ac hm3)
  have hm_m := sep_region_merge (a := wk + 704) (n1 := 128) (n2 := 128)
    (R := array64 (wk + 640) _ ⋆ array64 wk k512Words ⋆ bytes (wk + 960) k0 ⋆ R) (by decide)
    (by rw [show wk + 704 + BitVec.ofNat 64 128 = wk + 832 from by
          rw [BitVec.add_assoc]; rfl]; exact sep_ac hm3_b)
  rw [show (128 + 128 : Nat) = 256 from rfl] at hm_m
  exact hk _ m3 rfl (sep_ac hm_m)
private theorem hmac_teardown_wk384 {wk : BitVec 64} {stOut_xs : List (BitVec 64)}
    {k0 stIn_bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hstOut : stOut_xs.length = 8)
    (hk0 : k0.length = 128) (hin : stIn_bs.length = 48) (hm : (array64 wk k512Words ⋆ region
      (wk + 704) 256 ⋆ array64 (wk + 640) stOut_xs ⋆ bytes (wk + 960) k0 ⋆ bytes (wk + 1088)
      stIn_bs ⋆ region (wk + 1136) 16 ⋆ R) m) : (region wk hmacSha384WorkBytes ⋆ R) m := by
  have hr0 := sep_array64_to_region (a := wk) (n := 80) (R := region (wk + 704) 256 ⋆
    array64 (wk + 640) stOut_xs ⋆ bytes (wk + 960) k0 ⋆ bytes (wk + 1088) stIn_bs ⋆
    region (wk + 1136) 16 ⋆ R) k512Words_length (by decide) (sep_ac hm)
  have hr1 := sep_array64_to_region (a := wk + 640) (n := 8) (R := region wk 640 ⋆
    region (wk + 704) 256 ⋆ bytes (wk + 960) k0 ⋆ bytes (wk + 1088) stIn_bs ⋆
    region (wk + 1136) 16 ⋆ R) hstOut (by decide)
    (by rw [show (8 * 80 : Nat) = 640 from rfl] at hr0; exact sep_ac hr0)
  have hr2 := sep_bytes_to_region (a := wk + 960) (n := 128) (R := region wk 640 ⋆
    region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ bytes (wk + 1088) stIn_bs ⋆
    region (wk + 1136) 16 ⋆ R) hk0
    (by rw [show (8 * 8 : Nat) = 64 from rfl] at hr1; exact sep_ac hr1)
  have hr3 := sep_bytes_to_region (a := wk + 1088) (n := 48) (R := region wk 640 ⋆
    region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆
    region (wk + 1136) 16 ⋆ R) hin (sep_ac hr2)
  rw [region_hmacWorkBytes384 wk]; exact sep_ac hr3
@[expose] public def hmacSha384Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q _ => if klen.toNat < maxMsgBytes ∧ mlen.toNat <
      maxMsgBytes then ∃ kbs mbs R, kbs.length = klen.toNat ∧ mbs.length = mlen.toNat ∧ (region out
      48 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ region work hmacSha384WorkBytes ⋆ R) m ∧ ∀ m', (bytes out
      (hmacSha384 kbs mbs) ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ bytes work (List.replicate
      hmacSha384WorkBytes 0) ⋆ R) m' → Q (1#64, ()) m' else Q (0#64, ()) m
public theorem hmacSha384_wp {Γ : Env} (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hNormK : Γ.Has "hmac_norm_key384" hmacNormKey384Spec) (hXor : Γ.Has "sha384_xor_pad128"
      sha384XorPad128Spec) (hIv : Γ.Has "sha384_init_iv" sha384InitIvSpec) (hCw : Γ.Has
      "sha512_compress_w" sha512CompressWSpec) (hBlk : Γ.Has "sha512_compress_blocks"
      sha512CompressBlocksSpec) (hFin : Γ.Has "sha512_finalize_tail" sha512FinalizeTailSpec)
    (hStore : Γ.Has "sha384_store_be" sha384StoreBeSpec) (hZero : Γ.Has "sha384_memzero"
      sha384MemzeroSpec) : ∀ xs m Q X, hmacSha384Spec xs m Q X →
      Func.wp Γ hmacSha384Fn.body xs m Q X := by
  rintro ⟨out, key, klen, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hmacSha384Fn]; t_wp_unfold
  refine ⟨fun hkge => ?_, fun hklt => ⟨fun hmge => ?_, fun hmlt => ?_⟩⟩
  · rwa [hmacSha384Spec, ite_eq_right (fun h => (bv64_ule_maxMsg klen).1 hkge h.1)] at hspec
  · rwa [hmacSha384Spec, ite_eq_right (fun h => (bv64_ule_maxMsg mlen).1 hmge h.2)] at hspec
  · have hkok := (bv64_ule_maxMsg klen).2 hklt; have hmok := (bv64_ule_maxMsg mlen).2 hmlt
    rw [hmacSha384Spec, ite_eq_left ⟨hkok, hmok⟩] at hspec
    rcases hspec with ⟨kbs, mbs, R, hklen, hmlen, hm, hQ⟩
    rw [region_hmacWorkBytes384 work] at hm
    let R0 := region (work + 640) 64 ⋆ region (work + 704) 256 ⋆ region (work + 960) 128 ⋆
      region (work + 1088) 48 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆ bytes key kbs ⋆
      bytes msg mbs ⋆ R
    refine wp_initK_call hInitK work R0 (by dsimp [R0]; exact sep_ac hm) fun m1 hm1 => ?_
    t_wp_unfold; dsimp only [R0] at hm1
    let k0 := hmacNormalizeKey384 kbs; have hk0_len : k0.length = 128 :=
      hmacNormalizeKey384_length kbs
    have hm1_r : (region (work + 640) 64 ⋆ region (work + 704) 256 ⋆
        (region (work + 960) 128 ⋆ array64 work k512Words ⋆ region (work + 1088) 48 ⋆
          region (work + 1136) 16 ⋆ region out 48 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R)) m1 := by
      simp only [sep_assoc] at hm1 ⊢
      exact sw_k sep_swap2 _ (sep_lift sep_swap2 _ (sep_swap2 _ hm1))
    have hm1_320 := sep_region_merge (a := work + 640) (n1 := 64) (n2 := 256)
      (R := region (work + 960) 128 ⋆ array64 work k512Words ⋆ region (work + 1088) 48 ⋆
        region (work + 1136) 16 ⋆ region out 48 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R) (by decide)
      (by rw [show work + 640 + BitVec.ofNat 64 64 = work + 704 from by
            rw [BitVec.add_assoc]; rfl]; exact hm1_r)
    rw [show (64 + 256 : Nat) = 320 from rfl] at hm1_320
    let Rnorm := region (work + 1088) 48 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆
      bytes msg mbs ⋆ R
    refine stepNormKey384_wp hNormK hklen.symm (hklen ▸ hkok) (R := Rnorm)
      (by dsimp only [Rnorm]; exact sep_ac hm1_320) fun m2 hm2 => ?_; dsimp only [Rnorm] at hm2
    have hm2_sp := sep_region_split (a := work + 640) (n1 := 64) (n2 := 256)
      (R := bytes (work + 960) k0 ⋆ bytes key kbs ⋆ array64 work k512Words ⋆ region (work + 1088)
        48 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆ bytes msg mbs ⋆ R) (by decide)
      (by rw [show (64 + 256 : Nat) = 320 from rfl]; exact sep_ac hm2)
    rw [show work + 640 + BitVec.ofNat 64 64 = work + 704 from by
      rw [BitVec.add_assoc]; rfl] at hm2_sp
    rw [show (ipadWord64 : BitVec 64) = repByteWord64 0x36 by decide]
    have hm2_pad : (region (work + 640) 64 ⋆ region (work + 704) 256 ⋆ bytes (work + 960) k0 ⋆
        array64 work k512Words ⋆ (region (work + 1088) 48 ⋆ region (work + 1136) 16 ⋆
          region out 48 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R)) m2 := by
      simp only [sep_assoc] at hm2_sp ⊢
      exact sw_k (sw_k (sw_k sep_swap2)) _ (sw_k (sw_k (sep_lift sep_swap2)) _
        (sw_k (sw_k sep_swap2) _ (sw_k (sep_lift sep_swap2) _ hm2_sp)))
    refine wp_hmac_pad_compress384 hXor hIv hCw (pad := 0x36) (R := region (work + 1088) 48 ⋆
      region (work + 1136) 16 ⋆ region out 48 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R) hk0_len
      hm2_pad fun sI m3 hsI hm3 => ?_
    let R_in := bytes (work + 960) k0 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆ bytes key kbs ⋆ R
    refine wp_sha384_stream_k hBlk hFin hStore (out := work + 1088) (st := work + 640)
      (wk256 := work + 704) (s0 := sI) (tot := mlen + 128#64) (pfxLen := 128) (R := R_in) hmlen
      (by have : mbs.length < 2 ^ 56 := hmlen ▸ hmok; rw [BitVec.toNat_add, ← hmlen]
          simp only [BitVec.toNat_ofNat]; omega)
      (by dsimp only [R_in]; exact sep_ac hm3) fun stIn m5 hstIn hm5 => ?_
    have hm5_st := sep_array64_to_region (a := work + 640) (xs := stIn.toList) (n := 8)
      (R := bytes (work + 1088) stIn.toBytesBE48 ⋆ bytes msg mbs ⋆ array64 work k512Words ⋆
        region (work + 704) 256 ⋆ R_in) (state512_toList_length stIn) (by decide) (sep_ac hm5)
    rw [show (8 * 8 : Nat) = 64 by decide] at hm5_st
    rw [show (opadWord64 : BitVec 64) = repByteWord64 0x5c by decide]
    refine wp_hmac_pad_compress384 hXor hIv hCw (pad := 0x5c) (R := bytes (work + 1088)
      stIn.toBytesBE48 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
      R) hk0_len (by dsimp only [R_in] at hm5_st; exact sep_ac hm5_st) fun sO m6 hsO hm6 => ?_
    have hin_len : stIn.toBytesBE48.length = 48 := State512.toBytesBE48_length stIn
    have hdiv0 : stIn.toBytesBE48.length / 128 = 0 := Nat.div_eq_of_lt (by rw [hin_len]; decide)
    have hnil0 : bytes (work + 1088) ([] : List UInt8) = emp := by
      unfold bytes; rw [← eq_nil_At]
    have hm6_fin : (array64 (work + 640) sO.toList ⋆ bytes (work + 1088) (stIn.toBytesBE48.drop
        (128 * (stIn.toBytesBE48.length / 128))) ⋆ array64 work k512Words ⋆ region (work + 704)
        finalizeWorkBytes ⋆ (bytes (work + 1088) (stIn.toBytesBE48.take (128 *
          (stIn.toBytesBE48.length / 128))) ⋆ region out 48 ⋆ (bytes (work + 960) k0 ⋆ region
            (work + 1136) 16 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R))) m6 := by
      rw [hdiv0, Nat.mul_zero, List.drop_zero, List.take_zero, hnil0]
      have hm6e : (array64 (work + 640) sO.toList ⋆ bytes (work + 1088) stIn.toBytesBE48 ⋆
          array64 work k512Words ⋆ region (work + 704) finalizeWorkBytes ⋆ (emp ⋆ region out 48 ⋆
            bytes (work + 960) k0 ⋆ region (work + 1136) 16 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R)) m6
          := by
        rw [sep_comm emp _, sep_emp]; exact sep_ac hm6
      exact sep_ac hm6e
    refine wp_sha384_fin_store hFin hStore (out := out) (pfxLen := 128) (tot := 176#64) (s1 := sO)
      (bs := stIn.toBytesBE48) (R := bytes (work + 960) k0 ⋆ region (work + 1136) 16 ⋆ bytes key
        kbs ⋆ bytes msg mbs ⋆ R) (by rw [hdiv0]; simp)
      (by rw [hdiv0, Nat.mul_zero, List.drop_zero, hin_len]; rfl)
      (by rw [hdiv0, Nat.mul_zero, List.drop_zero, hin_len]; decide)
      (by rw [hin_len]; decide) (by rw [hin_len]; decide) hm6_fin fun stOut m7 hstOut hm7 => ?_
    have hin_s := sha384Stream_eq (xorPad k0 0x36) mbs (by simp [xorPad, hk0_len])
    have hout_s := sha384Stream_eq (xorPad k0 0x5c) stIn.toBytesBE48 (by simp [xorPad, hk0_len])
    dsimp only at hin_s hout_s
    rw [show (xorPad k0 0x36).length = 128 by simp [xorPad, hk0_len],
      show (128 : Nat) / 128 = 1 by decide] at hin_s
    rw [show (xorPad k0 0x5c).length = 128 by simp [xorPad, hk0_len],
      show (128 : Nat) / 128 = 1 by decide, hin_len] at hout_s
    have hdigest : stOut.toBytesBE48 = hmacSha384 kbs mbs := by
      have hi : stIn.toBytesBE48 = sha384 (xorPad k0 0x36 ++ mbs) := by
        rw [hstIn, Nat.add_comm mbs.length 128, show sI = sha512CompressBlocks 1 initState384
          (xorPad k0 0x36) 0 from hsI]; exact hin_s
      have ho : stOut.toBytesBE48 = sha384 (xorPad k0 0x5c ++ stIn.toBytesBE48) := by
        rw [hstOut, show (128 * (stIn.toBytesBE48.length / 128)) = 0 by rw [hin_len],
          List.drop_zero, hin_len]
        rw [show (48 : Nat) / 128 = 0 by decide, Nat.mul_zero, List.drop_zero] at hout_s
        rw [show (48 : Nat) + 128 = 128 + 48 by decide, show sO = sha512CompressBlocks 1
          initState384 (xorPad k0 0x5c) 0 from hsO]; exact hout_s
      rw [ho, hi]; rfl
    rw [hdigest] at hm7
    have hm7_w := hmac_teardown_wk384 (wk := work) (state512_toList_length stOut) hk0_len hin_len
      (R := bytes out (hmacSha384 kbs mbs) ⋆ bytes msg mbs ⋆ bytes key kbs ⋆ R) (sep_ac hm7)
    refine stepMemzero384_wp hZero (n := hmacSha384WorkBytes) rfl
      (R := bytes out (hmacSha384 kbs mbs) ⋆ bytes msg mbs ⋆ bytes key kbs ⋆ R)
      (sep_ac hm7_w) fun m8 hm8 => ?_
    t_wp_unfold; exact hQ m8 (sep_ac hm8)
@[expose] public def hmacSha384VerifySpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (tag, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ (tbs kbs mbs : List UInt8) (R : Mem 64 → Prop),
        tbs.length = 48 ∧ klen.toNat = kbs.length ∧ mlen.toNat = mbs.length ∧
        (bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
          region work hmacSha384VerifyWorkBytes ⋆ R) m ∧
        ∀ m', (bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
          bytes work (List.replicate hmacSha384VerifyWorkBytes 0) ⋆ R) m' →
          Q (if tbs = hmacSha384 kbs mbs then 1#64 else 0#64, ()) m'
    else Q (0#64, ()) m
public theorem hmacSha384Verify_wp {Γ : Env} (hHmac : Γ.Has "hmac_sha384" hmacSha384Spec)
    (hCtEq : Γ.Has "ct_eq48" ctEq48Spec) (hZero : Γ.Has "sha384_memzero" sha384MemzeroSpec) :
    ∀ xs m Q X, hmacSha384VerifySpec xs m Q X → Func.wp Γ hmacSha384VerifyFn.body xs m Q X := by
  rintro ⟨tag, key, klen, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hmacSha384VerifyFn]; t_wp_unfold; dsimp only [hmacSha384VerifySpec] at hspec
  by_cases hok : klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec; rcases hspec with ⟨tbs, kbs, mbs, R, htlen, hklen, hmlen, hm, hQ⟩
    have hsp := sep_region_split (a := work) (n1 := 48) (n2 := hmacSha384WorkBytes)
      (R := bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R) (by decide)
      (by rw [show (48 + hmacSha384WorkBytes : Nat) = hmacSha384VerifyWorkBytes from rfl]
          exact sep_ac hm)
    refine wp_call_has hHmac (fun (ok, ()) m1 => ok = 1#64 ∧ (bytes work (hmacSha384 kbs mbs) ⋆
        bytes key kbs ⋆ bytes msg mbs ⋆ bytes (work + 48) (List.replicate hmacSha384WorkBytes 0) ⋆
        (bytes tag tbs ⋆ R)) m1)
      (by dsimp [hmacSha384Spec, vals, Arg.val]; rw [ite_eq_left hok]
          rw [show work + BitVec.ofNat 64 48 = work + 48 from rfl] at hsp
          exact ⟨kbs, mbs, bytes tag tbs ⋆ R, hklen.symm, hmlen.symm, sep_ac hsp,
            fun _ h => ⟨rfl, h⟩⟩) ?_
    rintro ⟨ok, ⟨⟩⟩ m1 ⟨hok1, hm1⟩; subst hok1; t_wp_unfold
    refine ⟨fun h10 => absurd h10 (by decide), fun _ => ?_⟩
    let Rcmp := bytes key kbs ⋆ bytes msg mbs ⋆ bytes (work + 48) (List.replicate
      hmacSha384WorkBytes 0) ⋆ R
    refine wp_call_has hCtEq (fun (eqv, ()) m2 => eqv = (if tbs = hmacSha384 kbs mbs then 1#64
        else 0#64) ∧ m2 = m1) ⟨tbs, hmacSha384 kbs mbs, Rcmp, htlen, hmacSha384_length _ _,
      by dsimp only [Rcmp, vals, Arg.val]; exact sep_ac hm1, ⟨rfl, rfl⟩⟩ ?_
    rintro ⟨eqv, ⟨⟩⟩ m2 ⟨heqv, hm2Eq⟩; subst m2
    have hmZ := sep_bytes_to_region (a := work) (n := 48) (R := bytes key kbs ⋆ bytes msg mbs ⋆
      bytes (work + 48) (List.replicate hmacSha384WorkBytes 0) ⋆ bytes tag tbs ⋆ R)
      (hmacSha384_length kbs mbs) (sep_ac hm1)
    refine stepMemzero384_wp hZero (n := 48) rfl hmZ fun m3 hm3 => ?_; t_wp_unfold
    have hrep : List.replicate hmacSha384VerifyWorkBytes (0 : UInt8) =
        List.replicate 48 0 ++ List.replicate hmacSha384WorkBytes 0 := by rw [← replicate_add]; rfl
    have hEq1200 : bytes work (List.replicate hmacSha384VerifyWorkBytes 0) = (bytes work
        (List.replicate 48 0) ⋆ bytes (work + 48) (List.replicate hmacSha384WorkBytes 0)) := by
      rw [hrep, bytes_append_sep work (List.replicate 48 0) (List.replicate hmacSha384WorkBytes 0)
        (by rw [List.length_replicate, List.length_replicate]; decide), List.length_replicate]; rfl
    have hm3' : ((bytes work (List.replicate 48 0) ⋆ bytes (work + 48) (List.replicate
        hmacSha384WorkBytes 0)) ⋆ bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R) m3 :=
      sep_ac hm3
    rw [← hEq1200] at hm3'; rw [heqv]; exact hQ m3 (sep_ac hm3')
  · rw [ite_eq_right hok] at hspec; refine wp_call_has hHmac (fun (ok, ()) m1 => ok = 0#64 ∧ m1 =
      m) (by dsimp [hmacSha384Spec, vals, Arg.val]; rw [ite_eq_right hok]; exact ⟨rfl, rfl⟩) ?_
    rintro ⟨ok, ⟨⟩⟩ m1 ⟨hok0, hm1Eq⟩; subst hok0 hm1Eq; t_wp_unfold
    exact ⟨fun _ => hspec, fun hne => absurd rfl hne⟩
@[expose] public def hkdfExtractSha384Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, work, ()) m Q _ => if slen.toNat < maxMsgBytes ∧ ilen.toNat <
      maxMsgBytes then ∃ sbs ibs R, sbs.length = slen.toNat ∧ ibs.length = ilen.toNat ∧ (region prk
      48 ⋆ bytes salt sbs ⋆ bytes ikm ibs ⋆ region work hmacSha384WorkBytes ⋆ R) m ∧ ∀ m', (bytes
      prk (hkdfExtractSha384 sbs ibs) ⋆ bytes salt sbs ⋆ bytes ikm ibs ⋆ bytes work (List.replicate
      hmacSha384WorkBytes 0) ⋆ R) m' → Q (1#64, ()) m' else Q (0#64, ()) m
public theorem hkdfExtractSha384_wp {Γ : Env} (hHmac : Γ.Has "hmac_sha384" hmacSha384Spec) :
    ∀ xs m Q X, hkdfExtractSha384Spec xs m Q X → Func.wp Γ hkdfExtractSha384Fn.body xs m Q X := by
  rintro ⟨prk, salt, slen, ikm, ilen, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExtractSha384Fn]
  refine wp_call_has hHmac Q ?_ (fun ⟨r, ⟨⟩⟩ m' hm' => by t_wp_unfold; exact hm')
  dsimp only [vals, Arg.val]
  simpa [hkdfExtractSha384Spec, hmacSha384Spec, hkdfExtractSha384_eq_hmacSha384] using hspec
private theorem collapse_work1360 {ws : BitVec 64} {k0 padBs idigBs tbufBs ctrBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hk0 : k0.length = 128) (hpad : padBs.length = 128)
    (hidig : idigBs.length = 48) (htbuf : tbufBs.length = 48) (hctr : ctrBs.length = 1) (hm :
      (array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆ bytes (ws + 1088)
      padBs ⋆ bytes (ws + 1216) tbufBs ⋆ bytes (ws + 1264) idigBs ⋆ bytes (ws + 1312) ctrBs ⋆
      region (ws + 1313) 47 ⋆ R) m) : (region ws hkdfExpandWorkBytes384 ⋆ R) m := by
  have r0 := sep_array64_to_region (a := ws) (n := 80) (R := region (ws + 640) 320 ⋆
    bytes (ws + 960) k0 ⋆ bytes (ws + 1088) padBs ⋆ bytes (ws + 1216) tbufBs ⋆
    bytes (ws + 1264) idigBs ⋆ bytes (ws + 1312) ctrBs ⋆ region (ws + 1313) 47 ⋆ R)
    k512Words_length (by decide) (sep_ac hm)
  have r1 := sep_bytes_to_region (a := ws + 960) (n := 128) (R := region ws 640 ⋆
    region (ws + 640) 320 ⋆ bytes (ws + 1088) padBs ⋆ bytes (ws + 1216) tbufBs ⋆
    bytes (ws + 1264) idigBs ⋆ bytes (ws + 1312) ctrBs ⋆ region (ws + 1313) 47 ⋆ R) hk0
    (by rw [show (8 * 80 : Nat) = 640 from rfl] at r0; exact sep_ac r0)
  have r2 := sep_bytes_to_region (a := ws + 1088) (n := 128) (R := region ws 640 ⋆
    region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆ bytes (ws + 1216) tbufBs ⋆
    bytes (ws + 1264) idigBs ⋆ bytes (ws + 1312) ctrBs ⋆ region (ws + 1313) 47 ⋆ R) hpad
    (sep_ac r1)
  have r3 := sep_bytes_to_region (a := ws + 1216) (n := 48) (R := region ws 640 ⋆
    region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆ region (ws + 1088) 128 ⋆
    bytes (ws + 1264) idigBs ⋆ bytes (ws + 1312) ctrBs ⋆ region (ws + 1313) 47 ⋆ R) htbuf
    (sep_ac r2)
  have r4 := sep_bytes_to_region (a := ws + 1264) (n := 48) (R := region ws 640 ⋆
    region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆ region (ws + 1088) 128 ⋆
    region (ws + 1216) 48 ⋆ bytes (ws + 1312) ctrBs ⋆ region (ws + 1313) 47 ⋆ R) hidig
    (sep_ac r3)
  have r5 := sep_bytes_to_region (a := ws + 1312) (n := 1) (R := region ws 640 ⋆
    region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆ region (ws + 1088) 128 ⋆
    region (ws + 1216) 48 ⋆ region (ws + 1264) 48 ⋆ region (ws + 1313) 47 ⋆ R) hctr (sep_ac r4)
  rw [split_work1360 ws]; exact sep_ac r5
@[expose] public def hkdfExpandValid384 (okmLen prkLen infoLen : BitVec 64) : Prop :=
  okmLen.toNat ≤ hkdfMaxOkmBytes384 ∧ 0 ≤ prkLen.toNat ∧
    prkLen.toNat < maxMsgBytes ∧ infoLen.toNat < maxMsgBytes
public instance (okmLen prkLen infoLen : BitVec 64) :
    Decidable (hkdfExpandValid384 okmLen prkLen infoLen) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
@[expose] public def hkdfExpandSha384Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, okmLen, prk, prkLen, info, infoLen, ()) m Q _ => if hkdfExpandValid384 okmLen prkLen
      infoLen then ∃ (pbs ibs : List UInt8) (R : Mem 64 → Prop), pbs.length = prkLen.toNat ∧
      ibs.length = infoLen.toNat ∧ (region outWs (okmLen.toNat + hkdfExpandWorkBytes384) ⋆ bytes prk
      pbs ⋆ bytes info ibs ⋆ R) m ∧ ∀ m', (bytes outWs (hkdfExpandSha384 pbs ibs okmLen.toNat) ⋆
      bytes (outWs + okmLen) (List.replicate hkdfExpandWorkBytes384 0) ⋆ bytes prk pbs ⋆ bytes info
      ibs ⋆ R) m' → Q (1#64, ()) m' else Q (0#64, ()) m
private theorem bv8_ctr_ofNat (i : Nat) (hi : i < 255) :
    (⟨BitVec.setWidth 8 (BitVec.ofNat 64 i + 1#64)⟩ : UInt8) = UInt8.ofNat (i + 1) := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 8 (BitVec.ofNat 64 i + 1#64)).toNat = (UInt8.ofNat (i + 1)).toBitVec.toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 8)]
  simp [UInt8.ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 256)]
private def expandLoopMem (outWs ws prk info : BitVec 64) (L i : Nat) (k0 st1 st2 pbs ibs :
    List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes outWs st1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i)) (L - 48 * i) ⋆ array64 ws k512Words ⋆
    region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆ region (ws + 1088) 128 ⋆ bytes (ws + 1216) st2 ⋆
    region (ws + 1216 + BitVec.ofNat 64 st2.length) (48 - st2.length) ⋆ region (ws + 1264) 48 ⋆
    region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R
public theorem hkdfExpandSha384_wp {Γ : Env} (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hNormK : Γ.Has "hmac_norm_key384" hmacNormKey384Spec) (hXor : Γ.Has "sha384_xor_pad128"
      sha384XorPad128Spec) (hIv : Γ.Has "sha384_init_iv" sha384InitIvSpec) (hUpd : Γ.Has
      "sha384_ctx_update" sha384CtxUpdateSpec) (hFin : Γ.Has "sha384_ctx_final" sha384CtxFinalSpec)
    (hOut : Γ.Has "hmac_outer_hash384" hmacOuterHash384Spec) (hCopy : Γ.Has "sha384_copy_bytes"
      sha384CopyBytesSpec) (hZero : Γ.Has "sha384_memzero" sha384MemzeroSpec) :
    ∀ xs m Q X, hkdfExpandSha384Spec xs m Q X → Func.wp Γ hkdfExpandSha384Fn.body xs m Q X := by
  rintro ⟨outWs, okmLen, prk, prkLen, info, infoLen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExpandSha384Fn]; t_wp_unfold
  rw [show BitVec.ult 12240 okmLen = decide (12240 < okmLen.toNat) by
    simp [BitVec.ult, BitVec.toNat_ofNat]]
  refine ⟨fun hbad => ?_, fun hokm => ⟨fun hpb => ?_, fun hpl =>
      ⟨fun hib => ?_, fun hil => ?_⟩⟩⟩
  · rwa [hkdfExpandSha384Spec, ite_eq_right (fun h => absurd h.1 (by
      have := of_decide_eq_true hbad; dsimp [hkdfMaxOkmBytes384]; omega))] at hspec
  · rwa [hkdfExpandSha384Spec, ite_eq_right (fun h => (bv64_ule_maxMsg prkLen).1 hpb h.2.2.1)]
      at hspec
  · rwa [hkdfExpandSha384Spec, ite_eq_right (fun h => (bv64_ule_maxMsg infoLen).1 hib h.2.2.2)]
      at hspec
  · have hLle : okmLen.toNat ≤ hkdfMaxOkmBytes384 := by
      have := of_decide_eq_false hokm; dsimp [hkdfMaxOkmBytes384]; omega
    have hvalid : hkdfExpandValid384 okmLen prkLen infoLen :=
      ⟨hLle, Nat.zero_le _, (bv64_ule_maxMsg prkLen).2 hpl, (bv64_ule_maxMsg infoLen).2 hil⟩
    rw [hkdfExpandSha384Spec, ite_eq_left hvalid] at hspec
    rcases hspec with ⟨pbs, ibs, R, hpbs, hibs, hm, hQ⟩
    by_cases hL0 : okmLen = 0#64
    · refine ⟨fun _ => ?_, fun hne => absurd hL0 hne⟩; subst hL0
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, BitVec.add_zero] at hm hQ
      rw [BitVec.add_zero]
      refine stepMemzero384_wp hZero (n := hkdfExpandWorkBytes384) rfl
        (R := bytes prk pbs ⋆ bytes info ibs ⋆ R) (sep_ac hm) fun m1 hm1 => ?_
      t_wp_unfold; rw [hkdfExpandSha384_zero] at hQ; refine hQ m1 ?_
      have hm1' : (bytes outWs [] ⋆ bytes outWs (List.replicate hkdfExpandWorkBytes384 0) ⋆
          bytes prk pbs ⋆ bytes info ibs ⋆ R) m1 := by
        have h0 : bytes outWs ([] : List UInt8) = emp := by unfold bytes; rw [← eq_nil_At]
        rw [h0, sep_comm emp _, sep_emp]; exact sep_ac hm1
      exact hm1'
    · have hLpos : 0 < okmLen.toNat := by
        have : okmLen.toNat ≠ 0 := fun hz => hL0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
      refine ⟨fun heq => absurd heq hL0, fun _ => ?_⟩
      let L := okmLen.toNat; let nBlocks := (L + 47) / 48; let ws := outWs + okmLen
      let k0 := hmacNormalizeKey384 pbs
      have hk0L : k0.length = 128 := hmacNormalizeKey384_length pbs
      have hnPos : 0 < nBlocks := by dsimp [nBlocks]; omega
      have hnLe : nBlocks ≤ 255 := by dsimp [nBlocks, L, hkdfMaxOkmBytes384] at *; omega
      have hsp := region_split (a := outWs) (n1 := L) (n2 := hkdfExpandWorkBytes384)
        (by dsimp [L, hkdfMaxOkmBytes384, hkdfExpandWorkBytes384] at *; omega)
      rw [BitVec.ofNat_toNat, show BitVec.setWidth 64 okmLen = okmLen from rfl] at hsp
      rw [hsp, split_work1360 ws] at hm
      let R0 := region outWs L ⋆ region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆
        region (ws + 1088) 128 ⋆ region (ws + 1216) 48 ⋆ region (ws + 1264) 48 ⋆
        region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R
      refine wp_initK_call hInitK ws R0 (by dsimp [R0]; exact sep_ac hm) fun m1 hm1 => ?_
      dsimp only [R0] at hm1
      let Rn := region outWs L ⋆ region (ws + 1088) 128 ⋆ region (ws + 1216) 48 ⋆
        region (ws + 1264) 48 ⋆ region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆ bytes info ibs ⋆ R
      have hm1_n : (region (ws + 960) 128 ⋆ bytes prk pbs ⋆ array64 ws k512Words ⋆
          region (ws + 640) 320 ⋆ Rn) m1 := by
        dsimp only [Rn]; simp only [sep_assoc] at hm1 ⊢
        -- hm1: K ⋆ outWs ⋆ w640 ⋆ w960 ⋆ w1088 ⋆ w1216 ⋆ w1264 ⋆ w1312 ⋆ w1313 ⋆ prk ⋆ info ⋆ R
        have h1 := sep_swap2 _ (sep_lift sep_swap2 _ (sw_k sep_swap2 _ hm1))
        have h2 := sep_lift sep_swap2 _ (sw_k sep_swap2 _ (sep_lift (sw_k sep_swap2) _
          (sw_k (sw_k sep_swap2) _ (sep_lift (sw_k (sw_k sep_swap2)) _
          (sw_k (sw_k (sw_k sep_swap2)) _ (sep_lift (sw_k (sw_k (sw_k sep_swap2))) _
          (sw_k (sw_k (sw_k (sw_k sep_swap2))) _ h1)))))))
        exact sep_lift (sw_k sep_swap2) _ h2
      refine stepNormKey384_wp hNormK hpbs.symm (hpbs ▸ hvalid.2.2.1) (R := Rn)
        hm1_n fun m2 hm2 => ?_; dsimp only [Rn] at hm2
      let Inv := fun (rem : Nat) (args : Tup Val [i64, i64, i64]) (mL : Mem 64) =>
        ∃ i : Nat, i < nBlocks ∧ rem = nBlocks - i ∧ args = (BitVec.ofNat 64 i,
          BitVec.ofNat 64 (48 * i), BitVec.ofNat 64 (if i = 0 then 0 else 48), ()) ∧
          let st := hkdfExpandLoopState384 pbs ibs L i
          expandLoopMem outWs ws prk info L i k0 st.1 st.2 pbs ibs R mL
      refine wp_loop_break_group (fun () mEnd => (bytes outWs (hkdfExpandSha384 pbs ibs L) ⋆
          region ws hkdfExpandWorkBytes384 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R) mEnd) Inv
        (fun _ () mEnd hEnd => by
          dsimp only [Blocks.get_here]
          exact stepMemzero384_wp hZero (n := hkdfExpandWorkBytes384) rfl
            (R := bytes outWs (hkdfExpandSha384 pbs ibs L) ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R)
            (sep_ac hEnd) fun mf hmf => by t_wp_unfold; exact hQ mf (sep_ac hmf))
        ?_ (fun _ Lbl _ hL => by
          t_wp_unfold; refine hL nBlocks (0#64, 0#64, 0#64, ()) m2 ⟨0, hnPos, by omega, rfl, ?_⟩
          dsimp only [expandLoopMem]; change (bytes outWs [] ⋆ region (outWs + 0#64) L ⋆
            array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆ region (ws + 1088)
            128 ⋆ bytes (ws + 1216) [] ⋆ region (ws + 1216 + 0#64) 48 ⋆ region (ws + 1264) 48 ⋆
            region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R) m2
          have hnilA : bytes outWs ([] : List UInt8) = emp := by unfold bytes; rw [← eq_nil_At]
          have hnilB : bytes (ws + 1216) ([] : List UInt8) = emp := by
            unfold bytes; rw [← eq_nil_At]
          rw [hnilA, hnilB, BitVec.add_zero, BitVec.add_zero]
          have hm2e : (emp ⋆ region outWs L ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
              bytes (ws + 960) k0 ⋆ region (ws + 1088) 128 ⋆ emp ⋆ region (ws + 1216) 48 ⋆
              region (ws + 1264) 48 ⋆ region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆
              bytes prk pbs ⋆ bytes info ibs ⋆ R) m2 := by
            simp only [sep_assoc] at hm2 ⊢
            rw [sep_comm emp _, sep_emp]
            have h2 : ∀ P : Mem 64 → Prop, (emp ⋆ P) = P := fun P => by rw [sep_comm, sep_emp]
            rw [h2]
            -- hm2: w960 ⋆ prk ⋆ K ⋆ w640 ⋆ outWs ⋆ w1088 ⋆ w1216 ⋆ w1264 ⋆ w1312 ⋆ w1313 ⋆ info ⋆ R
            have a1 := sep_lift (sw_k sep_swap2) _ (sw_k sep_swap2 _ hm2)
            have a2 := sep_swap2 _ (sep_lift sep_swap2 _ a1)
            have a3 := sep_lift sep_swap2 _ (sw_k sep_swap2 _ a2)
            have a4 := sw_k sep_swap2 _ (sep_lift (sw_k sep_swap2) _ a3)
            have a5 := sw_k (sw_k sep_swap2) _ a4
            have a6 := sep_lift (sw_k (sw_k sep_swap2)) _ a5
            have a7 := sw_k (sw_k (sw_k sep_swap2)) _ a6
            have a8 := sep_lift (sw_k (sw_k (sw_k sep_swap2))) _ a7
            have a9 := sw_k (sw_k (sw_k (sw_k sep_swap2))) _ a8
            dsimp only [ws, k0] at ⊢
            exact s1 _ (s0 _ a9)
          exact hm2e)
      rintro B Loop rem ⟨idx, written, plen, ⟨⟩⟩ mL hB hLoop ⟨i, hi, hrem, hargs, hmL⟩
      rcases hargs with ⟨rfl, rfl, rfl, -⟩
      dsimp only [Blocks.get_here]; t_wp_unfold; dsimp only [expandLoopMem] at hmL
      let st := hkdfExpandLoopState384 pbs ibs L i
      have h48i : 48 * i < L := by dsimp [nBlocks] at hi; omega
      have hst1Len : st.1.length = 48 * i := by
        rw [hkdfExpandLoopState384_fst_length pbs ibs L i (by omega)]; omega
      have hst2Len : st.2.length = if i = 0 then 0 else 48 :=
        hkdfExpandLoopState384_snd_length _ _ _ _
      have hst2Le : st.2.length ≤ 48 := by rw [hst2Len]; split <;> omega
      obtain ⟨hokC, hmC⟩ := store_region1_u8 ⟨BitVec.setWidth 8 (BitVec.ofNat 64 i + 1#64)⟩
        (R := bytes outWs st.1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i)) (L - 48 * i) ⋆
          array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆
          region (ws + 1088) 128 ⋆ bytes (ws + 1216) st.2 ⋆
          region (ws + 1216 + BitVec.ofNat 64 st.2.length) (48 - st.2.length) ⋆
          region (ws + 1264) 48 ⋆ region (ws + 1313) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R)
        (by dsimp only [st] at hmL ⊢; simp only [sep_assoc] at hmL ⊢
            exact s0 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ (s7 _ (s8 _ hmL)))))))))
      rw [bv8_ctr_ofNat i (by omega)] at hmC; refine ⟨hokC, ?_⟩
      rw [show BitVec.setWidth 8 (BitVec.ofNat 64 i + 1) = (UInt8.ofNat (i + 1)).toBitVec from
        congrArg UInt8.toBitVec (bv8_ctr_ofNat i (by omega))]
      let Rbase := bytes outWs st.1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i)) (L - 48 * i) ⋆
        bytes (ws + 1312) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1313) 47 ⋆
        bytes prk pbs ⋆ bytes info ibs ⋆ R
      let RbaseK := bytes (ws + 960) k0 ⋆ Rbase
      let Rtbuf := bytes (ws + 1216) st.2 ⋆ region (ws + 1216 + BitVec.ofNat 64 st.2.length)
        (48 - st.2.length)
      have hinfoLt : ibs.length < 2 ^ 56 := hibs.symm ▸ hvalid.2.2.2
      refine stepXor384_wp hXor 0x36 (by decide) hk0L (R := region (ws + 640) 320 ⋆
          array64 ws k512Words ⋆ Rtbuf ⋆ region (ws + 1264) 48 ⋆ Rbase) (by
        dsimp only [ws, Rtbuf, Rbase] at hmC ⊢; simp only [sep_assoc] at hmC ⊢
        have c1 := s0 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ hmC)))))
        have c2 := s1 _ (s2 _ (s3 _ (s4 _ (s5 _ c1))))
        have c3 := s2 _ (s3 _ (s4 _ (s5 _ c2)))
        have c4 := s3 _ (s4 _ (s5 _ c3))
        have c5 := s4 _ (s5 _ (s6 _ c4))
        have c6 := s5 _ (s6 _ (s7 _ c5))
        have c7 := s6 _ (s7 _ (s8 _ c6))
        exact s8 _ (s7 _ c7)) fun m3 hm3 => ?_
      refine stepInitCtx384_wp hIv (bytes (ws + 1088) (xorPad k0 0x36) ⋆ array64 ws k512Words ⋆
          bytes (ws + 960) k0 ⋆ Rtbuf ⋆ region (ws + 1264) 48 ⋆ Rbase) (by
        dsimp only [ws, Rtbuf, Rbase] at hm3 ⊢; simp only [sep_assoc] at hm3 ⊢
        exact s2 _ (s0 _ (s1 _ hm3))) fun m4 hm4 => ?_
      have hpadLen : (xorPad k0 0x36).length = 128 := by simp [xorPad, hk0L]
      refine stepUpdate384_full_wp hUpd [] (xorPad k0 0x36)
          (bytes (ws + 960) k0 ⋆ Rtbuf ⋆ region (ws + 1264) 48 ⋆ Rbase) rfl (by simp [hpadLen])
          (by rw [hpadLen]; decide) (by rw [List.length_nil, hpadLen]; decide) (by
        dsimp only [ws, Rtbuf, Rbase] at hm4 ⊢; simp only [sep_assoc] at hm4 ⊢; exact hm4)
          _ fun m5 hm5 => ?_
      have hplLen : (BitVec.ofNat 64 (if i = 0 then 0 else 48)).toNat = st.2.length := by
        rw [hst2Len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]
      refine stepUpdate384_full_wp hUpd (xorPad k0 0x36) st.2
          (region (ws + 1216 + BitVec.ofNat 64 st.2.length) (48 - st.2.length) ⋆
            bytes (ws + 1088) (xorPad k0 0x36) ⋆ bytes (ws + 960) k0 ⋆ region (ws + 1264) 48 ⋆
            Rbase)
          (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hpadLen]; decide),
            hpadLen])
          hplLen (by omega) (by rw [hpadLen]; omega) (by
        rw [List.nil_append] at hm5
        dsimp only [ws, Rtbuf, Rbase] at hm5 ⊢; simp only [sep_assoc] at hm5 ⊢
        have u1 := s1 _ (s2 _ (s3 _ hm5))
        have u2 := s2 _ u1
        exact s3 _ (s4 _ u2)) _ fun m6 hm6 => ?_
      refine stepUpdate384_full_wp hUpd (xorPad k0 0x36 ++ st.2) ibs
          (Rtbuf ⋆ bytes (ws + 1088) (xorPad k0 0x36) ⋆ bytes (ws + 960) k0 ⋆ region (ws + 1264)
            48 ⋆ bytes outWs st.1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i)) (L - 48 * i) ⋆
            bytes (ws + 1312) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1313) 47 ⋆ bytes prk pbs ⋆ R)
          (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hpadLen]; omega),
            List.length_append, hpadLen])
          hibs.symm (by omega) (by rw [List.length_append, hpadLen]; omega) (by
        dsimp only [ws, Rtbuf, Rbase] at hm6 ⊢; simp only [sep_assoc] at hm6 ⊢
        have v1 := s1 _ hm6
        exact s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ (s7 _ (s8 _ (s9 _ (s10 _ (s11 _ v1)))))))))))
          _ fun m7 hm7 => ?_
      refine stepUpdate384_full_wp hUpd (xorPad k0 0x36 ++ st.2 ++ ibs) [UInt8.ofNat (i + 1)]
          (Rtbuf ⋆ bytes (ws + 1088) (xorPad k0 0x36) ⋆ bytes (ws + 960) k0 ⋆ region (ws + 1264)
            48 ⋆ bytes outWs st.1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i)) (L - 48 * i) ⋆
            region (ws + 1313) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R)
          (by dsimp [Arg.val]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                (by simp only [List.length_append, hpadLen]; omega)]
              simp only [List.length_append, hpadLen])
          rfl (by simp)
          (by simp only [List.length_append, hpadLen, List.length_singleton]; omega) (by
        dsimp only [ws, Rtbuf, Rbase] at hm7 ⊢; simp only [sep_assoc] at hm7 ⊢
        have y1 := s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ (s7 _ (s8 _ (s9 _ hm7))))))))
        have y2 := s2 _ y1
        exact s11 _ (s10 _ (s9 _ (s8 _ (s7 _ (s6 _ (s5 _ (s4 _ (s3 _ y2)))))))))
          _ fun m8 hm8 => ?_
      let accI := xorPad k0 0x36 ++ st.2 ++ ibs ++ [UInt8.ofNat (i + 1)]
      refine stepFinal384_wp hFin accI (Rtbuf ⋆ bytes (ws + 1088) (xorPad k0 0x36) ⋆ RbaseK)
          (by dsimp [Arg.val, accI]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                (by simp only [List.length_append, hpadLen]; omega)]
              simp only [List.length_append, List.length_singleton, hpadLen])
          (by dsimp [accI]; simp only [List.length_append, List.length_singleton, hpadLen]; omega)
          (by dsimp only [ws, Rtbuf, RbaseK, Rbase] at hm8 ⊢; simp only [sep_assoc] at hm8 ⊢
              have f1 := s0 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ hm8))))))
              have f2 := s2 _ f1
              exact s8 _ (s7 _ (s6 _ (s5 _ (s4 _ (s3 _ f2)))))) fun m9 hm9 => ?_
      let idigBs := sha384 accI; have hidigLen : idigBs.length = 48 := sha384_length _
      have hm9r := sep_bytes_to_region (a := outWs + okmLen + 1088) (n := 128)
        (R := bytes (ws + 1264) idigBs ⋆ region (ws + 640) 320 ⋆ array64 ws k512Words ⋆ Rtbuf ⋆
          RbaseK) hpadLen (by
        dsimp only [ws, Rtbuf, RbaseK, Rbase] at hm9 ⊢; simp only [sep_assoc] at hm9 ⊢
        exact s0 _ (s1 _ (s2 _ (s3 _ (s4 _ hm9)))))
      refine stepXor384_wp hXor 0x5c (by decide) hk0L (R := bytes (ws + 1264) idigBs ⋆
          region (ws + 640) 320 ⋆ array64 ws k512Words ⋆ Rtbuf ⋆ Rbase) (by
        dsimp only [ws, Rtbuf, RbaseK, Rbase] at hm9r ⊢; simp only [sep_assoc] at hm9r ⊢
        exact s1 _ (s2 _ (s3 _ (s4 _ (s5 _ hm9r))))) fun m10 hm10 => ?_
      have hm10t := sep_bytes_to_region (a := outWs + okmLen + 1216) (n := st.2.length)
        (R := bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws + 960) k0 ⋆ bytes (ws + 1264) idigBs ⋆
          region (ws + 640) 320 ⋆ array64 ws k512Words ⋆
          region (ws + 1216 + BitVec.ofNat 64 st.2.length) (48 - st.2.length) ⋆ Rbase) rfl (by
        dsimp only [ws, Rtbuf, Rbase] at hm10 ⊢; simp only [sep_assoc] at hm10 ⊢
        exact s0 _ (s1 _ (s2 _ (s3 _ (s4 _ hm10)))))
      have hm10_48 := sep_region_merge (a := outWs + okmLen + 1216) (n1 := st.2.length)
        (n2 := 48 - st.2.length) (R := bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws + 960) k0 ⋆
          bytes (ws + 1264) idigBs ⋆ region (ws + 640) 320 ⋆ array64 ws k512Words ⋆ Rbase)
        (by omega) (by
          dsimp only [ws, Rbase] at hm10t ⊢; simp only [sep_assoc] at hm10t ⊢
          exact s1 _ (s2 _ (s3 _ (s4 _ (s5 _ hm10t)))))
      rw [show st.2.length + (48 - st.2.length) = 48 by omega] at hm10_48
      refine stepOuterHash384_wp hOut (opadBs := xorPad k0 0x5c)
          (by simp only [xorPad, List.length_map, hk0L]) hidigLen (R := RbaseK) (by
        dsimp only [ws, RbaseK, Rbase] at hm10_48 ⊢; simp only [sep_assoc] at hm10_48 ⊢
        exact s3 _ (s4 _ (s3 _ (s2 _ hm10_48)))) fun m11 hm11 => ?_
      let ti := hmacSha384 pbs (st.2 ++ ibs ++ [UInt8.ofNat (i + 1)])
      have htiEq : sha384 (xorPad k0 0x5c ++ idigBs) = ti := by
        dsimp [idigBs, accI, ti, hmacSha384, k0]; simp only [List.append_assoc]
      have htiLen : ti.length = 48 := hmacSha384_length _ _; rw [htiEq] at hm11
      let takeLen := min 48 (L - 48 * i)
      t_wp_unfold
      rw [show okmLen - BitVec.ofNat 64 (48 * i) = BitVec.ofNat 64 (L - 48 * i) from by
          rw [show okmLen = BitVec.ofNat 64 L from BitVec.eq_of_toNat_eq (by simp [L]),
            bv64_sub_nat L (48 * i) (by omega) (by omega)],
        show (BitVec.ofNat 64 (L - 48 * i)).ult 48 = decide (L - 48 * i < 48) from by
          simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : L - 48 * i < 2 ^ 64)]]
      have hif : ∀ d, @ite (BitVec 64) (decide (L - 48 * i < 48) = true) d
          (BitVec.ofNat 64 (L - 48 * i)) 48 = BitVec.ofNat 64 takeLen := fun d => by
        by_cases hp : L - 48 * i < 48
        · rw [ite_eq_left (by simp [hp])]
          dsimp [takeLen]; rw [Nat.min_eq_right (Nat.le_of_lt hp)]
        · rw [ite_eq_right (by simp [hp])]
          dsimp [takeLen]; rw [Nat.min_eq_left (by omega : 48 ≤ L - 48 * i)]
      erw [hif]
      have hregOutSp : region (outWs + BitVec.ofNat 64 (48 * i)) (L - 48 * i) = (region (outWs +
          BitVec.ofNat 64 (48 * i)) takeLen ⋆ region (outWs + BitVec.ofNat 64 (48 * i + takeLen))
          (L - 48 * i - takeLen)) := by
        have hs := region_split (a := outWs + BitVec.ofNat 64 (48 * i)) (n1 := takeLen)
          (n2 := L - 48 * i - takeLen) (by dsimp [takeLen]; omega)
        rw [show takeLen + (L - 48 * i - takeLen) = L - 48 * i by dsimp [takeLen]; omega,
          BitVec.add_assoc, bv64_add_nat (48 * i) takeLen (by dsimp [takeLen]; omega)] at hs
        exact hs
      have hm11c : (region (outWs + BitVec.ofNat 64 (48 * i)) takeLen ⋆ bytes (ws + 1216) ti ⋆
          (bytes outWs st.1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i + takeLen)) (L - 48 * i -
            takeLen) ⋆ bytes (ws + 960) k0 ⋆ bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws +
            1264) idigBs ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 1312)
            [UInt8.ofNat (i + 1)] ⋆ region (ws + 1313) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R))
          m11 := by
        dsimp only [ws, RbaseK, Rbase] at hm11 ⊢; rw [hregOutSp] at hm11
        simp only [sep_assoc] at hm11 ⊢
        have c1 := s0 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ hm11))))))
        have c2 := s2 _ (s3 _ (s4 _ (s5 _ (s6 _ c1))))
        have c3 := s3 _ (s4 _ (s5 _ (s6 _ (s7 _ c2))))
        exact s4 _ (s5 _ (s6 _ (s7 _ c3)))
      refine stepCopy384_wp hCopy (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          dsimp [takeLen]; omega)]) (by dsimp [takeLen]; omega) (by rw [htiLen]; decide)
        hm11c fun m12 hm12 => ?_
      t_wp_unfold
      let st' := hkdfExpandLoopState384 pbs ibs L (i + 1)
      have hm12' : (bytes outWs st'.1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i + takeLen)) (L -
          48 * i - takeLen) ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆
          bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws + 1216) ti ⋆ bytes (ws + 1264) idigBs ⋆
          bytes (ws + 1312) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1313) 47 ⋆ bytes prk pbs ⋆ bytes
          info ibs ⋆ R) m12 := by
        rw [show st'.1 = st.1 ++ ti.take takeLen from rfl, bytes_append_sep outWs st.1 _ (by
          simp [List.length_take, hst1Len, htiLen]; omega), hst1Len]
        dsimp only [ws] at hm12 ⊢; simp only [sep_assoc] at hm12 ⊢
        have d1 := s0 _ (s1 _ hm12)
        have d2 := s2 _ d1
        have d3 := s3 _ (s4 _ (s5 _ (s6 _ d2)))
        have d4 := s4 _ (s5 _ (s6 _ (s7 _ d3)))
        exact s6 _ (s5 _ d4)
      rw [show BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) from bv64_add_nat i 1 (by omega),
        bv64_add_nat (48 * i) takeLen (by dsimp [takeLen]; omega),
        show (BitVec.ofNat 64 (48 * i + takeLen)).ult okmLen = decide (48 * i + takeLen < L) from by
          rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [takeLen]; omega)]]
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hmLt := of_decide_eq_true hmore
        have htk48 : takeLen = 48 := by dsimp [takeLen] at *; omega
        have r1 := sep_bytes_to_region (a := ws + 1088) (n := 128)
          (R := bytes outWs st'.1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i + takeLen))
            (L - 48 * i - takeLen) ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
            bytes (ws + 960) k0 ⋆ bytes (ws + 1216) ti ⋆ bytes (ws + 1264) idigBs ⋆
            bytes (ws + 1312) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1313) 47 ⋆ bytes prk pbs ⋆
            bytes info ibs ⋆ R)
          (show (xorPad k0 0x5c).length = 128 by simp [xorPad, hk0L]) (sep_ac hm12')
        have r2 := sep_bytes_to_region (a := ws + 1264) (n := 48)
          (R := bytes outWs st'.1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i + takeLen))
            (L - 48 * i - takeLen) ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
            bytes (ws + 960) k0 ⋆ region (ws + 1088) 128 ⋆ bytes (ws + 1216) ti ⋆
            bytes (ws + 1312) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1313) 47 ⋆ bytes prk pbs ⋆
            bytes info ibs ⋆ R) hidigLen (sep_ac r1)
        have r3 := sep_bytes_to_region (a := ws + 1312) (n := 1)
          (R := bytes outWs st'.1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i + takeLen))
            (L - 48 * i - takeLen) ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
            bytes (ws + 960) k0 ⋆ region (ws + 1088) 128 ⋆ bytes (ws + 1216) ti ⋆
            region (ws + 1264) 48 ⋆ region (ws + 1313) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R)
          (show ([UInt8.ofNat (i + 1)] : List UInt8).length = 1 from rfl) (sep_ac r2)
        have remp : (bytes outWs st'.1 ⋆
            region (outWs + BitVec.ofNat 64 (48 * i + takeLen)) (L - 48 * i - takeLen) ⋆
            array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆
            region (ws + 1088) 128 ⋆ bytes (ws + 1216) ti ⋆
            region (ws + 1216 + BitVec.ofNat 64 ti.length) (48 - ti.length) ⋆
            region (ws + 1264) 48 ⋆ region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆
            bytes prk pbs ⋆ bytes info ibs ⋆ R) m12 := by
          rw [htiLen, show (48 - 48 : Nat) = 0 from rfl, region_zero]
          have r3e : ((bytes outWs st'.1 ⋆ region (outWs + BitVec.ofNat 64 (48 * i + takeLen))
              (L - 48 * i - takeLen) ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
              bytes (ws + 960) k0 ⋆ region (ws + 1088) 128 ⋆ bytes (ws + 1216) ti ⋆
              region (ws + 1264) 48 ⋆ region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆
              bytes prk pbs ⋆ bytes info ibs ⋆ R) ⋆ emp) m12 := by
            rw [sep_emp]; exact sep_ac r3
          exact sep_ac r3e
        have hmLt48 : 48 * i + 48 < L := htk48 ▸ hmLt
        refine hLoop (nBlocks - (i + 1)) _ _ (by omega) ⟨i + 1,
          by dsimp [nBlocks]; omega, rfl, by
          simp [show 48 * (i + 1) = 48 * i + takeLen by rw [htk48]; omega], ?_⟩
        dsimp only [expandLoopMem]; rw [show st'.2 = ti from rfl,
          show 48 * (i + 1) = 48 * i + takeLen by rw [htk48]; omega,
          show L - (48 * i + takeLen) = L - 48 * i - takeLen by omega]
        exact sep_ac remp
      · have hmGe := of_decide_eq_false hdone
        have hfin : 48 * i + takeLen = L := by dsimp [takeLen] at *; omega
        have hiEnd : i + 1 = nBlocks := by dsimp [nBlocks, takeLen] at *; omega
        rw [show st'.1 = hkdfExpandSha384 pbs ibs L by dsimp [st']; rw [hiEnd,
          hkdfExpandLoopState384_eq_hkdfExpandSha384], show L - 48 * i - takeLen = 0 by omega,
          region_zero] at hm12'
        have hm12c : (array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆
            bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws + 1216) ti ⋆ bytes (ws + 1264) idigBs ⋆
            bytes (ws + 1312) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1313) 47 ⋆
            (bytes outWs (hkdfExpandSha384 pbs ibs L) ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R))
            m12 := by
          simp only [sep_assoc] at hm12' ⊢; rw [sep_comm emp _, sep_emp] at hm12'
          exact s7 _ (s6 _ (s5 _ (s4 _ (s3 _ (s2 _ (s1 _ (s0 _ hm12')))))))
        have hm12w := collapse_work1360 (ws := ws) hk0L
          (by simp only [xorPad, List.length_map, hk0L]) hidigLen htiLen rfl hm12c
        exact hB () m12 (by simp only [sep_assoc] at hm12w ⊢; exact s0 _ hm12w)

/-! ### `sha384_fi_exec` (Canonical 6-arg `base = 0` `FastInterp` Dispatch) -/
@[expose] public def fiModeValid384 (mode param len1 len2 n : BitVec 64) : Bool :=
  decide (16 ≤ len1.toNat) &&
    ((mode == 0#64 && decide (1008 ≤ n.toNat) && decide (len1.toNat - 16 < maxMsgBytes)) ||
     (mode == 1#64 && decide (1200 ≤ n.toNat) && decide (len1.toNat - 16 < maxMsgBytes) &&
       decide (len2.toNat < maxMsgBytes)) ||
     (mode == 2#64 && decide (1200 ≤ n.toNat) && decide (len1.toNat - 16 < maxMsgBytes) &&
       decide (len2.toNat < maxMsgBytes)) ||
     (mode == 3#64 && decide (param.toNat ≤ hkdfMaxOkmBytes384) &&
       decide (param.toNat + hkdfExpandWorkBytes384 ≤ n.toNat) &&
       decide (len1.toNat - 16 < maxMsgBytes) && decide (len2.toNat < maxMsgBytes)))
@[expose] public def fiModeOut384 (mode param : BitVec 64) (in1 in2 : List UInt8) : List UInt8 :=
  if mode == 0#64 then sha384 in1
  else if mode == 1#64 then hmacSha384 in1 in2
  else if mode == 2#64 then hkdfExtractSha384 in1 in2
  else hkdfExpandSha384 in1 in2 param.toNat
@[expose] public def fiModeWorkLen384 (mode : BitVec 64) : Nat :=
  if mode == 0#64 then sha384HashWorkBytes
  else if mode == 3#64 then hkdfExpandWorkBytes384
  else hmacSha384WorkBytes
public theorem fiModeOut384_length (mode param : BitVec 64) (in1 in2 : List UInt8)
    (hmode : mode = 0#64 ∨ mode = 1#64 ∨ mode = 2#64 ∨ mode = 3#64)
    (h3 : mode == 3#64 → param.toNat ≤ hkdfMaxOkmBytes384) :
    (fiModeOut384 mode param in1 in2).length = if mode == 3#64 then param.toNat else 48 := by
  dsimp only [fiModeOut384]
  rcases hmode with rfl | rfl | rfl | rfl
  · simp [sha384_length]
  · simp [hmacSha384_length]
  · simp [hkdfExtractSha384_length]
  · simp [hkdfExpandSha384_length _ _ _ (h3 rfl)]
@[expose] public def sha384FiExecSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
    if _hlen1 : 16 ≤ len1.toNat then
      ∃ (hdr : FiHdr) (in1 bs2 : List UInt8) (R : Mem 64 → Prop),
        in1.length = len1.toNat - 16 ∧ bs2.length = len2.toNat ∧
        (bytes p1 (hdr.encode ++ in1) ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m ∧
        if fiModeValid384 hdr.p0.toBitVec hdr.p1.toBitVec len1 len2 n then
          let outBs := fiModeOut384 hdr.p0.toBitVec hdr.p1.toBitVec in1 bs2
          let wLen := fiModeWorkLen384 hdr.p0.toBitVec
          ∀ m', (bytes p1 (hdr.encode ++ in1) ⋆ bytes p2 bs2 ⋆
            bytes po (outBs ++ List.replicate wLen 0) ⋆
            region (po + BitVec.ofNat 64 (outBs.length + wLen))
              (n.toNat - (outBs.length + wLen)) ⋆ R) m' → Q (1#64, ()) m'
        else Q (0#64, ()) m
    else Q (0#64, ()) m
private def hmacLike384Spec (fOut : List UInt8 → List UInt8 → List UInt8) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ kbs mbs R, kbs.length = klen.toNat ∧ mbs.length = mlen.toNat ∧
        (region out 48 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ region work hmacSha384WorkBytes ⋆ R) m ∧
        ∀ m', (bytes out (fOut kbs mbs) ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
          bytes work (List.replicate hmacSha384WorkBytes 0) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
private theorem fiExec_ret0_call {Γ : Env} {Q : Post [i64]} {X : XPost} {as : List Ty}
    {fnm : Sym} {S : Spec as [i64]} (hHas : Γ.Has fnm S) (args : Tup (Arg Val) as) {m : Mem 64}
    (hCall : S (vals args) m (fun r m' => r = (0#64, ()) ∧ m' = m) (fun _ _ _ _ => False))
    (hQ : Q (0#64, ()) m) :
    wp Γ Q X (.call (as := as) (bs := [i64]) fnm args fun (r, ()) => .ret (.var r, ())) m :=
  wp_call_has hHas (fun r m' => r = (0#64, ()) ∧ m' = m) hCall
    fun _ _ ⟨hr, hm'⟩ => by cases hr; cases hm'; t_wp_unfold; exact hQ
private theorem fiExec_call_hmacLike384 {Γ : Env} {Q : Post [i64]} {X : XPost} {fnm : Sym}
    {fOut : List UInt8 → List UInt8 → List UInt8} (hHas : Γ.Has fnm (hmacLike384Spec fOut))
    {p1 len1 p2 len2 po n : BitVec 64} {hdr : FiHdr} {in1 bs2 : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hmode : hdr.p0.toBitVec = 1#64 ∨ hdr.p0.toBitVec = 2#64) (hfOut : ∀ a b,
      fiModeOut384 hdr.p0.toBitVec hdr.p1.toBitVec a b = fOut a b) (hfLen : ∀ a b, (fOut a b).length
      = 48) (hin1 : in1.length = len1.toNat - 16) (hbs2 : bs2.length = len2.toNat) (h16 : 16 ≤
      len1.toNat) (hmHdr : (bytes p1 hdr.encode ⋆ bytes (p1 + 16) in1 ⋆ bytes p2 bs2 ⋆ region po
      n.toNat ⋆ R) m) (hQ : if fiModeValid384 hdr.p0.toBitVec hdr.p1.toBitVec len1 len2 n then
      let outBs := fiModeOut384 hdr.p0.toBitVec hdr.p1.toBitVec in1 bs2
      let wLen := fiModeWorkLen384 hdr.p0.toBitVec; ∀ m', (bytes p1 (hdr.encode ++ in1) ⋆ bytes p2
        bs2 ⋆ bytes po (outBs ++ List.replicate wLen 0) ⋆ region (po + BitVec.ofNat 64 (outBs.length
        + wLen)) (n.toNat - (outBs.length + wLen)) ⋆ R) m' → Q (1#64, ()) m' else Q (0#64, ()) m) :
    (n.ult 1200#64 = true → Q (0#64, ()) m) ∧ (n.ult 1200#64 = false → wp Γ Q X (.call (as :=
      [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fnm (.var po, .var (p1 + 16), .var (len1 -
      16#64), .var p2, .var len2, .var (po + 48), ()) fun (r, ()) => .ret (.var r, ())) m) := by
  have hn1200 : n.ult 1200#64 = decide (n.toNat < 1200) := by simp [BitVec.ult, BitVec.toNat_ofNat]
  have h16Bv : 16#64 ≤ len1 := by simp [BitVec.le_def, BitVec.toNat_ofNat, h16]
  have hl1 : (len1 - 16#64).toNat = in1.length := by rw [BitVec.toNat_sub_of_le h16Bv, hin1]; rfl
  have hp1Sep : bytes p1 (hdr.encode ++ in1) = (bytes p1 hdr.encode ⋆ bytes (p1 + 16) in1) :=
    bytes_append_sep p1 hdr.encode in1 (by rw [FiHdr.encode_length]; omega)
  rw [hn1200]; by_cases hnlt : n.toNat < 1200
  · rw [decide_eq_true hnlt]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    have hinv : fiModeValid384 hdr.p0.toBitVec hdr.p1.toBitVec len1 len2 n = false := by
      rcases hmode with h | h <;> simp [fiModeValid384, h, show ¬ (1200 ≤ n.toNat) by omega]
    rwa [hinv, ite_eq_right Bool.false_ne_true] at hQ
  · rw [decide_eq_false hnlt]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
    by_cases hmsg : (len1 - 16#64).toNat < maxMsgBytes ∧ len2.toNat < maxMsgBytes
    · have hmSplit := hmHdr
      rw [fi_split_po po 48 hmacSha384WorkBytes n.toNat
        (by dsimp only [hmacSha384WorkBytes]; omega) (Nat.le_of_lt n.isLt)] at hmSplit
      have hmS : (region po 48 ⋆ bytes (p1 + 16) in1 ⋆ bytes p2 bs2 ⋆
          region (po + 48) hmacSha384WorkBytes ⋆
          (bytes p1 hdr.encode ⋆ region (po + 1200) (n.toNat - 1200) ⋆ R)) m := by
        have h1 : po + 48#64 = po + 48 := rfl
        have h2 : po + BitVec.ofNat 64 (48 + hmacSha384WorkBytes) = po + 1200 := rfl
        have h3 : n.toNat - 48 - hmacSha384WorkBytes = n.toNat - 1200 := by
          dsimp only [hmacSha384WorkBytes]; omega
        rw [h1, h2, h3] at hmSplit; exact sep_ac hmSplit
      refine wp_call_has hHas (fun r m' => r = (1#64, ()) ∧ (bytes p1 (hdr.encode ++ in1) ⋆ bytes
          p2 bs2 ⋆ bytes po (fOut in1 bs2 ++ List.replicate hmacSha384WorkBytes 0) ⋆ region (po +
          1200) (n.toNat - 1200) ⋆ R) m') (by
        dsimp only [hmacLike384Spec, vals, Arg.val]; rw [ite_eq_left hmsg]
        refine ⟨in1, bs2, bytes p1 hdr.encode ⋆ region (po + 1200) (n.toNat - 1200) ⋆ R,
          hl1.symm, hbs2, hmS, fun m' hm' => ⟨rfl, ?_⟩⟩
        rw [hp1Sep, bytes_append_sep po (fOut in1 bs2) _
          (by rw [hfLen, List.length_replicate]; dsimp only [hmacSha384WorkBytes]; omega), hfLen]
        rw [sep_comm (bytes p1 hdr.encode) _, sep_assoc]; exact sep_ac hm')
        fun _ m' ⟨hr, hm'⟩ => by
          cases hr; t_wp_unfold
          have hval : fiModeValid384 hdr.p0.toBitVec hdr.p1.toBitVec len1 len2 n = true := by
            rcases hmode with h | h <;> simp [fiModeValid384, h, h16, show 1200 ≤ n.toNat by omega,
              show len1.toNat - 16 < maxMsgBytes by omega, hmsg.2]
          have hwL : fiModeWorkLen384 hdr.p0.toBitVec = hmacSha384WorkBytes := by
            rcases hmode with h | h <;> simp [fiModeWorkLen384, h]
          rw [hval, ite_eq_left rfl] at hQ; refine hQ m' ?_; rw [hfOut, hwL, hfLen]; exact hm'
    · exact fiExec_ret0_call hHas _ (by
        dsimp only [hmacLike384Spec, vals, Arg.val]; rw [ite_eq_right hmsg]; exact ⟨rfl, rfl⟩) (by
          have hinv : fiModeValid384 hdr.p0.toBitVec hdr.p1.toBitVec len1 len2 n = false := by
            rcases hmode with h | h <;> simp [fiModeValid384, h] <;> omega
          rwa [hinv, ite_eq_right Bool.false_ne_true] at hQ)
public theorem sha384FiExec_wp {Γ : Env} (hHash : Γ.Has "sha384_hash" sha384HashSpec)
    (hHmac : Γ.Has "hmac_sha384" hmacSha384Spec)
    (hExt : Γ.Has "hkdf_extract_sha384" hkdfExtractSha384Spec)
    (hExp : Γ.Has "hkdf_expand_sha384" hkdfExpandSha384Spec) :
    ∀ xs m Q X, sha384FiExecSpec xs m Q X → Func.wp Γ sha384FiExecFn.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, sha384FiExecFn]; t_wp_unfold
  rw [show BitVec.ult len1 16 = decide (len1.toNat < 16) by simp [BitVec.ult, BitVec.toNat_ofNat]]
  by_cases h16 : 16 ≤ len1.toNat
  · rw [decide_eq_false (by omega)]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
    rw [sha384FiExecSpec, dite_eq_left h16] at hspec
    rcases hspec with ⟨hdr, in1, bs2, R, hin1, hbs2, hm, hQ⟩
    have hfit1 : (hdr.encode ++ in1).length ≤ 2 ^ 64 := by simp [FiHdr.encode_length, hin1]; omega
    have hl1 : (len1 - 16#64).toNat = in1.length := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat, h16]), hin1]; rfl
    have hp1Sep : bytes p1 (hdr.encode ++ in1) = (bytes p1 hdr.encode ⋆ bytes (p1 + 16) in1) :=
      bytes_append_sep p1 hdr.encode in1 (by rw [FiHdr.encode_length]; omega)
    have hmHdr : (bytes p1 hdr.encode ⋆ bytes (p1 + 16) in1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆
        R) m := by rw [← hp1Sep]; exact sep_ac hm
    refine ⟨hdr.p0.toBitVec,
      loadVal_fiHdr_p0 hfit1 (R := bytes p2 bs2 ⋆ region po n.toNat ⋆ R) (sep_ac hm),
      hdr.p1.toBitVec,
      loadVal_fiHdr_p1 hfit1 (R := bytes p2 bs2 ⋆ region po n.toNat ⋆ R) (sep_ac hm), ?_⟩
    by_cases hm0 : hdr.p0.toBitVec = 0#64
    · rw [hm0]; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      rw [show BitVec.ult n 1008 = decide (n.toNat < 1008) by simp [BitVec.ult, BitVec.toNat_ofNat]]
      by_cases hnlt : n.toNat < 1008
      · rw [decide_eq_true hnlt]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        simpa [fiModeValid384, hm0, show ¬ (1008 ≤ n.toNat) by omega] using hQ
      · rw [decide_eq_false hnlt]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        by_cases hmsg : (len1 - 16#64).toNat < maxMsgBytes
        · have hmSp := hmHdr
          rw [fi_split_po po 48 sha384HashWorkBytes n.toNat
            (by dsimp only [sha384HashWorkBytes]; omega) (Nat.le_of_lt n.isLt)] at hmSp
          have hmS : (region po 48 ⋆ bytes (p1 + 16) in1 ⋆
              region (po + 48) sha384HashWorkBytes ⋆ (bytes p1 hdr.encode ⋆ bytes p2 bs2 ⋆
                region (po + 1008) (n.toNat - 1008) ⋆ R)) m := by
            have h1 : po + 48#64 = po + 48 := rfl
            have h2 : po + BitVec.ofNat 64 (48 + sha384HashWorkBytes) = po + 1008 := rfl
            have h3 : n.toNat - 48 - sha384HashWorkBytes = n.toNat - 1008 := by
              dsimp only [sha384HashWorkBytes]; omega
            rw [h1, h2, h3] at hmSp; exact sep_ac hmSp
          refine wp_call_has hHash (fun r m' => r = (1#64, ()) ∧ (bytes p1 (hdr.encode ++ in1) ⋆
              bytes p2 bs2 ⋆ bytes po (sha384 in1 ++ List.replicate sha384HashWorkBytes 0) ⋆
              region (po + 1008) (n.toNat - 1008) ⋆ R) m') (by
            dsimp only [sha384HashSpec, vals, Arg.val]
            rw [show (16 : BitVec 64) = 16#64 from rfl, ite_eq_left hmsg]
            refine ⟨in1, bytes p1 hdr.encode ⋆ bytes p2 bs2 ⋆ region (po + 1008) (n.toNat - 1008) ⋆
              R, hl1.symm, hmS, fun m' hm' => ⟨rfl, ?_⟩⟩
            rw [show (16#64 : BitVec 64) = 16 from rfl] at hm'
            rw [hp1Sep, bytes_append_sep po (sha384 in1) _
              (by rw [sha384_length, List.length_replicate]
                  dsimp only [sha384HashWorkBytes]; omega), sha384_length,
              show po + BitVec.ofNat 64 48 = po + 48 from rfl]
            exact sep_ac hm') fun _ m' ⟨hr, hm'⟩ => by
              cases hr; t_wp_unfold
              have hv : fiModeValid384 hdr.p0.toBitVec hdr.p1.toBitVec len1 len2 n = true := by
                simp [fiModeValid384, hm0, h16, show 1008 ≤ n.toNat by omega,
                  show len1.toNat - 16 < maxMsgBytes by omega]
              rw [hv, ite_eq_left rfl] at hQ
              simp only [fiModeOut384, fiModeWorkLen384, hm0, beq_self_eq_true, ↓reduceIte,
                sha384_length] at hQ
              rw [show BitVec.ofNat 64 (48 + sha384HashWorkBytes) = 1008 from rfl,
                show (48 + sha384HashWorkBytes : Nat) = 1008 from rfl] at hQ
              exact hQ m' hm'
        · exact fiExec_ret0_call hHash _
            (by dsimp only [sha384HashSpec, vals, Arg.val]
                rw [show (16 : BitVec 64) = 16#64 from rfl, ite_eq_right hmsg]
                exact ⟨rfl, rfl⟩)
            (by simpa [fiModeValid384, hm0,
                  show ¬ (len1.toNat - 16 < maxMsgBytes) by omega] using hQ)
    · refine ⟨fun heq => absurd heq hm0, fun _ => ?_⟩
      by_cases hm1 : hdr.p0.toBitVec = 1#64
      · rw [hm1]; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
        exact fiExec_call_hmacLike384 hHmac (.inl hm1) (fun _ _ => by simp [fiModeOut384, hm1])
          hmacSha384_length hin1 hbs2 h16 hmHdr hQ
      · refine ⟨fun heq => absurd heq hm1, fun _ => ?_⟩
        by_cases hm2 : hdr.p0.toBitVec = 2#64
        · rw [hm2]; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
          exact fiExec_call_hmacLike384 hExt (.inr hm2) (fun _ _ => by simp [fiModeOut384, hm2])
            hkdfExtractSha384_length hin1 hbs2 h16 hmHdr hQ
        · refine ⟨fun heq => absurd heq hm2, fun _ => ?_⟩
          by_cases hm3 : hdr.p0.toBitVec = 3#64
          · rw [hm3]; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
            rw [show BitVec.ult 12240 hdr.p1.toBitVec = decide (12240 < hdr.p1.toNat) from
              by simp [BitVec.ult, BitVec.toNat_ofNat]]
            by_cases hpbad : 12240 < hdr.p1.toNat
            · rw [decide_eq_true hpbad]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
              simpa [fiModeValid384, hm3, show ¬ (hdr.p1.toNat ≤ hkdfMaxOkmBytes384) by
                dsimp [hkdfMaxOkmBytes384]; omega] using hQ
            · rw [decide_eq_false hpbad]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
              have hpLe : hdr.p1.toNat ≤ hkdfMaxOkmBytes384 := by dsimp [hkdfMaxOkmBytes384]; omega
              have hneed : (hdr.p1.toBitVec + 1360#64).toNat = hdr.p1.toNat + 1360 := by
                rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega
              rw [show BitVec.ult n (hdr.p1.toBitVec + 1360) =
                  decide (n.toNat < hdr.p1.toNat + 1360)
                from by simp [BitVec.ult, hneed]]
              by_cases hnlt : n.toNat < hdr.p1.toNat + 1360
              · rw [decide_eq_true hnlt]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
                simpa [fiModeValid384, hm3, show ¬ (hdr.p1.toNat + hkdfExpandWorkBytes384 ≤ n.toNat)
                  by dsimp [hkdfExpandWorkBytes384]; omega] using hQ
              · rw [decide_eq_false hnlt]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
                have hnGe : hdr.p1.toNat + hkdfExpandWorkBytes384 ≤ n.toNat := by
                  dsimp [hkdfExpandWorkBytes384]; omega
                by_cases hexp : hkdfExpandValid384 hdr.p1.toBitVec (len1 - 16#64) len2
                · have hmSp := hmHdr
                  have hspPo := region_split (a := po) (n1 := hdr.p1.toNat + hkdfExpandWorkBytes384)
                    (n2 := n.toNat - (hdr.p1.toNat + hkdfExpandWorkBytes384)) (by omega)
                  rw [show hdr.p1.toNat + hkdfExpandWorkBytes384 + (n.toNat - (hdr.p1.toNat +
                    hkdfExpandWorkBytes384)) = n.toNat by omega] at hspPo; rw [hspPo] at hmSp
                  let okm := hkdfExpandSha384 in1 bs2 hdr.p1.toNat
                  have hokmLen : okm.length = hdr.p1.toNat := hkdfExpandSha384_length _ _ _ hpLe
                  refine wp_call_has hExp (fun r m' => r = (1#64, ()) ∧ (bytes p1 (hdr.encode ++
                      in1) ⋆ bytes p2 bs2 ⋆ bytes po (okm ++ List.replicate hkdfExpandWorkBytes384
                      0) ⋆ region (po + BitVec.ofNat 64 (okm.length + hkdfExpandWorkBytes384))
                        (n.toNat - (okm.length + hkdfExpandWorkBytes384)) ⋆ R) m') (by
                    dsimp only [hkdfExpandSha384Spec, vals, Arg.val]
                    rw [show (16 : BitVec 64) = 16#64 from rfl, ite_eq_left hexp]
                    have hmE : (region po (hdr.p1.toBitVec.toNat + hkdfExpandWorkBytes384) ⋆
                        bytes (p1 + 16) in1 ⋆ bytes p2 bs2 ⋆ (bytes p1 hdr.encode ⋆
                          region (po + BitVec.ofNat 64 (hdr.p1.toNat + hkdfExpandWorkBytes384))
                            (n.toNat - (hdr.p1.toNat + hkdfExpandWorkBytes384)) ⋆ R)) m := by
                      rw [show hdr.p1.toBitVec.toNat = hdr.p1.toNat from rfl]
                      exact sep_ac hmSp
                    refine ⟨in1, bs2, bytes p1 hdr.encode ⋆ region (po + BitVec.ofNat 64
                        (hdr.p1.toNat + hkdfExpandWorkBytes384)) (n.toNat - (hdr.p1.toNat +
                        hkdfExpandWorkBytes384)) ⋆ R, hl1.symm, hbs2, hmE,
                      fun m' hm' => ⟨rfl, ?_⟩⟩
                    have hpo : po + BitVec.ofNat 64 hdr.p1.toNat = po + hdr.p1.toBitVec :=
                      congrArg (po + ·) (BitVec.eq_of_toNat_eq (by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt hdr.p1)]; rfl))
                    rw [show (16#64 : BitVec 64) = 16 from rfl,
                      show hdr.p1.toBitVec.toNat = hdr.p1.toNat from rfl] at hm'
                    rw [hp1Sep, bytes_append_sep po okm _
                      (by rw [hokmLen, List.length_replicate]
                          dsimp only [hkdfExpandWorkBytes384]; omega), hokmLen, hpo]
                    simp only [sep_assoc] at hm' ⊢
                    -- hm': okm ⋆ rep ⋆ in1 ⋆ bs2 ⋆ hdr ⋆ regRem ⋆ R
                    have b1 := s0 _ (s1 _ (s2 _ (s3 _ hm')))
                    have b2 := s1 _ (s2 _ b1)
                    exact s2 _ (s3 _ b2))
                    fun _ m' ⟨hr, hm'⟩ => by
                      cases hr; t_wp_unfold
                      have hv : fiModeValid384 hdr.p0.toBitVec hdr.p1.toBitVec len1 len2 n = true
                          := by rcases hexp with ⟨_, _, _, _⟩
                                simp [fiModeValid384, hm3, h16, hpLe, hnGe]; omega
                      rw [hv, ite_eq_left rfl] at hQ
                      rw [show fiModeOut384 hdr.p0.toBitVec hdr.p1.toBitVec in1 bs2 = okm by
                            simp [fiModeOut384, hm3, okm],
                          show fiModeWorkLen384 hdr.p0.toBitVec = hkdfExpandWorkBytes384 by
                            simp [fiModeWorkLen384, hm3]] at hQ
                      exact hQ m' hm'
                · exact fiExec_ret0_call hExp _
                    (by dsimp only [hkdfExpandSha384Spec, vals, Arg.val]
                        rw [show (16 : BitVec 64) = 16#64 from rfl, ite_eq_right hexp]
                        exact ⟨rfl, rfl⟩)
                    (by have hinv :
                            fiModeValid384 hdr.p0.toBitVec hdr.p1.toBitVec len1 len2 n = false := by
                          simp [fiModeValid384, hm3, hkdfExpandValid384] at hexp ⊢; omega
                        rwa [hinv, ite_eq_right Bool.false_ne_true] at hQ)
          · refine ⟨fun heq => absurd heq hm3, fun _ => ?_⟩
            have hinv : fiModeValid384 hdr.p0.toBitVec hdr.p1.toBitVec len1 len2 n = false := by
              simp [fiModeValid384, beq_iff_eq, hm0, hm1, hm2, hm3]
            rwa [hinv, ite_eq_right Bool.false_ne_true] at hQ
  · rw [decide_eq_true (by omega)]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    rwa [sha384FiExecSpec, dite_eq_right h16] at hspec

/-! ## 5. Well-Formedness, DOIT Safety, & Module Certificate (`sha384Mod_ok`) -/
@[expose] public def sha384SpecTbl : List SpecEntry :=
  [ .ofFn Sha512.sha512InitKFn sha512InitKSpec false, .ofFn Sha512.sha512CompressWFn
      sha512CompressWSpec false, .ofFn Sha512.sha512CompressBlocksFn sha512CompressBlocksSpec
      false, .ofFn Sha512.sha512FinalizeTailFn sha512FinalizeTailSpec false, .ofFn sha384InitIvFn
      sha384InitIvSpec false, .ofFn sha384StoreBeFn sha384StoreBeSpec false, .ofFn ctEq48Fn
      ctEq48Spec false, .ofFn sha384MemzeroFn sha384MemzeroSpec false, .ofFn sha384CopyBytesFn
      sha384CopyBytesSpec false, .ofFn sha384XorPad128Fn sha384XorPad128Spec false, .ofFn
      sha384CtxUpdateFn sha384CtxUpdateSpec false, .ofFn sha384CtxFinalFn sha384CtxFinalSpec
      false, .ofFn sha384HashKFn sha384HashKSpec false, .ofFn sha384HashFn sha384HashSpec false,
    .ofFn hmacNormKey384Fn hmacNormKey384Spec false, .ofFn hmacOuterHash384Fn hmacOuterHash384Spec
      false, .ofFn hmacSha384Fn hmacSha384Spec false, .ofFn hmacSha384VerifyFn hmacSha384VerifySpec
      false, .ofFn hkdfExtractSha384Fn hkdfExtractSha384Spec false, .ofFn hkdfExpandSha384Fn
      hkdfExpandSha384Spec false, .ofFn sha384FiExecFn sha384FiExecSpec false ]
@[expose] public def sha384Env : Env := Env.ofTable sha384SpecTbl
private theorem sat_has0 {Γ : Env} {e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (e :: es)) (hn : e.noExit = false) : Γ.Has e.name e.spec :=
  h.has_of_noExit_false (.head _) hn
private theorem sat_tail {Γ : Env} {e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (e :: es)) : Γ.Sat es := fun x hx => h x (.tail _ hx)
public theorem sha384Mod_ok : ModuleOk sha384Env sha384Mod := by
  refine ModuleOk.ofCanonicalTrie sha384Mod_acyclicTrie sha384Mod_fn_wf rfl fun Γ hsat => ?_
  let h0 := sat_has0 hsat rfl; let s1 := sat_tail hsat
  let h1 := sat_has0 s1 rfl; let s2 := sat_tail s1; let h2 := sat_has0 s2 rfl
  let s3 := sat_tail s2; let h3 := sat_has0 s3 rfl; let s4 := sat_tail s3
  let h4 := sat_has0 s4 rfl; let s5 := sat_tail s4; let h5 := sat_has0 s5 rfl
  let s6 := sat_tail s5; let h6 := sat_has0 s6 rfl; let s7 := sat_tail s6
  let h7 := sat_has0 s7 rfl; let s8 := sat_tail s7; let h8 := sat_has0 s8 rfl
  let s9 := sat_tail s8; let h9 := sat_has0 s9 rfl; let s10 := sat_tail s9
  let h10 := sat_has0 s10 rfl; let s11 := sat_tail s10; let h11 := sat_has0 s11 rfl
  let s12 := sat_tail s11; let h12 := sat_has0 s12 rfl; let s13 := sat_tail s12
  let h13 := sat_has0 s13 rfl; let s14 := sat_tail s13; let h14 := sat_has0 s14 rfl
  let s15 := sat_tail s14; let h15 := sat_has0 s15 rfl; let s16 := sat_tail s15
  let h16 := sat_has0 s16 rfl; let s17 := sat_tail s16; let s18 := sat_tail s17
  let h18 := sat_has0 s18 rfl; let h19 := sat_has0 (sat_tail s18) rfl
  exact ⟨SpecEntry.Impl.of (sha512InitK_wp Γ), SpecEntry.Impl.of (sha512CompressW_wp Γ),
    SpecEntry.Impl.of (sha512CompressBlocks_wp h1), SpecEntry.Impl.of (sha512FinalizeTail_wp h1),
    SpecEntry.Impl.of (sha384InitIv_wp Γ), SpecEntry.Impl.of (sha384StoreBe_wp Γ),
    SpecEntry.Impl.of (ctEq48_wp Γ), SpecEntry.Impl.of (sha384Memzero_wp Γ),
    SpecEntry.Impl.of (sha384CopyBytes_wp Γ), SpecEntry.Impl.of (sha384XorPad128_wp Γ),
    SpecEntry.Impl.of (sha384CtxUpdate_wp h8 h1 h2), SpecEntry.Impl.of (sha384CtxFinal_wp h5 h7 h1),
    SpecEntry.Impl.of (sha384HashK_wp h4 h2 h3 h5), SpecEntry.Impl.of (sha384Hash_wp h0 h12 h7),
    SpecEntry.Impl.of (hmacNormKey384_wp h7 h12 h8),
    SpecEntry.Impl.of (hmacOuterHash384_wp h4 h10 h11),
    SpecEntry.Impl.of (hmacSha384_wp h0 h14 h9 h4 h1 h2 h3 h5 h7),
    SpecEntry.Impl.of (hmacSha384Verify_wp h16 h6 h7), SpecEntry.Impl.of (hkdfExtractSha384_wp h16),
    SpecEntry.Impl.of (hkdfExpandSha384_wp h0 h14 h9 h4 h10 h11 h15 h8 h7),
    SpecEntry.Impl.of (sha384FiExec_wp h13 h16 h18 h19), trivial⟩
public theorem sha384Env_sat : sha384Env.Sat sha384SpecTbl :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie sha384Mod_acyclicTrie rfl)
private theorem sat_drop5 {Γ : Env} {a b c d e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (a :: b :: c :: d :: e :: es)) : Γ.Sat es :=
  sat_tail (sat_tail (sat_tail (sat_tail (sat_tail h))))
public theorem sha384Env_has_hash : sha384Env.Has "sha384_hash" sha384HashSpec :=
  sat_has0 (sat_tail (sat_tail (sat_tail (sat_drop5 (sat_drop5 sha384Env_sat))))) rfl
public theorem sha384Env_has_hmac : sha384Env.Has "hmac_sha384" hmacSha384Spec :=
  sat_has0 (sat_tail (sat_drop5 (sat_drop5 (sat_drop5 sha384Env_sat)))) rfl
public theorem sha384Env_has_verify :
    sha384Env.Has "hmac_sha384_verify" hmacSha384VerifySpec :=
  sat_has0 (sat_tail (sat_tail (sat_drop5 (sat_drop5 (sat_drop5 sha384Env_sat))))) rfl
public theorem sha384Env_has_extract : sha384Env.Has "hkdf_extract_sha384" hkdfExtractSha384Spec :=
  sat_has0 (sat_tail (sat_tail (sat_tail (sat_drop5 (sat_drop5 (sat_drop5 sha384Env_sat)))))) rfl
public theorem sha384Env_has_expand : sha384Env.Has "hkdf_expand_sha384" hkdfExpandSha384Spec :=
  sat_has0 (sat_tail (sat_tail (sat_tail (sat_tail (sat_drop5 (sat_drop5 (sat_drop5
    sha384Env_sat))))))) rfl
public theorem sha384Env_has_fiExec : sha384Env.Has "sha384_fi_exec" sha384FiExecSpec :=
  sat_has0 (sat_drop5 (sat_drop5 (sat_drop5 (sat_drop5 sha384Env_sat)))) rfl

end LeanQbe.T.Examples.Crypto.Sha384
