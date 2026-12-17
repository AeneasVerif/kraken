/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `bssl_mlkem768_parse_public_key`

Proves FIPS 203 §7.2 encapsulation-key parsing & modulus validation (`< 3329`), public matrix
expansion `expandMatrixABssl`, and `SHA3-256(ek)` hashing against
`bsslMlkem768ParsePublicKeySpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private theorem region_update_preserve_inter {ro : RoState} {p : BitVec 64} {n : Nat}
    {P Rest : Mem 64 → Prop} {m m' : Mem 64}
    (h0 : (region p n ⋆ Rest) m) (hd0 : m.inter ro.mem = ∅)
    (hsub : ∀ mx, P mx → region p n mx)
    (hm' : (P ⋆ (fun mf => Rest mf ∧ mf.inter ro.mem = ∅)) m') :
    (P ⋆ Rest) m' ∧ m'.inter ro.mem = ∅ := by
  have hsp0 := sep_inter_empty_split h0 hd0
  rw [sep_iff] at hsp0 hm'
  obtain ⟨m0a, m0b, _, _, ⟨⟨bs0, hbs0L, rfl⟩, hd0a⟩, _⟩ := hsp0
  obtain ⟨m1a, m1b, rfl, hdj1, hP1, ⟨hR1, hd1b⟩⟩ := hm'
  obtain ⟨bs1, hbs1L, hm1aEq⟩ := hsub m1a hP1
  subst hm1aEq
  have hd1a : (bs1.At p).inter ro.mem = ∅ := At_inter_empty_of_len hd0a (by omega)
  refine ⟨sep_iff.mpr ⟨bs1.At p, m1b, rfl, hdj1, hP1, hR1⟩, ?_⟩
  exact (sep_inter_empty_join (P := P) (Q := Rest)
    (sep_iff.mpr ⟨bs1.At p, m1b, rfl, hdj1, ⟨hP1, hd1a⟩, ⟨hR1, hd1b⟩⟩)).2

private theorem region_pub_split (p : BitVec 64) :
    region p bsslMlKemPubBytes =
      (region p bsslMlKemScalarBytes ⋆ region (p + 512#64) bsslMlKemScalarBytes ⋆
        region (p + 1024#64) bsslMlKemScalarBytes ⋆ region (p + 1536#64) 32 ⋆
        region (p + 1568#64) 32 ⋆ region (p + 1600#64) bsslMlKemMatBytes) := by
  dsimp only [bsslMlKemPubBytes, bsslMlKemScalarBytes, bsslMlKemMatBytes]
  rw [show (6208 : Nat) = 512 + (512 + (512 + (32 + (32 + 4608)))) from rfl,
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, show (512#64 : BitVec 64) + 512#64 = 1024#64 from rfl,
    show (1024#64 : BitVec 64) + 512#64 = 1536#64 from rfl,
    show (1536#64 : BitVec 64) + 32#64 = 1568#64 from rfl,
    show (1568#64 : BitVec 64) + 32#64 = 1600#64 from rfl,
    sep_assoc]

private theorem ek_slice_split (p : BitVec 64) (ek : List UInt8) (hl : ek.length = 1184) :
    Eq (ek.At p) =
      (Eq ((ek.take 384).At p) ⋆
        Eq (((ek.drop 384).take 384).At (p + 384#64)) ⋆
        Eq (((ek.drop 768).take 384).At (p + 768#64)) ⋆
        Eq ((ek.drop 1152).At (p + 1152#64))) := by
  have h1 : ek = ek.take 384 ++ ((ek.drop 384).take 384 ++
      ((ek.drop 768).take 384 ++ ek.drop 1152)) := by
    calc ek = ek.take 384 ++ ek.drop 384 := (List.take_append_drop 384 ek).symm
      _ = ek.take 384 ++ ((ek.drop 384).take 384 ++ (ek.drop 384).drop 384) :=
          congrArg (ek.take 384 ++ ·) (List.take_append_drop 384 (ek.drop 384)).symm
      _ = ek.take 384 ++ ((ek.drop 384).take 384 ++
            ((ek.drop 768).take 384 ++ (ek.drop 768).drop 384)) := by
          rw [List.drop_drop, show 384 + 384 = 768 from rfl]
          exact congrArg (fun x => ek.take 384 ++ ((ek.drop 384).take 384 ++ x))
            (List.take_append_drop 384 (ek.drop 768)).symm
      _ = ek.take 384 ++ ((ek.drop 384).take 384 ++
            ((ek.drop 768).take 384 ++ ek.drop 1152)) := by
          rw [List.drop_drop]
  have hl0 : (ek.take 384).length = 384 := by rw [List.length_take, hl]; rfl
  have hl1 : ((ek.drop 384).take 384).length = 384 := by
    rw [List.length_take, List.length_drop, hl]; rfl
  have hl2 : ((ek.drop 768).take 384).length = 384 := by
    rw [List.length_take, List.length_drop, hl]; rfl
  have hl3 : (ek.drop 1152).length = 32 := by rw [List.length_drop, hl]
  have ha1 := Mem.At_append_sep ((ek.drop 768).take 384) (ek.drop 1152) (p + 768#64) (by omega)
  have ha2 := Mem.At_append_sep ((ek.drop 384).take 384)
    ((ek.drop 768).take 384 ++ ek.drop 1152) (p + 384#64) (by rw [List.length_append]; omega)
  have ha3 := Mem.At_append_sep (ek.take 384)
    ((ek.drop 384).take 384 ++ ((ek.drop 768).take 384 ++ ek.drop 1152)) p
    (by rw [List.length_append, List.length_append]; omega)
  rw [hl2] at ha1; rw [hl1] at ha2; rw [hl0] at ha3
  rw [BitVec.add_assoc, show (768#64 : BitVec 64) + 384#64 = 1152#64 from rfl] at ha1
  rw [BitVec.add_assoc, show (384#64 : BitVec 64) + 384#64 = 768#64 from rfl] at ha2
  calc Eq (ek.At p)
      = Eq ((ek.take 384 ++ ((ek.drop 384).take 384 ++
          ((ek.drop 768).take 384 ++ ek.drop 1152))).At p) :=
        congrArg (fun l => Eq (l.At p)) h1
    _ = _ := by rw [ha3, ha2, ha1]; simp only [sep_assoc]

private theorem byteDecode12Checked_len {bs : List UInt8} {f : Poly}
    (h : byteDecode12Checked bs = some f) : f.length = mlkemN := by
  unfold byteDecode12Checked at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h; simp
    · cases h

private theorem vecByteDecode12Checked_take_eq (ek : List UInt8) (hl : ek.length = 1184) :
    vecByteDecode12Checked (ek.take mlkem768DkPkeBytes) =
      match byteDecode12Checked (ek.take 384),
            byteDecode12Checked ((ek.drop 384).take 384),
            byteDecode12Checked ((ek.drop 768).take 384) with
      | some v0, some v1, some v2 => some [v0, v1, v2]
      | _, _, _ => none := by
  unfold vecByteDecode12Checked
  have htkL : (ek.take mlkem768DkPkeBytes).length = mlkemK * 384 := by
    rw [List.length_take, hl]; rfl
  simp only [htkL, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have h0 : (ek.take mlkem768DkPkeBytes).take 384 = ek.take 384 := by
    rw [List.take_take]; rfl
  have h1 : ((ek.take mlkem768DkPkeBytes).drop 384).take 384 = (ek.drop 384).take 384 := by
    rw [List.drop_take, List.take_take]; rfl
  have h2 : ((ek.take mlkem768DkPkeBytes).drop 768).take 384 = (ek.drop 768).take 384 := by
    rw [List.drop_take, List.take_take]; rfl
  rw [h0, h1, h2]; rfl

/-- WP soundness proof for `bssl_mlkem768_parse_public_key` against
`bsslMlkem768ParsePublicKeySpec`. -/
public theorem bssl_mlkem768_parse_public_key_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec12 : Γ.Has "mlkem_scalar_decode_12" mlkemScalarDecode12Spec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hExp : Γ.Has "mlkem_matrix_expand" (mlkemMatrixExpandSpec ro))
    (hHash : Γ.Has "bssl_keccak_oneshot" (bsslKeccakOneshotSpec ro)) :
    ∀ xs m Q X, bsslMlkem768ParsePublicKeySpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_mlkem768_parse_public_key_body xs m Q X := by
  rintro ⟨pubPtr, inPtr, inLen, ⟨⟩⟩ m Q X hpre
  unfold bsslMlkem768ParsePublicKeySpec at hpre
  unfold Func.wpRoInd bssl_mlkem768_parse_public_key_body
  dsimp only at hpre ⊢
  by_cases hbad : pubPtr = 0#64 ∨ inPtr = 0#64 ∨ inLen ≠ BitVec.ofNat 64 mlkem768EkBytes
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)] at hpre
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases h1 : pubPtr = 0#64
    · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
        (fun hf => by dsimp only [Arg.val] at hf; rw [h1] at hf; cases hf)
    · refine mlkem_wp_jnz (fun ht => False.elim (h1 (by
        dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
        (fun _ => ?_)
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      by_cases h2 : inPtr = 0#64
      · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
          (fun hf => by dsimp only [Arg.val] at hf; rw [h2] at hf; cases hf)
      · refine mlkem_wp_jnz (fun ht => False.elim (h2 (by
          dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
          (fun _ => ?_)
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        have h3 : inLen ≠ 1184#64 := by
          rcases hbad with h | h | h <;> first | exact h | contradiction
        refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
          (fun hf => False.elim ((of_decide_eq_false (by dsimp only [Arg.val] at hf; exact hf)) h3))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)] at hpre
    have hne1 : pubPtr ≠ 0#64 := fun h => hbad (Or.inl h)
    have hne2 : inPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hlenEq : inLen = 1184#64 :=
      Classical.byContradiction fun h => hbad (Or.inr (Or.inr h))
    rcases hpre with ⟨ek, R, hekL, hro, hd0, hm0, hPost⟩
    -- Pass null/len checks
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    refine mlkem_wp_jnz (fun ht => False.elim (hne1 (by
      dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
      (fun _ => ?_)
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    refine mlkem_wp_jnz (fun ht => False.elim (hne2 (by
      dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
      (fun _ => ?_)
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    refine mlkem_wp_jnz (fun ht => by
      dsimp only [Arg.val] at ht; rw [hlenEq] at ht; cases ht) (fun _ => ?_)
    rw [region_pub_split pubPtr] at hm0
    have hekL' : ek.length = 1184 := hekL
    let sliceOf (r : Nat) : List UInt8 := (ek.drop (384 * r)).take 384
    have hsliceL : ∀ r < 3, (sliceOf r).length = 384 := fun r hr => by
      dsimp only [sliceOf]; rw [List.length_take, List.length_drop, hekL']; omega
    let tSlot (r done : Nat) (ts : PolyVec) : Mem 64 → Prop :=
      if r < done then ScalarMem (pubPtr + BitVec.ofNat 64 (512 * r)) (ts.getD r polyZero)
      else region (pubPtr + BitVec.ofNat 64 (512 * r)) bsslMlKemScalarBytes
    let TailPub : Mem 64 → Prop :=
      region (pubPtr + 1536#64) 32 ⋆ region (pubPtr + 1568#64) 32 ⋆
      region (pubPtr + 1600#64) bsslMlKemMatBytes
    let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
      i.toNat ≤ 3 ∧ ml.inter ro.mem = ∅ ∧
      ∃ ts : PolyVec, ts.length = i.toNat ∧
        (∀ r < i.toNat, byteDecode12Checked (sliceOf r) = some (ts.getD r polyZero) ∧
          (ts.getD r polyZero).length = mlkemN) ∧
        (tSlot 0 i.toNat ts ⋆ tSlot 1 i.toNat ts ⋆ tSlot 2 i.toNat ts ⋆ TailPub ⋆
          Eq (ek.At inPtr) ⋆ R) ml
    refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 3 - i.toNat) (fun J hJ => ?_)
      (fun J (i, ()) ml hI ih => ?_)
    · dsimp only [wpRoInd, vals, Arg.val]
      refine hJ (0#64, ()) m ⟨Nat.zero_le _, hd0, [], rfl,
        fun _ hr => by have : (0#64 : BitVec 64).toNat = 0 := rfl; omega, ?_⟩
      dsimp only [tSlot, TailPub]
      simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.not_lt_zero, ↓reduceIte,
        show 512 * 0 = 0 from rfl, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
        BitVec.add_zero]
      fperm hm0
    · rcases hI with ⟨hile, hdl, ts, htsL, htsOk, hml⟩
      dsimp only [Blocks.get]
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      by_cases hlt : i < 3#64
      · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
        have hiLt3 : i.toNat < 3 := hiLt
        have hci : BitVec.ult i (3 : BitVec 64) = true := by simp [BitVec.ult, hiLt3]
        refine mlkem_wp_jnz (fun _ => ?_)
          (fun hf => by dsimp only [Arg.val] at hf; rw [hci] at hf; cases hf)
        have h512 : i * (512 : BitVec 64) = BitVec.ofNat 64 (512 * i.toNat) := by
          have h5 : (512 : BitVec 64).toNat = 512 := rfl
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, h5, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i.toNat * 512 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 512 * i.toNat < 2 ^ 64), Nat.mul_comm]
        have h384 : i * (384 : BitVec 64) = BitVec.ofNat 64 (384 * i.toNat) := by
          have h3 : (384 : BitVec 64).toNat = 384 := rfl
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, h3, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i.toNat * 384 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 384 * i.toNat < 2 ^ 64), Nat.mul_comm]
        -- Focus region (pubPtr + 512 * i) 512 and sliceOf i
        have hfocus : ∃ (OtherSlots OtherEk : Mem 64 → Prop),
            (region (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) bsslMlKemScalarBytes ⋆
              Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) ⋆
              OtherSlots ⋆ OtherEk ⋆ TailPub ⋆ R) ml ∧
            (∀ f m', (ScalarMem (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) f ⋆
              Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) ⋆
              OtherSlots ⋆ OtherEk ⋆ TailPub ⋆ R) m' →
              (tSlot 0 (i.toNat + 1) (ts ++ [f]) ⋆ tSlot 1 (i.toNat + 1) (ts ++ [f]) ⋆
                tSlot 2 (i.toNat + 1) (ts ++ [f]) ⋆ TailPub ⋆ Eq (ek.At inPtr) ⋆ R) m') ∧
            (∀ m', (region (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) bsslMlKemScalarBytes ⋆
              Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) ⋆
              OtherSlots ⋆ OtherEk ⋆ TailPub ⋆ R) m' →
              (region pubPtr bsslMlKemPubBytes ⋆ Eq (ek.At inPtr) ⋆ R) m') := by
          rw [ek_slice_split inPtr ek hekL] at hml
          have hcases : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
          rcases hcases with h | h | h
          · refine ⟨tSlot 1 0 ts ⋆ tSlot 2 0 ts,
              Eq (((ek.drop 384).take 384).At (inPtr + 384#64)) ⋆
                Eq (((ek.drop 768).take 384).At (inPtr + 768#64)) ⋆
                Eq ((ek.drop 1152).At (inPtr + 1152#64)), ?_, ?_, ?_⟩
            · dsimp only [tSlot, sliceOf] at hml ⊢
              simp only [h, Nat.mul_zero, BitVec.add_zero, List.drop_zero,
                Nat.lt_irrefl, ↓reduceIte] at hml ⊢
              fperm hml
            · intro f m' hm'
              have htsNil : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
              rw [ek_slice_split inPtr ek hekL]
              dsimp only [tSlot, sliceOf] at hm' ⊢
              simp only [h, htsNil, List.nil_append, Nat.mul_zero, BitVec.add_zero, List.drop_zero,
                List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
                show 0 < 0 + 1 from by decide, show ¬ (1 < 0 + 1) from by decide,
                show ¬ (2 < 0 + 1) from by decide, Nat.not_lt_zero, ↓reduceIte] at hm' ⊢
              fperm hm'
            · intro m' hm'
              rw [region_pub_split pubPtr, ek_slice_split inPtr ek hekL]
              dsimp only [tSlot, sliceOf, TailPub] at hm' ⊢
              simp only [h, Nat.mul_zero, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
                BitVec.add_zero, List.drop_zero, Nat.not_lt_zero, ↓reduceIte] at hm' ⊢
              fperm hm'
          · refine ⟨tSlot 0 1 ts ⋆ tSlot 2 1 ts,
              Eq ((ek.take 384).At inPtr) ⋆
                Eq (((ek.drop 768).take 384).At (inPtr + 768#64)) ⋆
                Eq ((ek.drop 1152).At (inPtr + 1152#64)), ?_, ?_, ?_⟩
            · dsimp only [tSlot, sliceOf] at hml ⊢
              simp only [h, show 384 * 1 = 384 from rfl, show ¬ (1 < 1) from by decide,
                ↓reduceIte] at hml ⊢
              fperm hml
            · intro f m' hm'
              have hget0 : (ts ++ [f]).getD 0 polyZero = ts.getD 0 polyZero := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega)]
              have hget1 : (ts ++ [f]).getD 1 polyZero = f := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                  show 1 - ts.length = 0 by omega]; rfl
              rw [ek_slice_split inPtr ek hekL]
              dsimp only [tSlot, sliceOf] at hm' ⊢
              simp only [h, hget0, hget1, show 384 * 1 = 384 from rfl,
                show 0 < 1 from by decide, show 0 < 1 + 1 from by decide,
                show 1 < 1 + 1 from by decide, show ¬ (2 < 1) from by decide,
                show ¬ (2 < 1 + 1) from by decide, ↓reduceIte] at hm' ⊢
              fperm hm'
            · intro m' hm'
              have hl0 := (htsOk 0 (by omega)).2
              rw [region_pub_split pubPtr, ek_slice_split inPtr ek hekL]
              dsimp only [tSlot, sliceOf, TailPub] at hm' ⊢
              simp only [h, Nat.mul_zero, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
                show 384 * 1 = 384 from rfl, BitVec.add_zero, show 0 < 1 from by decide,
                show ¬ (2 < 1) from by decide, ↓reduceIte] at hm' ⊢
              have hreg0 := sep_mono (fun _ hx => scalar_to_region512 hl0 hx)
                (by fperm hm' : (ScalarMem pubPtr (ts.getD 0 polyZero) ⋆ _) m')
              fperm hreg0
          · refine ⟨tSlot 0 2 ts ⋆ tSlot 1 2 ts,
              Eq ((ek.take 384).At inPtr) ⋆
                Eq (((ek.drop 384).take 384).At (inPtr + 384#64)) ⋆
                Eq ((ek.drop 1152).At (inPtr + 1152#64)), ?_, ?_, ?_⟩
            · dsimp only [tSlot, sliceOf] at hml ⊢
              simp only [h, show 384 * 2 = 768 from rfl, show ¬ (2 < 2) from by decide,
                ↓reduceIte] at hml ⊢
              fperm hml
            · intro f m' hm'
              have hget0 : (ts ++ [f]).getD 0 polyZero = ts.getD 0 polyZero := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega)]
              have hget1 : (ts ++ [f]).getD 1 polyZero = ts.getD 1 polyZero := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega)]
              have hget2 : (ts ++ [f]).getD 2 polyZero = f := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                  show 2 - ts.length = 0 by omega]; rfl
              rw [ek_slice_split inPtr ek hekL]
              dsimp only [tSlot, sliceOf] at hm' ⊢
              simp only [h, hget0, hget1, hget2, show 384 * 2 = 768 from rfl,
                show 0 < 2 from by decide, show 1 < 2 from by decide,
                show 0 < 2 + 1 from by decide, show 1 < 2 + 1 from by decide,
                show 2 < 2 + 1 from by decide, ↓reduceIte] at hm' ⊢
              fperm hm'
            · intro m' hm'
              have hl0 := (htsOk 0 (by omega)).2
              have hl1 := (htsOk 1 (by omega)).2
              rw [region_pub_split pubPtr, ek_slice_split inPtr ek hekL]
              dsimp only [tSlot, sliceOf, TailPub] at hm' ⊢
              simp only [h, Nat.mul_zero, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
                show 384 * 2 = 768 from rfl, BitVec.add_zero,
                show 0 < 2 from by decide, show 1 < 2 from by decide, ↓reduceIte] at hm' ⊢
              have hreg0 := sep_mono (fun _ hx => scalar_to_region512 hl0 hx)
                (by fperm hm' : (ScalarMem pubPtr (ts.getD 0 polyZero) ⋆ _) m')
              have hreg1 := sep_mono (fun _ hx => scalar_to_region512 hl1 hx)
                (by fperm hreg0 : (ScalarMem (pubPtr + 512#64) (ts.getD 1 polyZero) ⋆ _) m')
              fperm hreg1
        obtain ⟨OtherSlots, OtherEk, hmF, hUnfocusOk, hUnfocusFail⟩ := hfocus
        let RestDec : Mem 64 → Prop :=
          Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) ⋆
          OtherSlots ⋆ OtherEk ⋆ TailPub ⋆ R
        let RestDec2 : Mem 64 → Prop := OtherSlots ⋆ OtherEk ⋆ TailPub ⋆ R
        have hml_dec0 : (region (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) bsslMlKemScalarBytes ⋆
            RestDec) ml := by dsimp only [RestDec]; fperm hmF
        have hml_dec1 : (region (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) bsslMlKemScalarBytes ⋆
            Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) ⋆
            (fun mf => RestDec2 mf ∧ mf.inter ro.mem = ∅)) ml := by
          have h1 : ((region (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) bsslMlKemScalarBytes ⋆
              Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat)))) ⋆ RestDec2) ml :=
                by
            dsimp only [RestDec2]; fperm hmF
          have h2 := sep_inter_empty_split h1 hdl
          exact by have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
        have hsd_sl : ((sliceOf i.toNat).At (inPtr +
          BitVec.ofNat 64 (384 * i.toNat))).inter ro.mem = ∅ := by
          have h1 := sep_inter_empty_split
            (P := Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))))
            (Q := region (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) bsslMlKemScalarBytes ⋆ RestDec2)
            (by dsimp only [RestDec2]; fperm hmF) hdl
          rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        refine wpRoInd_call_m hDec12 ⟨sliceOf i.toNat,
          fun mf => RestDec2 mf ∧ mf.inter ro.mem = ∅,
          hsliceL i.toNat hiLt3, by dsimp only [Arg.val]; rw [h512, h384]; exact hml_dec1, ?_⟩
        cases hdec : byteDecode12Checked (sliceOf i.toNat) with
        | none =>
          intro m1 hm1
          dsimp only [Arg.val] at hm1; rw [h512, h384] at hm1
          have hm1_join : (region (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) bsslMlKemScalarBytes ⋆
              (fun mf => RestDec mf ∧ mf.inter ro.mem = ∅)) m1 := by
            have h1 : ((Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) ⋆
                (fun mf => RestDec2 mf ∧ mf.inter ro.mem = ∅)) ⋆
                region (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) bsslMlKemScalarBytes) m1 := by
              fperm hm1
            have hrepack : ∀ mf,
              (Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) ⋆
                (fun mr => RestDec2 mr ∧ mr.inter ro.mem = ∅)) mf → RestDec mf ∧
                  mf.inter ro.mem = ∅ := by
              intro mf hmf
              have h2 := sep_mono
                (P := Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))))
                (P' := fun mx =>
                  Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) mx ∧
                  mx.inter ro.mem = ∅) (fun mx h => ⟨h, by subst h; exact hsd_sl⟩) hmf
              obtain ⟨hp, hd⟩ := sep_inter_empty_join h2
              exact ⟨by dsimp only [RestDec, RestDec2] at hp ⊢; fperm hp, hd⟩
            have h3 := sep_mono hrepack h1; fperm h3
          obtain ⟨hm1_plain, hd1⟩ :=
            region_update_preserve_inter hml_dec0 hdl (fun _ h => h) hm1_join
          refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
            exact hp) ?_
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; cases ht) (fun _ => ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hvecNone : vecByteDecode12Checked (ek.take mlkem768DkPkeBytes) = none := by
            rw [vecByteDecode12Checked_take_eq ek hekL]
            have hcases : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
            rcases hcases with h | h | h
            · dsimp only [sliceOf] at hdec; simp only [h, Nat.mul_zero, List.drop_zero] at hdec
              simp [hdec]
            · dsimp only [sliceOf] at hdec; simp only [h] at hdec; simp [hdec]
            · dsimp only [sliceOf] at hdec; simp only [h] at hdec; simp [hdec]
          rw [hvecNone] at hPost; dsimp only at hPost
          exact hPost m1 (hUnfocusFail m1
            (by dsimp only [RestDec, RestDec2] at hm1_plain; fperm hm1_plain)) hd1
        | some fi =>
          intro m1 hm1
          dsimp only [Arg.val] at hm1; rw [h512, h384] at hm1
          have hfiL : fi.length = mlkemN := byteDecode12Checked_len hdec
          have hm1_join : (ScalarMem (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) fi ⋆
              (fun mf => RestDec mf ∧ mf.inter ro.mem = ∅)) m1 := by
            have h1 : ((Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) ⋆
                (fun mf => RestDec2 mf ∧ mf.inter ro.mem = ∅)) ⋆
                ScalarMem (pubPtr + BitVec.ofNat 64 (512 * i.toNat)) fi) m1 := by fperm hm1
            have hrepack : ∀ mf,
              (Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) ⋆
                (fun mr => RestDec2 mr ∧ mr.inter ro.mem = ∅)) mf → RestDec mf ∧
                  mf.inter ro.mem = ∅ := by
              intro mf hmf
              have h2 := sep_mono
                (P := Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))))
                (P' := fun mx =>
                  Eq ((sliceOf i.toNat).At (inPtr + BitVec.ofNat 64 (384 * i.toNat))) mx ∧
                  mx.inter ro.mem = ∅) (fun mx h => ⟨h, by subst h; exact hsd_sl⟩) hmf
              obtain ⟨hp, hd⟩ := sep_inter_empty_join h2
              exact ⟨by dsimp only [RestDec, RestDec2] at hp ⊢; fperm hp, hd⟩
            have h3 := sep_mono hrepack h1; fperm h3
          obtain ⟨hm1_plain, hd1⟩ := region_update_preserve_inter hml_dec0 hdl
            (fun _ h => scalar_to_region512 hfiL h) hm1_join
          refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
            exact hp) ?_
          refine mlkem_wp_jnz (fun _ => ?_) (fun hf => by dsimp only [Arg.val] at hf; cases hf)
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hi1_eq]
          refine ih (i + 1#64, ()) m1 (by dsimp only; rw [hi1Eq]; omega)
            ⟨hi1Le, hd1, ts ++ [fi], by simp [htsL, hi1Eq],
            fun r hr => ?_, ?_⟩
          · rw [hi1Eq] at hr
            by_cases heq : r = i.toNat
            · subst heq
              have hget : (ts ++ [fi]).getD i.toNat polyZero = fi := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by omega : ts.length ≤ i.toNat),
                  show i.toNat - ts.length = 0 by omega]
              rw [hget]; exact ⟨hdec, hfiL⟩
            · have hget : (ts ++ [fi]).getD r polyZero = ts.getD r polyZero := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : r < ts.length)]
              rw [hget]; exact htsOk r (by omega)
          · rw [hi1Eq]
            exact hUnfocusOk fi m1 (by dsimp only [RestDec, RestDec2] at hm1_plain; fperm hm1_plain)
      · have hiEq : i.toNat = 3 := bv_eq_of_le_not_lt hile hlt
        have hci : BitVec.ult i (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
        refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
          (fun _ => ?_)
        have htsEq : ts = [ts.getD 0 polyZero, ts.getD 1 polyZero, ts.getD 2 polyZero] := by
          match ts, htsL with
          | [a, b, c], _ => rfl
          | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp at h; omega
        have hvecSome : vecByteDecode12Checked (ek.take mlkem768DkPkeBytes) = some ts := by
          rw [vecByteDecode12Checked_take_eq ek hekL]
          have h0 := (htsOk 0 (by omega)).1
          have h1 := (htsOk 1 (by omega)).1
          have h2 := (htsOk 2 (by omega)).1
          dsimp only [sliceOf] at h0 h1 h2; simp only [Nat.mul_zero, List.drop_zero] at h0
          rw [show 384 * 1 = 384 from rfl] at h1
          rw [show 384 * 2 = 768 from rfl] at h2
          rw [h0, h1, h2]; dsimp only; rw [← htsEq]
        rw [hvecSome] at hPost; dsimp only at hPost
        rcases hPost with ⟨mat, hexpMat, hQ⟩
        have hmVec : (VecMem pubPtr ts ⋆ TailPub ⋆ Eq (ek.At inPtr) ⋆ R) ml := by
          rw [hiEq] at hml
          dsimp only [tSlot, VecMem] at hml ⊢
          simp only [Nat.mul_zero, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
            BitVec.add_zero, show 0 < 3 from by decide, show 1 < 3 from by decide,
            show 2 < 3 from by decide, ↓reduceIte] at hml
          fperm hml
        -- Step 1: bssl_memcpy_u8(&pub->rho[0], in + 1152, 32)
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        have hrhoOff : pubPtr + (1536 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
            pubPtr + 1536#64 := by
          have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
          rw [h0, BitVec.add_zero]; rfl
        have hrhoL : (ek.drop 1152).length = 32 := by rw [List.length_drop, hekL']
        have hekSp : ek = ek.take 1152 ++ ek.drop 1152 := (List.take_append_drop 1152 ek).symm
        have hekAt := Mem.At_append_sep (ek.take 1152) (ek.drop 1152) inPtr
          (by rw [List.length_take, hekL']; omega)
        rw [List.length_take, hekL', show min 1152 1184 = 1152 from rfl, ← hekSp] at hekAt
        let RestCpy : Mem 64 → Prop :=
          Eq ((ek.drop 1152).At (inPtr + 1152#64)) ⋆
          Eq ((ek.take 1152).At inPtr) ⋆
          VecMem pubPtr ts ⋆ region (pubPtr + 1568#64) 32 ⋆
          region (pubPtr + 1600#64) bsslMlKemMatBytes ⋆ R
        have hmVec' : (region (pubPtr + 1536#64) 32 ⋆ RestCpy) ml := by
          rw [hekAt] at hmVec; dsimp only [TailPub, RestCpy] at hmVec ⊢; fperm hmVec
        have hmCpyPre : (region (pubPtr + 1536#64) 32 ⋆
            (fun mf => RestCpy mf ∧ mf.inter ro.mem = ∅)) ml :=
          sep_mono (fun _ h => h.1) (sep_inter_empty_split hmVec' hdl)
        refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨ek.drop 1152,
          fun mf => RestCpy mf ∧ mf.inter ro.mem = ∅,
          by simpa using hrhoL, by dsimp only [Arg.val]; rw [hrhoOff]; exact hmCpyPre,
          Or.inl fun mr hmr => ⟨Eq ((ek.take 1152).At inPtr) ⋆ VecMem pubPtr ts ⋆
            region (pubPtr + 1568#64) 32 ⋆ region (pubPtr + 1600#64) bsslMlKemMatBytes ⋆ R,
            by dsimp only [RestCpy] at hmr; fperm hmr.1⟩,
          fun m1 hm1 => ?_⟩))
        dsimp only [Arg.val] at hm1; rw [hrhoOff] at hm1
        obtain ⟨hm1_plain, hd1⟩ := region_update_preserve_inter hmVec' hdl
          (fun _ (h : Eq ((ek.drop 1152).At (pubPtr + 1536#64)) _) => ⟨_, hrhoL, h.symm⟩) hm1
        have hm1_ek : (region (pubPtr + 1600#64) bsslMlKemMatBytes ⋆
            Eq ((ek.drop 1152).At (pubPtr + 1536#64)) ⋆
            (VecMem pubPtr ts ⋆ region (pubPtr + 1568#64) 32 ⋆ Eq (ek.At inPtr) ⋆ R)) m1 := by
          have h1 : ((Eq ((ek.take 1152).At inPtr) ⋆ Eq ((ek.drop 1152).At (inPtr + 1152#64))) ⋆
              region (pubPtr + 1600#64) bsslMlKemMatBytes ⋆
              Eq ((ek.drop 1152).At (pubPtr + 1536#64)) ⋆
              VecMem pubPtr ts ⋆ region (pubPtr + 1568#64) 32 ⋆ R) m1 := by
            dsimp only [RestCpy] at hm1_plain; fperm hm1_plain
          rw [← hekAt] at h1; fperm h1
        -- Step 2: mlkem_matrix_expand(&pub->m, &pub->rho[0])
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        refine wpRoInd_call_m hExp ⟨ek.drop 1152, mat,
          VecMem pubPtr ts ⋆ region (pubPtr + 1568#64) 32 ⋆ Eq (ek.At inPtr) ⋆ R,
          hrhoL, hexpMat, hro.2, hd1, by dsimp only [Arg.val]; rw [hrhoOff]; exact hm1_ek,
          fun m2 hm2 hd2 => ?_⟩
        dsimp only [Arg.val] at hm2; rw [hrhoOff] at hm2
        -- Step 3: bssl_keccak_oneshot(&pub->public_key_hash[0], 32, in, 1184, SHA3_256)
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        have hpkhOff : pubPtr + (1568 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
            pubPtr + 1568#64 := by
          have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
          rw [h0, BitVec.add_zero]; rfl
        refine wpRoInd_call_m hHash ?_
        dsimp only [bsslKeccakOneshotSpec, vals, Arg.val]
        have hcfgOk : ¬ (¬ keccakConfigValid (0 : BitVec 32).toNat = true ∨
            (keccakReqOutLen (0 : BitVec 32).toNat ≠ 0 ∧
              (32 : BitVec 64).toNat ≠ keccakReqOutLen (0 : BitVec 32).toNat)) := by
          decide
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcfgOk)]
        refine ⟨ek, VecMem pubPtr ts ⋆ Eq ((ek.drop 1152).At (pubPtr + 1536#64)) ⋆
            MatMem (pubPtr + 1600#64) mat ⋆ Eq (ek.At inPtr) ⋆ R,
          hro.2, hd2, by simpa using hekL',
          by rw [hpkhOff]; fperm hm2,
          Or.inr (Or.inl fun mr hmr => ⟨VecMem pubPtr ts ⋆
            Eq ((ek.drop 1152).At (pubPtr + 1536#64)) ⋆ MatMem (pubPtr + 1600#64) mat ⋆ R,
            by fperm hmr⟩),
          fun m3 hm3 hd3 => ?_⟩
        rw [hpkhOff] at hm3
        dsimp only [wpRoInd, vals, Arg.val]
        exact hQ m3 (by
          dsimp only [MlKemPubMem, sha3_256, mlkem768DkPkeBytes]
          fperm hm3) hd3

#assert_std3 bssl_mlkem768_parse_public_key_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
