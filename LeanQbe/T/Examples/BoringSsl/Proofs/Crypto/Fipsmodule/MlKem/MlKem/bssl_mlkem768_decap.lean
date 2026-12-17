/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.StackHelpers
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
# Kissat-Style Proof: `bssl_mlkem768_decap`

Proves `bssl_mlkem768_decap_wp` (`<= std3`, `0` `public section`, `framecalc.check true`) matching
`bsslMlkem768DecapSpec` (FIPS 203 Alg. 18 `ML-KEM.Decaps_internal`, including constant-time FO
implicit rejection `J(z || ct)` and scrubbing of all `5` stack temporaries).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

/-! ## 1. Pure Length, Branchless FO Select, & Keccak Context Scrub Helpers -/

private theorem ptr0_u8 (p : BitVec 64) : p + BitVec.signExtend 64 (0 : BitVec 32) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem ptr32_u8 (p : BitVec 64) :
    p + BitVec.signExtend 64 (32 : BitVec 32) = p + 32#64 := by
  have h : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
  rw [h]

private theorem ptr0_u64 (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem sha3_512_len (msg : List UInt8) : (sha3_512 msg).length = 64 := by
  unfold sha3_512 keccakSponge; rw [List.length_take]
  have h1 : (64 + 72 - 1) / 72 = 1 := rfl
  rw [h1]
  simp [keccakSqueezeAux, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, storeU64LE]

private theorem sha3_256_len (msg : List UInt8) : (sha3_256 msg).length = 32 := by
  unfold sha3_256 keccakSponge; rw [List.length_take]
  have h1 : (32 + 136 - 1) / 136 = 1 := rfl
  rw [h1]
  have hfl8 : ∀ (l : List (List UInt8)), (∀ xs ∈ l, xs.length = 8) →
      l.flatten.length = 8 * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h; rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons,
        Nat.mul_succ, Nat.add_comm]
  rw [keccakSqueezeAux, keccakSqueezeAux, List.append_nil,
    hfl8 _ (fun xs hxs => by simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl),
    List.length_map, List.length_range]
  rfl

private theorem byteEncode_len (d : Nat) (f : Poly) (_hd : (256 * d) % 8 = 0) :
    (byteEncode d f).length = 32 * d := by
  unfold byteEncode bitsToBytes
  rw [List.length_map, List.length_range]
  have hfl : ∀ (l : List (List Nat)), (∀ xs ∈ l, xs.length = d) →
      l.flatten.length = d * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h; rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons,
        Nat.mul_succ, Nat.add_comm]
  rw [hfl _ (fun xs hxs => by simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp),
    List.length_map, List.length_range]
  have hn : mlkemN = 256 := rfl; rw [hn]; omega

private theorem kdfJ_len (msg : List UInt8) : (kdfJ msg).length = 32 := by
  unfold kdfJ shake256 keccakSponge; rw [List.length_take]
  have h1 : (32 + 136 - 1) / 136 = 1 := rfl
  rw [h1]
  have hfl8 : ∀ (l : List (List UInt8)), (∀ xs ∈ l, xs.length = 8) →
      l.flatten.length = 8 * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h; rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons,
        Nat.mul_succ, Nat.add_comm]
  rw [keccakSqueezeAux, keccakSqueezeAux, List.append_nil,
    hfl8 _ (fun xs hxs => by simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl),
    List.length_map, List.length_range]
  rfl

private theorem fo_select_byte (a b : UInt8) (eq : Bool) :
    let mask : BitVec 8 := if eq = true then 0xff#8 else 0x00#8
    let nmask : BitVec 8 := BitVec.setWidth 8 (~~~(BitVec.setWidth 32 mask))
    BitVec.setWidth 8
      ((BitVec.setWidth 32 a.toBitVec &&& BitVec.setWidth 32 mask) |||
        (BitVec.setWidth 32 b.toBitVec &&& BitVec.setWidth 32 nmask)) =
      (if eq = true then a else b).toBitVec := by
  have hall : ∀ k : Fin 8, (255#8 : BitVec 8)[k.val] = true := by decide
  cases eq
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : BitVec.setWidth 32 (0x00#8 : BitVec 8) = 0#32 := by decide
    have hff : BitVec.setWidth 32 (BitVec.setWidth 8 (~~~(0#32 : BitVec 32))) = 255#32 := by decide
    rw [h0, hff]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]; intro _; exact hall ⟨k, hk⟩
  · simp only [↓reduceIte]
    have hff : BitVec.setWidth 32 (0xff#8 : BitVec 8) = 255#32 := by decide
    have h0 : BitVec.setWidth 32 (BitVec.setWidth 8 (~~~(255#32 : BitVec 32))) = 0#32 := by decide
    rw [hff, h0]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]; intro _; exact hall ⟨k, hk⟩

private theorem sep_dealloc_ro {ro : RoState} {P : Mem 64 → Prop} {p : BitVec 64} {n : Nat}
    {m : Mem 64} (hm : (P ⋆ region p n) m) (hd : m.inter ro.mem = ∅) :
    ∃ m', (Eq m' ⋆ region p n) m ∧ P m' ∧ m'.inter ro.mem = ∅ := by
  have hs := sep_inter_empty_split hm hd
  rw [sep_iff] at hs
  obtain ⟨m', mr, rfl, hdj, ⟨hP, hd'⟩, ⟨hreg, _⟩⟩ := hs
  exact ⟨m', sep_iff.mpr ⟨m', mr, rfl, hdj, rfl, hreg⟩, hP, hd'⟩

private theorem wpRoInd_decap_scrub_5 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {decPtr krPtr ectPtr fkPtr kdfPtr : BitVec 64} {Rest : Mem 64 → Prop} {m0 : Mem 64}
    (hm0 : (region decPtr 64 ⋆ region krPtr 64 ⋆ region ectPtr 1088 ⋆ region fkPtr 32 ⋆
      region kdfPtr 200 ⋆ Rest) m0) (hd0 : m0.inter ro.mem = ∅)
    (hk : ∀ m', (region decPtr 64 ⋆ region krPtr 64 ⋆ region ectPtr 1088 ⋆ region fkPtr 32 ⋆
      region kdfPtr 200 ⋆ Rest) m' → m'.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (.imm (0 : BitVec 32), ()) } fun p1 =>
        .let_ { sig := [i64, i64], code := .add i64,
                args := (.var decPtr, .var p1.1, ()) } fun a1 =>
          .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
            (Arg.var a1.1, Arg.imm (64 : BitVec 64), ()) fun _ =>
            .let_ { sig := [i32], code := .sext 32 64,
                    args := (.imm (0 : BitVec 32), ()) } fun p2 =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var krPtr, .var p2.1, ()) } fun a2 =>
                .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                  (Arg.var a2.1, Arg.imm (64 : BitVec 64), ()) fun _ =>
                  .let_ { sig := [i32], code := .sext 32 64,
                          args := (.imm (0 : BitVec 32), ()) } fun p3 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var ectPtr, .var p3.1, ()) } fun a3 =>
                      .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                        (Arg.var a3.1, Arg.imm (1088 : BitVec 64), ()) fun _ =>
                        .let_ { sig := [i32], code := .sext 32 64,
                                args := (.imm (0 : BitVec 32), ()) } fun p4 =>
                          .let_ { sig := [i64, i64], code := .add i64,
                                  args := (.var fkPtr, .var p4.1, ()) } fun a4 =>
                            .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                              (Arg.var a4.1, Arg.imm (32 : BitVec 64), ()) fun _ =>
                              .let_ { sig := [i32], code := .sext 32 64,
                                      args := (.imm (0 : BitVec 32), ()) } fun p5 =>
                                .let_ { sig := [i64, i64], code := .mul i64,
                                        args := (.var p5.1, .imm (8 : BitVec 64), ()) } fun m5 =>
                                  .let_ { sig := [i64, i64], code := .add i64,
                                          args := (.var kdfPtr, .var m5.1, ()) } fun a5 =>
                                    .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                                      (Arg.var a5.1, Arg.imm (200 : BitVec 64), ())
                                      fun _ => k) m0 := by
  refine wpRoInd_memzero_u8_arr hZero 64 (by decide)
    (by fperm hm0 : (region decPtr 64 ⋆ (region krPtr 64 ⋆ region ectPtr 1088 ⋆ region fkPtr 32 ⋆
      region kdfPtr 200 ⋆ Rest)) m0) hd0 fun m1 hm1 hd1 => ?_
  refine wpRoInd_memzero_u8_arr hZero 64 (by decide)
    (by fperm hm1 : (region krPtr 64 ⋆ (region decPtr 64 ⋆ region ectPtr 1088 ⋆ region fkPtr 32 ⋆
      region kdfPtr 200 ⋆ Rest)) m1) hd1 fun m2 hm2 hd2 => ?_
  refine wpRoInd_memzero_u8_arr hZero 1088 (by decide)
    (by fperm hm2 : (region ectPtr 1088 ⋆ (region decPtr 64 ⋆ region krPtr 64 ⋆ region fkPtr 32 ⋆
      region kdfPtr 200 ⋆ Rest)) m2) hd2 fun m3 hm3 hd3 => ?_
  refine wpRoInd_memzero_u8_arr hZero 32 (by decide)
    (by fperm hm3 : (region fkPtr 32 ⋆ (region decPtr 64 ⋆ region krPtr 64 ⋆ region ectPtr 1088 ⋆
      region kdfPtr 200 ⋆ Rest)) m3) hd3 fun m4 hm4 hd4 => ?_
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  rw [ptr0_u64]
  refine wpRoInd_memzero_region hZero 200 (by decide)
    (by fperm hm4 : (region kdfPtr 200 ⋆ (region decPtr 64 ⋆ region krPtr 64 ⋆ region ectPtr 1088 ⋆
      region fkPtr 32 ⋆ Rest)) m4) hd4 fun m5 hm5 hd5 => ?_
  exact hk m5 (by fperm hm5) hd5

private theorem wpRoInd_decap_select_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    {outSsPtr krPtr fkPtr : BitVec 64} {kBs fBs ss : List UInt8} {eqB : Bool}
    {Rest : Mem 64 → Prop} {m0 : Mem 64}
    (hkL : kBs.length = 32) (hfL : fBs.length = 32)
    (hssEq : ss = if eqB = true then kBs else fBs)
    (hm0 : (region outSsPtr 32 ⋆ Eq (kBs.At krPtr) ⋆ Eq (fBs.At fkPtr) ⋆ Rest) m0)
    (hd0 : m0.inter ro.mem = ∅)
    (hk : ∀ m', (Eq (ss.At outSsPtr) ⋆ Eq (kBs.At krPtr) ⋆ Eq (fBs.At fkPtr) ⋆ Rest) m' →
      m'.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k m') :
    let mask : BitVec 8 := if eqB = true then 0xff#8 else 0x00#8
    let nmask : BitVec 8 := BitVec.setWidth 8 (~~~(BitVec.setWidth 32 mask))
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.1, .imm (32 : BitVec 64), ()) } fun cmp =>
          .jnz (.var cmp.1)
            (.let_ { sig := [i64, i64], code := .add i64,
                     args := (.var outSsPtr, .var p.1, ()) } fun aOut =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var krPtr, .var p.1, ()) } fun aK =>
            .load i8 (.var aK.1) fun vK =>
            .let_ { sig := [i8], code := .zext 8 32, args := (.var vK, ()) } fun vK32 =>
            .let_ { sig := [i8], code := .zext 8 32, args := (.var mask, ()) } fun m32 =>
            .let_ { sig := [i32, i32], code := .and i32,
                    args := (.var vK32.1, .var m32.1, ()) } fun km =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var fkPtr, .var p.1, ()) } fun aF =>
            .load i8 (.var aF.1) fun vF =>
            .let_ { sig := [i8], code := .zext 8 32, args := (.var vF, ()) } fun vF32 =>
            .let_ { sig := [i8], code := .zext 8 32, args := (.var nmask, ()) } fun nm32 =>
            .let_ { sig := [i32, i32], code := .and i32,
                    args := (.var vF32.1, .var nm32.1, ()) } fun fnm =>
            .let_ { sig := [i32, i32], code := .or i32,
                    args := (.var km.1, .var fnm.1, ()) } fun comb =>
            .let_ { sig := [i32], code := .trunc 32 8, args := (.var comb.1, ()) } fun b8 =>
            .store (t := i8) (.var b8.1) (.var aOut.1)
              (.let_ { sig := [i32], code := .sext 32 64,
                       args := (.imm (1 : BitVec 32), ()) } fun o =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var p.1, .var o.1, ()) } fun n =>
              .jump Js.1 (.var n.1, ())))
            k) .nil)
        (fun Js => .jump Js.1 (.imm (0 : BitVec 64), ()))) m0 := by
  dsimp only
  have hssL : ss.length = 32 := by rw [hssEq]; split <;> assumption
  let SelRest : Mem 64 → Prop := Eq (kBs.At krPtr) ⋆ Eq (fBs.At fkPtr) ⋆ Rest
  let InvSel : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 32 ∧ ml.inter ro.mem = ∅ ∧
    (Eq ((ss.take i.toNat).At outSsPtr) ⋆ region (outSsPtr + i) (32 - i.toNat) ⋆ SelRest) ml
  refine wpRoInd_loop_inv InvSel (fun (i, ()) _ => 32 - i.toNat) (fun JS hJS => ?_)
    (fun JS (i, ()) ml hIS ihS => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJS (0#64, ()) m0 ⟨Nat.zero_le _, hd0, ?_⟩
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, list_At_nil_eq_empty,
      BitVec.add_zero, Nat.sub_zero]
    have hemp : (Eq (∅ : Mem 64)) = emp := funext fun _ => propext (by simp [emp_iff])
    rw [hemp, emp_sep]; dsimp only [SelRest]; fperm hm0
  · rcases hIS with ⟨hile, hdl, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt : i < 32#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hiLt32 : i.toNat < 32 := hiLt
      have hci : BitVec.ult i (32 : BitVec 64) = true := by simp [BitVec.ult, hiLt32]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hci] at hf; cases hf)
      have hldK := load_byte_off_ro ro krPtr kBs 32 i.toNat
        (Eq ((ss.take i.toNat).At outSsPtr) ⋆ region (outSsPtr + i) (32 - i.toNat) ⋆
          Eq (fBs.At fkPtr) ⋆
            Rest) ml hkL hiLt32 (by decide) (by dsimp only [SelRest] at hml; fperm hml)
      have hldF := load_byte_off_ro ro fkPtr fBs 32 i.toNat
        (Eq ((ss.take i.toNat).At outSsPtr) ⋆ region (outSsPtr + i) (32 - i.toNat) ⋆
          Eq (kBs.At krPtr) ⋆
            Rest) ml hfL hiLt32 (by decide) (by dsimp only [SelRest] at hml; fperm hml)
      rw [show BitVec.ofNat 64 i.toNat = i by simp] at hldK hldF
      have hspOut : region (outSsPtr + i) (32 - i.toNat) =
          (region (outSsPtr + i) 1 ⋆ region (outSsPtr + (i + 1#64)) (32 - (i.toNat + 1))) := by
        calc region (outSsPtr + i) (32 - i.toNat)
            = region (outSsPtr + i) (1 + (32 - (i.toNat + 1))) :=
              congrArg (region (outSsPtr + i)) (by omega)
          _ = _ := by rw [region_split (by omega), BitVec.add_assoc]
      rw [hspOut] at hml
      obtain ⟨c0, hml_c⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := outSsPtr + i) (b := 1) h) (by fperm hml))
      let bk := kBs[i.toNat]'(by omega)
      let bf := fBs[i.toNat]'(by omega)
      let bs := ss[i.toNat]'(by omega)
      have hbsEq : bs = if eqB = true then bk else bf := by
        dsimp only [bs, bk, bf]; cases eqB <;> simp [hssEq]
      obtain ⟨hst, hml'⟩ := store_cell (t := i8) bs.toBitVec (by decide) hml_c
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load hldK ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load hldF ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store hst ?_
      dsimp only [Arg.val]; rw [fo_select_byte bk bf eqB, ← hbsEq]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      rw [← byte_At_eq_cell_i8 (outSsPtr + i) bs] at hml'
      have hat := Mem.At_append_sep (ss.take i.toNat) [bs] outSsPtr (by simp [hssL]; omega)
      rw [List.length_take, hssL, Nat.min_eq_left (by omega),
        show BitVec.ofNat 64 i.toNat = i by simp] at hat
      have htk1 : ss.take (i.toNat + 1) = ss.take i.toNat ++ [bs] :=
        List.take_succ_eq_append_getElem (by omega)
      have hmlNext : (Eq ((ss.take (i.toNat + 1)).At outSsPtr) ⋆
          region (outSsPtr + (i + 1#64)) (32 - (i.toNat + 1)) ⋆ SelRest)
          (storeMem ml i8 (outSsPtr + i) bs.toBitVec) := by
        have h1 : ((Eq ((ss.take i.toNat).At outSsPtr) ⋆ Eq ([bs].At (outSsPtr + i))) ⋆
            region (outSsPtr + (i + 1#64)) (32 - (i.toNat + 1)) ⋆ SelRest)
            (storeMem ml i8 (outSsPtr + i) bs.toBitVec) := by fperm hml'
        rw [← hat, ← htk1] at h1; fperm h1
      exact ihS (i + 1#64, ()) _ hdec ⟨hi1Le, storeMem_inter_eq_empty_of_disjoint hdl hst,
        by rw [hi1Eq]; exact hmlNext⟩
    · have hiEq : i.toNat = 32 := bv_eq_of_le_not_lt hile hlt
      have hci : BitVec.ult i (32 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
        (fun _ => ?_)
      rw [hiEq, Nat.sub_self, region_zero, ← hssL, List.take_length] at hml
      exact hk ml (by dsimp only [SelRest] at hml; fperm hml) hdl

/-! ## 2. Main Proof: `bssl_mlkem768_decap_wp` -/

/-- WP soundness proof for `bssl_mlkem768_decap` against `bsslMlkem768DecapSpec`. -/
public theorem bssl_mlkem768_decap_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDecCpa : Γ.Has "mlkem_decrypt_cpa" (mlkemDecryptCpaSpec ro))
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hHash : Γ.Has "bssl_keccak_oneshot" (bsslKeccakOneshotSpec ro))
    (hEncCpa : Γ.Has "mlkem_encrypt_cpa" (mlkemEncryptCpaSpec ro))
    (hKInit : Γ.Has "bssl_keccak_init" bsslKeccakInitSpec)
    (hKAbs : Γ.Has "bssl_keccak_absorb" (bsslKeccakAbsorbSpec ro))
    (hKSqz : Γ.Has "bssl_keccak_squeeze" (bsslKeccakSqueezeSpec ro))
    (hMemeq : Γ.Has "mlkem_ct_memeq_mask" (mlkemCtMemeqMaskSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslMlkem768DecapSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_mlkem768_decap_body xs m Q X := by
  rintro ⟨outSsPtr, ctPtr, ctLen, privPtr, ⟨⟩⟩ m Q X hpre
  unfold bsslMlkem768DecapSpec at hpre
  unfold Func.wpRoInd bssl_mlkem768_decap_body
  dsimp only at hpre ⊢
  by_cases hbad : outSsPtr = 0#64 ∨ ctPtr = 0#64 ∨ privPtr = 0#64 ∨
      ctLen ≠ BitVec.ofNat 64 mlkem768CtBytes
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)] at hpre
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases h1 : outSsPtr = 0#64
    · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
        (fun hf => by dsimp only [Arg.val] at hf; rw [h1] at hf; cases hf)
    · refine mlkem_wp_jnz (fun ht => False.elim (h1 (by
        dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
        (fun _ => ?_)
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      by_cases h2 : ctPtr = 0#64
      · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
          (fun hf => by dsimp only [Arg.val] at hf; rw [h2] at hf; cases hf)
      · refine mlkem_wp_jnz (fun ht => False.elim (h2 (by
          dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
          (fun _ => ?_)
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        by_cases h3 : privPtr = 0#64
        · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
            (fun hf => by dsimp only [Arg.val] at hf; rw [h3] at hf; cases hf)
        · refine mlkem_wp_jnz (fun ht => False.elim (h3 (by
            dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
            (fun _ => ?_)
          refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
            exact hp) ?_
          have h4 : ctLen ≠ 1088#64 := by
            rcases hbad with h | h | h | h <;> first | exact h | contradiction
          refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
            (fun hf => False.elim ((of_decide_eq_false
              (by dsimp only [Arg.val] at hf; exact hf)) h4))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)] at hpre
    have hne1 : outSsPtr ≠ 0#64 := fun h => hbad (Or.inl h)
    have hne2 : ctPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hne3 : privPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hlenEq : ctLen = 1088#64 :=
      Classical.byContradiction fun h => hbad (Or.inr (Or.inr (Or.inr h)))
    rcases hpre with ⟨dk, ct, ss, t, rho, pkHash, mat, s, fo, R,
      hPriv, hctL, hdecRef, hro, hd0, hm0, hQ⟩
    -- Extract MlKemPrivMatchesDk fields and unpack mlkem768DecapsInternal
    rcases hPriv with ⟨hdkL, hsCan, hsEnc, hPubMatch, hpkhDk, hfoDk⟩
    let ekPke := (dk.drop mlkem768DkPkeBytes).take mlkem768EkBytes
    have hdkPkeL : (dk.take mlkem768DkPkeBytes).length = mlkem768DkPkeBytes := by
      rw [List.length_take, hdkL]; rfl
    have hfoL : fo.length = 32 := by rw [hfoDk, List.length_drop, hdkL]; rfl
    have hpkhL : pkHash.length = 32 := by rw [hPubMatch.2.2.2.1]; exact sha3_256_len ekPke
    have hkpkeDecEx : ∃ m', m'.length = 32 ∧
      kpkeDecrypt (dk.take mlkem768DkPkeBytes) ct = some m' := by
      unfold kpkeDecrypt
      simp only [hdkPkeL, hctL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, byteEncode_len 1 _ (by decide), rfl⟩
    obtain ⟨m', hm'L, hkpkeDec⟩ := hkpkeDecEx
    let kr := sha3_512 (m' ++ pkHash)
    have hkrL : kr.length = 64 := sha3_512_len _
    have hkL : (kr.take 32).length = 32 := by rw [List.length_take, hkrL]; rfl
    have hrL : (kr.drop 32).length = 32 := by rw [List.length_drop, hkrL]
    obtain ⟨matA, hexpA, _, _⟩ := (expandMatrixA_iff_expandMatrixABssl rho).2 mat hPubMatch.2.2.2.2
    have hctL' : ct.length = 1088 := hctL
    have hkpkeEncEx : ∃ ct', ct'.length = 1088 ∧ kpkeEncrypt ekPke m' (kr.drop 32) = some ct' := by
      unfold kpkeEncrypt; dsimp only [ekPke]
      simp only [hPubMatch.1, hm'L, hrL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, hPubMatch.2.1]
      rw [← hPubMatch.2.2.1, hexpA]
      refine ⟨_, ?_, rfl⟩
      dsimp only [mlkemDv]
      rw [List.length_append, byteEncode_len 4 _ (by decide)]
      unfold vecByteEncode mlkemDu mlkemK
      rw [show List.range 3 = [0, 1, 2] from rfl]
      simp [byteEncode_len 10 _ (by decide)]
    obtain ⟨ct', hct'L, hkpkeEnc⟩ := hkpkeEncEx
    let kBar := kdfJ (fo ++ ct)
    have hkBarL : kBar.length = 32 := kdfJ_len _
    have hssEq : ss = if (ct == ct') = true then kr.take 32 else kBar := by
      unfold mlkem768DecapsInternal at hdecRef
      simp only [hdkL, hctL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte] at hdecRef
      rw [hkpkeDec] at hdecRef; dsimp only at hdecRef
      rw [← hpkhDk, ← hfoDk] at hdecRef
      change (match kpkeEncrypt ekPke m' (kr.drop 32) with
        | none =>
          some kBar | some ct'' => some (if (ct == ct'') = true then kr.take 32 else kBar)) =
        some ss at hdecRef
      rw [hkpkeEnc] at hdecRef
      exact (Option.some.inj hdecRef).symm
    -- Pass 4 arg checks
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
    refine mlkem_wp_jnz (fun ht => False.elim (hne3 (by
      dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
      (fun _ => ?_)
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    refine mlkem_wp_jnz (fun ht => by
      dsimp only [Arg.val] at ht; rw [hlenEq] at ht; cases ht) (fun _ => ?_)
    -- Stackallocs 1..4: decrypted[64], kr[64], expected_ct[1088], failure_key[32]
    refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun decPtr bsDec _
      hbsDecL hbsDecDisj m_dec hm_dec doneDec hDoneDec => ?_
    obtain ⟨hm_dec0, hd_dec0⟩ := stackalloc_region_disj hbsDecL hd0 hbsDecDisj hm_dec
    refine wpRoInd_zero_slots64 8 (by decide) (by decide) hm_dec0 hd_dec0
      fun m_dec1 hm_dec1 hd_dec1 => ?_
    refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun krPtr bsKr _
      hbsKrL hbsKrDisj m_kr hm_kr doneKr hDoneKr => ?_
    obtain ⟨hm_kr0, hd_kr0⟩ := stackalloc_region_disj hbsKrL hd_dec1 hbsKrDisj hm_kr
    refine wpRoInd_zero_slots64 8 (by decide) (by decide) hm_kr0 hd_kr0
      fun m_kr1 hm_kr1 hd_kr1 => ?_
    refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun ectPtr bsEct _
      hbsEctL hbsEctDisj m_ect hm_ect doneEct hDoneEct => ?_
    obtain ⟨hm_ect0, hd_ect0⟩ := stackalloc_region_disj hbsEctL hd_kr1 hbsEctDisj hm_ect
    refine wpRoInd_zero_mem_loop 1088 (by decide) hm_ect0 hd_ect0 fun m_ect1 hm_ect1 hd_ect1 => ?_
    refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun fkPtr bsFk _
      hbsFkL hbsFkDisj m_fk hm_fk doneFk hDoneFk => ?_
    obtain ⟨hm_fk0, hd_fk0⟩ := stackalloc_region_disj hbsFkL hd_ect1 hbsFkDisj hm_fk
    refine wpRoInd_zero_slots64 4 (by decide) (by decide) hm_fk0 hd_fk0
      fun m0 hm0_fk hd0_fk => ?_
    have hspDec64 : region decPtr 64 = (region decPtr 32 ⋆ region (decPtr + 32#64) 32) := by
      change region decPtr (32 + 32) = _; rw [region_split (by decide)]
    have hm0_all : (region decPtr 32 ⋆ region (decPtr + 32#64) 32 ⋆ region krPtr 64 ⋆
        region ectPtr mlkem768CtBytes ⋆ region fkPtr 32 ⋆ region outSsPtr mlkemSharedSecretBytes ⋆
        Eq (ct.At ctPtr) ⋆ MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ R) m0 := by
      rw [sep_iff] at hm0_fk; obtain ⟨mfk, mect1, rfl, hdj4, hrfk, rfl⟩ := hm0_fk
      rw [sep_iff] at hm_ect1; obtain ⟨mect, mkr1, rfl, hdj3, hrect, rfl⟩ := hm_ect1
      rw [sep_iff] at hm_kr1; obtain ⟨mkr, mdec1, rfl, hdj2, hrkr, rfl⟩ := hm_kr1
      rw [sep_iff] at hm_dec1; obtain ⟨mdec, mm, rfl, hdj1, hrdec, rfl⟩ := hm_dec1
      rw [hspDec64] at hrdec
      have h1 := sep_iff.mpr ⟨mdec, m, rfl, hdj1, hrdec, hm0⟩
      have h2 := sep_iff.mpr ⟨mkr, mdec.union m, rfl, hdj2, hrkr, h1⟩
      have h3 := sep_iff.mpr ⟨mect, mkr.union (mdec.union m), rfl, hdj3, hrect, h2⟩
      have h4 := sep_iff.mpr ⟨mfk, mect.union (mkr.union (mdec.union m)), rfl, hdj4, hrfk, h3⟩
      dsimp only [mlkem768CtBytes]; fperm h4
    -- Step 1: mlkem_decrypt_cpa(&decrypted[0], priv, ct)
    repeat (refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
    have hPrivAll : MlKemPrivMatchesDk dk t rho pkHash mat s fo :=
      ⟨hdkL, hsCan, hsEnc, hPubMatch, hpkhDk, hfoDk⟩
    refine wpRoInd_call_m hDecCpa ⟨dk, ct, m', t, rho, pkHash, mat, s, fo,
      region (decPtr + 32#64) 32 ⋆ region krPtr 64 ⋆ region ectPtr mlkem768CtBytes ⋆
        region fkPtr 32 ⋆ region outSsPtr mlkemSharedSecretBytes ⋆ R,
      hPrivAll, hctL, hkpkeDec, hro, hd0_fk,
      by dsimp only [Arg.val]; rw [ptr0_u8]; fperm hm0_all, fun m1 hm1 hd1 => ?_⟩
    dsimp only [Arg.val] at hm1; rw [ptr0_u8] at hm1
    -- Step 2: bssl_memcpy_u8(&decrypted[32], &priv->pub.public_key_hash[0], 32)
    repeat (refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
    have hpkhOff : privPtr + (1568 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
        privPtr + 1568#64 := by
      have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
      rw [h0, BitVec.add_zero]; rfl
    let RestC1 : Mem 64 → Prop :=
      Eq (m'.At decPtr) ⋆ MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ Eq (ct.At ctPtr) ⋆
      region krPtr 64 ⋆ region ectPtr mlkem768CtBytes ⋆ region fkPtr 32 ⋆
      region outSsPtr mlkemSharedSecretBytes ⋆ R
    have hm1_c1 : (region (decPtr + 32#64) 32 ⋆ RestC1) m1 := by dsimp only [RestC1]; fperm hm1
    refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨pkHash,
      fun mf => RestC1 mf ∧ mf.inter ro.mem = ∅,
      by simpa using hpkhL,
      by dsimp only [vals, Arg.val]; rw [ptr32_u8]
         exact sep_mono (fun _ h => h.1) (sep_inter_empty_split hm1_c1 hd1),
      Or.inl fun mr hmr => ⟨Eq (m'.At decPtr) ⋆ VecMem privPtr t ⋆ Eq (rho.At (privPtr + 1536#64)) ⋆
        MatMem (privPtr + 1600#64) mat ⋆ VecMem (privPtr + 6208#64) s ⋆
        Eq (fo.At (privPtr + 7744#64)) ⋆ Eq (ct.At ctPtr) ⋆ region krPtr 64 ⋆
        region ectPtr mlkem768CtBytes ⋆ region fkPtr 32 ⋆ region outSsPtr mlkemSharedSecretBytes ⋆
          R,
        by dsimp only [RestC1, MlKemPrivMem, MlKemPubMem] at hmr; rw [hpkhOff]; fperm hmr.1⟩,
      fun m2 hm2 => ?_⟩))
    dsimp only [vals, Arg.val] at hm2; rw [ptr32_u8] at hm2
    obtain ⟨hm2_p, hd2⟩ := mlkem_region_update_inter hm1_c1 hd1
      (fun _ (h : Eq (pkHash.At (decPtr + 32#64)) _) => ⟨_, hpkhL, h.symm⟩) hm2
    -- Combine decBs = m' ++ pkHash at decPtr
    let decBs := m' ++ pkHash
    have hdecBsL : decBs.length = 64 := by simp [decBs, hm'L, hpkhL]
    have hdecAt := Mem.At_append_sep m' pkHash decPtr (by rw [hm'L, hpkhL]; decide)
    rw [hm'L] at hdecAt
    have hm2_in : (region krPtr 64 ⋆ (Eq (decBs.At decPtr) ⋆
        MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ Eq (ct.At ctPtr) ⋆
        region ectPtr mlkem768CtBytes ⋆ region fkPtr 32 ⋆
        region outSsPtr mlkemSharedSecretBytes ⋆ R)) m2 := by
      have h1 : ((Eq (m'.At decPtr) ⋆ Eq (pkHash.At (decPtr + 32#64))) ⋆ region krPtr 64 ⋆
          MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ Eq (ct.At ctPtr) ⋆
          region ectPtr mlkem768CtBytes ⋆ region fkPtr 32 ⋆
          region outSsPtr mlkemSharedSecretBytes ⋆ R) m2 := by
        dsimp only [RestC1] at hm2_p; fperm hm2_p
      rw [← hdecAt] at h1; fperm h1
    -- Step 3: bssl_keccak_oneshot(&kr[0], 64, &decrypted[0], 64, SHA3_512 = 2)
    repeat (refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
    refine wpRoInd_call_m hHash ?_
    dsimp only [bsslKeccakOneshotSpec, vals, Arg.val]
    have hcfg2 : ¬ (¬ keccakConfigValid (2 : BitVec 32).toNat = true ∨
        (keccakReqOutLen (2 : BitVec 32).toNat ≠ 0 ∧
          (64 : BitVec 64).toNat ≠ keccakReqOutLen (2 : BitVec 32).toNat)) := by decide
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcfg2)]
    refine ⟨decBs, Eq (decBs.At decPtr) ⋆ MlKemPrivMem privPtr t rho pkHash mat s fo ⋆
        Eq (ct.At ctPtr) ⋆ region ectPtr mlkem768CtBytes ⋆ region fkPtr 32 ⋆
        region outSsPtr mlkemSharedSecretBytes ⋆ R,
      hro.2, hd2, by simpa using hdecBsL, by rw [ptr0_u8]; exact hm2_in,
      Or.inr (Or.inl fun mr hmr => ⟨MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ Eq (ct.At ctPtr) ⋆
        region ectPtr mlkem768CtBytes ⋆ region fkPtr 32 ⋆ region outSsPtr mlkemSharedSecretBytes ⋆
          R,
        by rw [ptr0_u8]; fperm hmr⟩),
      fun m3 hm3 hd3 => ?_⟩
    rw [ptr0_u8] at hm3
    have hkrEq : keccakSponge (keccakRateBytes (2 : BitVec 32).toNat)
        (keccakDomainSep (2 : BitVec 32).toNat) (64 : BitVec 64).toNat decBs = kr := rfl
    rw [hkrEq] at hm3
    -- Split kr = k' || r' and decBs = m' || pkHash for mlkem_encrypt_cpa
    have hkrSp : kr = kr.take 32 ++ kr.drop 32 := (List.take_append_drop 32 kr).symm
    have hkrAt := Mem.At_append_sep (kr.take 32) (kr.drop 32) krPtr (by rw [hkL, hrL]; decide)
    rw [hkL, ← hkrSp] at hkrAt
    rw [hkrAt, hdecAt] at hm3
    -- Step 4: mlkem_encrypt_cpa(&expected_ct[0], &priv->pub, &decrypted[0], &kr[32])
    repeat (refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
    let EncFrame : Mem 64 → Prop :=
      Eq (m'.At decPtr) ⋆ Eq (pkHash.At (decPtr + 32#64)) ⋆
      Eq ((kr.take 32).At krPtr) ⋆ Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆
      VecMem (privPtr + 6208#64) s ⋆ Eq (fo.At (privPtr + 7744#64)) ⋆ Eq (ct.At ctPtr) ⋆
      region fkPtr 32 ⋆ region outSsPtr mlkemSharedSecretBytes ⋆ R
    refine wpRoInd_call_m hEncCpa ⟨ekPke, m', kr.drop 32, ct', t, rho, pkHash, mat, EncFrame,
      hPubMatch, hm'L, hrL, hkpkeEnc, hro, hd3,
      by dsimp only [Arg.val, EncFrame, MlKemPrivMem] at hm3 ⊢; rw [ptr0_u8]; fperm hm3,
      fun mr hmr => ⟨Eq (pkHash.At (decPtr + 32#64)) ⋆ Eq ((kr.take 32).At krPtr) ⋆
        Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆ VecMem (privPtr + 6208#64) s ⋆
        Eq (fo.At (privPtr + 7744#64)) ⋆ Eq (ct.At ctPtr) ⋆ region fkPtr 32 ⋆
        region outSsPtr mlkemSharedSecretBytes ⋆ R,
        by dsimp only [Arg.val, EncFrame] at hmr ⊢; rw [ptr0_u8]; fperm hmr⟩,
      fun mr hmr => ⟨Eq (m'.At decPtr) ⋆ Eq (pkHash.At (decPtr + 32#64)) ⋆
        Eq ((kr.take 32).At krPtr) ⋆ VecMem (privPtr + 6208#64) s ⋆
        Eq (fo.At (privPtr + 7744#64)) ⋆ Eq (ct.At ctPtr) ⋆ region fkPtr 32 ⋆
        region outSsPtr mlkemSharedSecretBytes ⋆ R,
        by dsimp only [Arg.val, EncFrame] at hmr ⊢; rw [ptr32_u8]; fperm hmr⟩,
      fun m4 hm4 hd4 => ?_⟩
    dsimp only [Arg.val] at hm4; rw [ptr0_u8] at hm4
    -- Stackalloc 5: BSSL_KECCAK_CTX kdf_ctx (240 B = 30 * 8 zero-init)
    refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun kdfPtr bsKdf _
      hbsKdfL hbsKdfDisj m_kdf hm_kdf doneKdf hDoneKdf => ?_
    obtain ⟨hm_kdf0, hd_kdf0⟩ := stackalloc_region_disj hbsKdfL hd4 hbsKdfDisj hm_kdf
    refine wpRoInd_zero_slots64 30 (by decide) (by decide) hm_kdf0 hd_kdf0
      fun m5 hm5_k hd5 => ?_
    let KdfFrame : Mem 64 → Prop :=
      Eq (ct'.At ectPtr) ⋆ MlKemPubMem privPtr t rho pkHash mat ⋆ EncFrame
    have hm5_k0 : (region kdfPtr bsslKeccakCtxBytes ⋆ KdfFrame) m5 := by
      rw [sep_iff] at hm5_k; obtain ⟨mk, m4', rfl, hdj, hrk, rfl⟩ := hm5_k
      exact sep_iff.mpr ⟨mk, m4, rfl, hdj, hrk, by dsimp only [KdfFrame]; fperm hm4⟩
    -- Step 5: bssl_keccak_init(&kdf_ctx, BSSL_KECCAK_SHAKE256 = 4)
    refine wpRoInd_call_m hKInit ?_
    dsimp only [bsslKeccakInitSpec, vals, Arg.val]
    have hcfg4 : ¬ ¬ keccakConfigValid (4 : BitVec 32).toNat = true := by decide
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcfg4)]
    refine ⟨fun mf => KdfFrame mf ∧ mf.inter ro.mem = ∅,
      sep_mono (fun _ h => h.1) (sep_inter_empty_split hm5_k0 hd5), fun m6 hm6 => ?_⟩
    obtain ⟨hm6_p, hd6⟩ := mlkem_region_update_inter hm5_k0 hd5
      (fun mx h => by
        have h1 : (BsslKeccakAbsorbCtxMem (4 : BitVec 32).toNat [] kdfPtr ⋆ emp) mx := by
          rw [sep_emp]; exact h
        have hr := keccak_ctx_raw_to_region240 kdfPtr _ _ _ _ _ _ _
          (keccakStreamAbsorbState_length _ _) h1
        rwa [sep_emp] at hr) hm6
    -- Step 6: bssl_keccak_absorb(&kdf_ctx, &priv->fo_failure_secret[0], 32)
    repeat (refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
    have hfoOff : privPtr + (7744 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
        privPtr + 7744#64 := by
      have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
      rw [h0, BitVec.add_zero]; rfl
    refine wpRoInd_call_m hKAbs ⟨4, [], fo, KdfFrame, by decide, hro.2, hd6,
      by simpa using hfoL, hm6_p,
      Or.inr (Or.inl fun mr hmr => ⟨Eq (ct'.At ectPtr) ⋆ MlKemPubMem privPtr t rho pkHash mat ⋆
        Eq (m'.At decPtr) ⋆ Eq (pkHash.At (decPtr + 32#64)) ⋆ Eq ((kr.take 32).At krPtr) ⋆
        Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆ VecMem (privPtr + 6208#64) s ⋆ Eq (ct.At ctPtr) ⋆
        region fkPtr 32 ⋆ region outSsPtr mlkemSharedSecretBytes ⋆ R,
        by dsimp only [Arg.val, KdfFrame, EncFrame] at hmr ⊢; rw [hfoOff]; fperm hmr⟩),
      fun m7 hm7 hd7 => ?_⟩
    rw [List.nil_append] at hm7
    -- Step 7: bssl_keccak_absorb(&kdf_ctx, ct, 1088)
    refine wpRoInd_call_m hKAbs ⟨4, fo, ct, KdfFrame, by decide, hro.2, hd7,
      by simpa using hctL', hm7,
      Or.inr (Or.inl fun mr hmr => ⟨Eq (ct'.At ectPtr) ⋆ MlKemPubMem privPtr t rho pkHash mat ⋆
        Eq (m'.At decPtr) ⋆ Eq (pkHash.At (decPtr + 32#64)) ⋆ Eq ((kr.take 32).At krPtr) ⋆
        Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆ VecMem (privPtr + 6208#64) s ⋆
        Eq (fo.At (privPtr + 7744#64)) ⋆ region fkPtr 32 ⋆
        region outSsPtr mlkemSharedSecretBytes ⋆ R,
        by dsimp only [KdfFrame, EncFrame] at hmr; fperm hmr⟩),
      fun m8 hm8 hd8 => ?_⟩
    -- Step 8: bssl_keccak_squeeze(&kdf_ctx, &failure_key[0], 32)
    repeat (refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
    let SqzFrame : Mem 64 → Prop :=
      Eq (ct'.At ectPtr) ⋆ MlKemPubMem privPtr t rho pkHash mat ⋆
      Eq (m'.At decPtr) ⋆ Eq (pkHash.At (decPtr + 32#64)) ⋆ Eq ((kr.take 32).At krPtr) ⋆
      Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆ VecMem (privPtr + 6208#64) s ⋆
      Eq (fo.At (privPtr + 7744#64)) ⋆ Eq (ct.At ctPtr) ⋆
      region outSsPtr mlkemSharedSecretBytes ⋆ R
    refine wpRoInd_call_m hKSqz (Or.inl ⟨4, fo ++ ct, SqzFrame, by decide, hro.2, hd8, Or.inl rfl,
      by dsimp only [Arg.val, KdfFrame, EncFrame, SqzFrame] at hm8 ⊢; rw [ptr0_u8]; fperm hm8,
      fun m9 hm9 hd9 => ?_⟩)
    dsimp only [Arg.val] at hm9; rw [ptr0_u8] at hm9
    have hkBarEq : keccakSqueezeStream 4 (fo ++ ct) (32 : BitVec 64).toNat = kBar := by
      exact keccakSqueezeStream_eq_keccakSponge (cfg := 4) (by decide) (fo ++ ct) 32
    rw [hkBarEq] at hm9
    -- Step 9: u8 mask = mlkem_ct_memeq_mask(ct, &expected_ct[0], 1088)
    repeat (refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
    have hctR : BytesReadable ro m9 ctPtr ct := Or.inl ⟨Eq (kBar.At fkPtr) ⋆
      BsslKeccakSqueezeCtxMem 4 (fo ++ ct) (32 : BitVec 64).toNat kdfPtr ⋆
      Eq (ct'.At ectPtr) ⋆ MlKemPubMem privPtr t rho pkHash mat ⋆
      Eq (m'.At decPtr) ⋆ Eq (pkHash.At (decPtr + 32#64)) ⋆ Eq ((kr.take 32).At krPtr) ⋆
      Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆ VecMem (privPtr + 6208#64) s ⋆
      Eq (fo.At (privPtr + 7744#64)) ⋆ region outSsPtr mlkemSharedSecretBytes ⋆ R,
      by dsimp only [SqzFrame] at hm9; fperm hm9⟩
    have hectR : BytesReadable ro m9 ectPtr ct' := Or.inl ⟨Eq (kBar.At fkPtr) ⋆
      BsslKeccakSqueezeCtxMem 4 (fo ++ ct) (32 : BitVec 64).toNat kdfPtr ⋆
      MlKemPubMem privPtr t rho pkHash mat ⋆ Eq (m'.At decPtr) ⋆ Eq (pkHash.At (decPtr + 32#64)) ⋆
      Eq ((kr.take 32).At krPtr) ⋆ Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆
      VecMem (privPtr + 6208#64) s ⋆ Eq (fo.At (privPtr + 7744#64)) ⋆ Eq (ct.At ctPtr) ⋆
      region outSsPtr mlkemSharedSecretBytes ⋆ R,
      by dsimp only [SqzFrame] at hm9; fperm hm9⟩
    refine wpRoInd_call_m hMemeq ⟨ct, ct', by simpa using hctL', by simpa using hct'L,
      hctR, by dsimp only [Arg.val]; rw [ptr0_u8]; exact hectR, ?_⟩
    -- Step 10: u8 nmask = ~mask; for i = 0..32: out_ss[i] = (kr[i] & mask) | (failure_key[i] &
    -- nmask)
    repeat (refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
      exact hp) ?_)
    have hmaskEq : (if ct = ct' then 0xff#8 else 0x00#8) =
        (if (ct == ct') = true then 0xff#8 else 0x00#8) := by
      by_cases h : ct = ct' <;> simp [h]
    dsimp only [Arg.val]
    rw [hmaskEq]
    let SelExtra : Mem 64 → Prop :=
      BsslKeccakSqueezeCtxMem 4 (fo ++ ct) (32 : BitVec 64).toNat kdfPtr ⋆
      Eq (ct'.At ectPtr) ⋆ MlKemPubMem privPtr t rho pkHash mat ⋆
      Eq (m'.At decPtr) ⋆ Eq (pkHash.At (decPtr + 32#64)) ⋆
      Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆ VecMem (privPtr + 6208#64) s ⋆
      Eq (fo.At (privPtr + 7744#64)) ⋆ Eq (ct.At ctPtr) ⋆ R
    refine wpRoInd_decap_select_loop (Rest := SelExtra) hkL hkBarL hssEq
      (by dsimp only [SqzFrame, SelExtra, mlkemSharedSecretBytes] at hm9 ⊢; fperm hm9) hd9
      fun ml hml hdl => ?_
    -- Step 11: 5× bssl_memzero_u8 + kdf_ctx reclaim + 5× hDone
    let FinalOut : Mem 64 → Prop :=
      Eq (ss.At outSsPtr) ⋆ Eq (ct.At ctPtr) ⋆ MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ R
    let KdfMeta : Mem 64 → Prop :=
      cell (t := i32) (kdfPtr + 200#64) (BitVec.ofNat 32 4) ⋆
      cell (t := i32) (kdfPtr + 204#64) 1#32 ⋆
      cell64 (kdfPtr + 208#64) (BitVec.ofNat 64 (keccakReqOutLen 4)) ⋆
      cell64 (kdfPtr + 216#64) (BitVec.ofNat 64 (keccakRateBytes 4)) ⋆
      cell64 (kdfPtr + 224#64) (BitVec.ofNat 64 ((fo ++ ct).length % keccakRateBytes 4)) ⋆
      cell64 (kdfPtr + 232#64) (BitVec.ofNat 64 (keccakSqueezeOff (keccakRateBytes 4) 32))
    have hml_regs : (region decPtr 64 ⋆ region krPtr 64 ⋆ region ectPtr 1088 ⋆ region fkPtr 32 ⋆
        region kdfPtr 200 ⋆ (KdfMeta ⋆ FinalOut)) ml := by
      have hstL : (keccakIterF1600 (keccakSqueezePerms (keccakRateBytes 4) 32)
          (keccakFinalizeState 4 (fo ++ ct))).length = 25 :=
        keccakIterF1600_length _ _ (keccakFinalizeState_length _ _)
      have h1 : ((Eq (m'.At decPtr) ⋆ Eq (pkHash.At (decPtr + 32#64))) ⋆
          (Eq ((kr.take 32).At krPtr) ⋆ Eq ((kr.drop 32).At (krPtr + 32#64))) ⋆
          Eq (ct'.At ectPtr) ⋆ Eq (kBar.At fkPtr) ⋆
          array64 kdfPtr (keccakIterF1600 (keccakSqueezePerms (keccakRateBytes 4) 32)
            (keccakFinalizeState 4 (fo ++ ct))) ⋆
          KdfMeta ⋆ FinalOut) ml := by
        dsimp only [SelExtra, BsslKeccakSqueezeCtxMem, BsslKeccakCtxRawMem, KdfMeta, FinalOut,
          MlKemPrivMem] at hml ⊢
        fperm hml
      rw [← hdecAt, ← hkrAt] at h1
      have ha := sep_mono (fun _ (h : Eq (decBs.At decPtr) _) =>
        show region decPtr 64 _ from ⟨decBs, hdecBsL, h.symm⟩) (by fperm h1)
      have hb := sep_mono (fun _ (h : Eq (kr.At krPtr) _) =>
        show region krPtr 64 _ from ⟨kr, hkrL, h.symm⟩) (by fperm ha)
      have hc := sep_mono (fun _ (h : Eq (ct'.At ectPtr) _) =>
        show region ectPtr 1088 _ from ⟨ct', hct'L, h.symm⟩) (by fperm hb)
      have hd := sep_mono (fun _ (h : Eq (kBar.At fkPtr) _) =>
        show region fkPtr 32 _ from ⟨kBar, hkBarL, h.symm⟩) (by fperm hc)
      have he := sep_mono (fun _ (h : array64 kdfPtr (keccakIterF1600
          (keccakSqueezePerms (keccakRateBytes 4) 32) (keccakFinalizeState 4 (fo ++ ct))) _) => by
        have hr := array64_to_region (by rw [hstL]; decide) h; rwa [hstL] at hr) (by fperm hd)
      fperm he
    refine wpRoInd_decap_scrub_5 hZero hml_regs hdl fun m14 hm14_r hd14 => ?_
    have hm14_kdf240 : (FinalOut ⋆ region decPtr 64 ⋆ region krPtr 64 ⋆ region ectPtr 1088 ⋆
        region fkPtr 32 ⋆ region kdfPtr 240) m14 := by
      have h1 : (region kdfPtr 200 ⋆ (KdfMeta ⋆ FinalOut ⋆ region decPtr 64 ⋆ region krPtr 64 ⋆
          region ectPtr 1088 ⋆ region fkPtr 32)) m14 := by fperm hm14_r
      obtain ⟨st25, h2'⟩ :=
        sep_ex_l.mp (sep_mono (fun _ h => region_to_array64_len 25 (by decide) h) h1)
      obtain ⟨hst25L, h2⟩ := sep_pure_l.mp h2'
      have h3 := keccak_ctx_raw_to_region240 kdfPtr st25 _ _ _ _ _ _ hst25L
        (by dsimp only [BsslKeccakCtxRawMem, KdfMeta] at h2 ⊢; fperm h2)
      dsimp only [bsslKeccakCtxBytes] at h3; fperm h3
    dsimp only [wpRoInd, vals, Arg.val]
    obtain ⟨m_noKdf, heKdf, hm_noKdf, hd_noKdf⟩ := sep_dealloc_ro
      (P := FinalOut ⋆ region decPtr 64 ⋆ region krPtr 64 ⋆ region ectPtr 1088 ⋆ region fkPtr 32)
      (by fperm hm14_kdf240) hd14
    refine hDoneKdf (1#32, ()) m14 ⟨m_noKdf, heKdf, ?_⟩
    obtain ⟨m_noFk, heFk, hm_noFk, hd_noFk⟩ := sep_dealloc_ro
      (P := FinalOut ⋆ region decPtr 64 ⋆ region krPtr 64 ⋆ region ectPtr 1088)
      (by fperm hm_noKdf) hd_noKdf
    refine hDoneFk (1#32, ()) m_noKdf ⟨m_noFk, heFk, ?_⟩
    obtain ⟨m_noEct, heEct, hm_noEct, hd_noEct⟩ := sep_dealloc_ro
      (P := FinalOut ⋆ region decPtr 64 ⋆ region krPtr 64) (by fperm hm_noFk) hd_noFk
    refine hDoneEct (1#32, ()) m_noFk ⟨m_noEct, heEct, ?_⟩
    obtain ⟨m_noKr, heKr, hm_noKr, hd_noKr⟩ := sep_dealloc_ro
      (P := FinalOut ⋆ region decPtr 64) (by fperm hm_noEct) hd_noEct
    refine hDoneKr (1#32, ()) m_noEct ⟨m_noKr, heKr, ?_⟩
    obtain ⟨m_out, heDec, hm_out, hd_out⟩ := sep_dealloc_ro
      (P := FinalOut) (by fperm hm_noKr) hd_noKr
    refine hDoneDec (1#32, ()) m_noKr ⟨m_out, heDec, ?_⟩
    exact hQ m_out hm_out hd_out

#assert_std3 bssl_mlkem768_decap_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
