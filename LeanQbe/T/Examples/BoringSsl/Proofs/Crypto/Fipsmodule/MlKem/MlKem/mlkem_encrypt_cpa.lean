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
# Kissat-Style Proof: `mlkem_encrypt_cpa`

Proves `mlkem_encrypt_cpa_wp` (`<= std3`, `0` `public section`, `framecalc.check true`) matching
`mlkemEncryptCpaSpec` (FIPS 203 Alg. 14 `K-PKE.Encrypt` with all `5` stack temporaries scrubbed).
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

/-! ## 1. Pure Frame-Readability, Bounds, & In-Place Map Loop Helpers -/

private theorem eq_mem_split_readable {mr : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (hread : MlKemRamReadable mr p bs) :
    ∃ m_rest, Eq mr = (Eq (bs.At p) ⋆ Eq m_rest) := by
  obtain ⟨R', h'⟩ := hread
  rw [sep_iff] at h'
  obtain ⟨_, m_rest, hEq, hdj, rfl, _⟩ := h'
  refine ⟨m_rest, funext fun mx => propext ⟨fun h => ?_, fun h => ?_⟩⟩
  · subst h; exact sep_iff.mpr ⟨bs.At p, m_rest, hEq, hdj, rfl, rfl⟩
  · rw [sep_iff] at h; obtain ⟨_, _, rfl, _, rfl, rfl⟩ := h; exact hEq.symm

private theorem flatten_const_len {α : Type _} (w : Nat) :
    ∀ (l : List (List α)), (∀ xs ∈ l, xs.length = w) → l.flatten.length = w * l.length
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
      flatten_const_len w xs (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons,
      Nat.mul_succ, Nat.add_comm]

private theorem byteEncode_len (d : Nat) (f : Poly) (_hd : (256 * d) % 8 = 0) :
    (byteEncode d f).length = 32 * d := by
  unfold byteEncode bitsToBytes
  rw [List.length_map, List.length_range,
    flatten_const_len d _ (fun xs hxs => by
      simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp),
    List.length_map, List.length_range]
  have hn : mlkemN = 256 := rfl; rw [hn]; omega

private theorem byteDecode_bound (d : Nat) (hd : d = 1 ∨ d = 4 ∨ d = 10) (bs : List UInt8) :
    polyBound (2 ^ d) (byteDecode d bs) := by
  refine ⟨by simp [byteDecode], fun i hi => ?_⟩
  unfold byteDecode
  have hne : (d == 12) = false := by rcases hd with rfl | rfl | rfl <;> rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ (Nat.two_pow_pos d)

private theorem vecByteDecode12Checked_canonical {bs : List UInt8} {t : PolyVec}
    (h : vecByteDecode12Checked bs = some t) : vecCanonical t := by
  have h1 : ∀ {b : List UInt8} {f : Poly}, byteDecode12Checked b = some f → polyCanonical f := by
    intro b f hf
    unfold byteDecode12Checked at hf
    split at hf; · cases hf
    dsimp only at hf; split at hf
    · rename_i hall; cases hf
      refine ⟨by simp, fun idx hidx => ?_⟩
      rw [List.all_eq_true] at hall
      let raw := (List.range mlkemN).map (fun i =>
        (List.range 12).foldl (fun acc j =>
          acc + (bytesToBits b).getD (12 * i + j) 0 * 2 ^ j) 0)
      have hrawL : raw.length = mlkemN := by simp [raw]
      have hmem := hall (raw[idx]'(by rw [hrawL]; exact hidx)) (List.getElem_mem _)
      simp only [decide_eq_true_eq] at hmem
      have hget : raw.getD idx 0 = raw[idx]'(by rw [hrawL]; exact hidx) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hrawL]; exact hidx)]; rfl
      rw [← hget] at hmem; exact hmem
    · cases hf
  unfold vecByteDecode12Checked at h
  split at h; · cases h
  dsimp only at h
  cases h0 : byteDecode12Checked (bs.take 384) <;> simp [h0] at h
  cases h1' : byteDecode12Checked ((bs.drop 384).take 384) <;> simp [h1'] at h
  cases h2 : byteDecode12Checked ((bs.drop 768).take 384) <;> simp [h2] at h
  subst h
  refine ⟨rfl, fun r hr => ?_⟩
  have hk : mlkemK = 3 := rfl
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl
  · exact h1 h0
  · exact h1 h1'
  · exact h1 h2

private theorem region_ct_split (p : BitVec 64) :
    region p mlkem768CtBytes =
      (region p 320 ⋆ region (p + 320#64) 320 ⋆ region (p + 640#64) 320 ⋆
        region (p + 960#64) 128) := by
  dsimp only [mlkem768CtBytes]
  rw [show (1088 : Nat) = 320 + (320 + (320 + 128)) from rfl,
    region_split (by decide), region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, show (320#64 : BitVec 64) + 320#64 = 640#64 from rfl,
    show (640#64 : BitVec 64) + 320#64 = 960#64 from rfl, sep_assoc]

private def mapPrefix (orig target : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i => if i < k then target.getD i 0 else orig.getD i 0

private theorem mapPrefix_zero (orig target : Poly) (hl : orig.length = mlkemN) :
    mapPrefix orig target 0 = orig := by
  unfold mapPrefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem mapPrefix_full (orig target : Poly) (hl : target.length = mlkemN) :
    mapPrefix orig target mlkemN = target := by
  unfold mapPrefix; apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    have hi : i < mlkemN := by simp at h1; exact h1
    simp only [List.getElem_map, List.getElem_range, hi, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem mapPrefix_step (orig target : Poly) (k : Nat) (hk : k < mlkemN) :
    (mapPrefix orig target k).set k (target.getD k 0) = mapPrefix orig target (k + 1) := by
  unfold mapPrefix; apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < mlkemN := by simp at h1; exact h1
    by_cases hik : i = k
    · subst hik; rw [List.getElem_set_self]; simp [show i < i + 1 by omega]
    · rw [List.getElem_set_ne (Ne.symm hik)]; simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega]
      · simp [hlt, show ¬ (i < k + 1) by omega]

private def scalarMapLoopExpr {rs : List Ty} (fnName : Sym) (slotPtr : BitVec 64)
    (dBv : BitVec 32) (k : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i64]])
    (fun Js => .cons (fun p =>
      .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
              args := (.var p.1, .imm (256 : BitVec 64), ()) } fun c =>
      .jnz (.var c.1)
        (.let_ { sig := [i64, i64], code := .mul i64,
                 args := (.var p.1, .imm (2 : BitVec 64), ()) } fun off =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var slotPtr, .var off.1, ()) } fun a =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.var p.1, .imm (2 : BitVec 64), ()) } fun off2 =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var slotPtr, .var off2.1, ()) } fun a2 =>
                .load i16 (.var a2.1) fun v =>
                  .call (as := [i16, i32]) (bs := [i16]) fnName
                    (Arg.var v, Arg.imm dBv, ()) fun r =>
                    .store (t := i16) (.var r.1) (.var a.1)
                      (.let_ { sig := [i32], code := .sext 32 64,
                               args := (.imm (1 : BitVec 32), ()) } fun one =>
                        .let_ { sig := [i64, i64], code := .add i64,
                                args := (.var p.1, .var one.1, ()) } fun n =>
                          .jump Js.1 (.var n.1, ())))
        k) .nil)
    (fun Js => .jump Js.1 (.imm (0 : BitVec 64), ()))

private theorem wpRoInd_scalar_map_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    {fnName : Sym} {S : Spec [i16, i32] [i16]} (hFn : Γ.Has fnName S)
    {slotPtr : BitVec 64} {dBv : BitVec 32} {f : Poly} {g : Nat → Nat}
    {Rest : Mem 64 → Prop} {m0 : Mem 64}
    (hfL : f.length = mlkemN)
    (hcall : ∀ (x : BitVec 16) (i : Nat) (ml : Mem 64) (Q' : Post [i16]) (X' : XPost),
      i < mlkemN → x = BitVec.ofNat 16 (f.getD i 0) →
      Q' (BitVec.ofNat 16 (g (f.getD i 0)), ()) ml → S (x, dBv, ()) ml Q' X')
    (hm0 : (ScalarMem slotPtr f ⋆ Rest) m0) (hd0 : m0.inter ro.mem = ∅)
    (hk : ∀ m', (ScalarMem slotPtr (f.map g) ⋆ Rest) m' → m'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (scalarMapLoopExpr fnName slotPtr dBv k) m0 := by
  let target := f.map g
  have htargetL : target.length = mlkemN := by simp [target, hfL]
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧ ml.inter ro.mem = ∅ ∧
    (ScalarMem slotPtr (mapPrefix f target i.toNat) ⋆ Rest) ml
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m0 ⟨Nat.zero_le _, hd0, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, mapPrefix_zero f target hfL]; exact hm0⟩
  · rcases hI with ⟨hile, hdl, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt : i < 256#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hiLt256 : i.toNat < 256 := hiLt
      have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt256]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hm2 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64), Nat.mul_comm]
      have hcurL : (mapPrefix f target i.toNat).length = mlkemN := by simp [mapPrefix]
      have hcurGet : (mapPrefix f target i.toNat).getD i.toNat 0 = f.getD i.toNat 0 := by
        unfold mapPrefix
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by exact hiLt256 : i.toNat < mlkemN), Option.map_some,
          Option.getD_some, Nat.lt_irrefl, ↓reduceIte]
      have htargetGet : target.getD i.toNat 0 = g (f.getD i.toNat 0) := by
        dsimp only [target]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [hfL]; exact hiLt256), Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hfL]; exact hiLt256),
          Option.getD_some]
      have hld := load_scalar_at ro i.toNat (by rw [hcurL]; exact hiLt256) hml
      rw [hcurGet] at hld
      obtain ⟨hst, hml'⟩ := store_scalar_at (f := mapPrefix f target i.toNat) i.toNat
        (target.getD i.toNat 0) (by rw [hcurL]; exact hiLt256) hml
      rw [mapPrefix_step f target i.toNat hiLt256] at hml'
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2]; exact hld) ?_
      refine wpRoInd_call_m hFn (hcall _ i.toNat ml _ X hiLt256 rfl ?_)
      rw [← htargetGet]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2]; exact hst) ?_
      dsimp only [Arg.val]; rw [hm2]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      exact ih (i + 1#64, ()) _ hdec
        ⟨hi1Le, storeMem_inter_eq_empty_of_disjoint hdl hst, by rw [hi1Eq]; exact hml'⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, mapPrefix_full f target htargetL] at hml
      exact hk ml hml hdl

private theorem wpRoInd_encrypt_sec_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hCbd : Γ.Has "mlkem_cbd_eta2_prf" (mlkemCbdEta2PrfSpec ro))
    (hNtt : Γ.Has "bssl_mlkem_scalar_ntt" (bsslMlkemScalarNttSpec ro))
    {secPtr randPtr : BitVec 64} {rand32 : List UInt8}
    {mr m_restRand : Mem 64} {RestBase : Mem 64 → Prop} {m0 : Mem 64}
    (hrandL : rand32.length = 32) (hro : MlKemFullRoMem ro)
    (hRandSplit : Eq mr = (Eq (rand32.At randPtr) ⋆ Eq m_restRand))
    (hm0 : (region secPtr bsslMlKemVecBytes ⋆ RestBase ⋆ Eq mr) m0)
    (hd0 : m0.inter ro.mem = ∅)
    (hk : ∀ ml,
      (VecMem secPtr (vecNtt ((List.range mlkemK).map fun i =>
        samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat i)))) ⋆ RestBase ⋆ Eq mr) ml →
      ml.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k ml) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.1, .imm (3 : BitVec 64), ()) } fun c =>
          .jnz (.var c.1)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o1 =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var secPtr, .var o1.1, ()) } fun a1 =>
                .let_ { sig := [i64], code := .trunc 64 8,
                        args := (.var p.1, ()) } fun b =>
                  .call (as := [i64, i64, i8]) (bs := []) "mlkem_cbd_eta2_prf"
                    (Arg.var a1.1, Arg.var randPtr, Arg.var b.1, ()) fun _ =>
                    .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o2 =>
                      .let_ { sig := [i64, i64], code := .add i64,
                              args := (.var secPtr, .var o2.1, ()) } fun a2 =>
                        .call (as := [i64]) (bs := []) "bssl_mlkem_scalar_ntt"
                          (Arg.var a2.1, ()) fun _ =>
                          .let_ { sig := [i32], code := .sext 32 64,
                                  args := (.imm (1 : BitVec 32), ()) } fun oi =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var p.1, .var oi.1, ()) } fun ni =>
                              .jump Js.1 (.var ni.1, ()))
            k) .nil)
        (fun Js => .jump Js.1 (.imm (0 : BitVec 64), ()))) m0 := by
  let rHatPoly (r : Nat) : Poly := ntt (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat r)))
  let rHat : PolyVec :=
    vecNtt ((List.range mlkemK).map fun i => samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat i)))
  have hrHatEq : rHat = [rHatPoly 0, rHatPoly 1, rHatPoly 2] := by
    dsimp only [rHat, rHatPoly, vecNtt, mlkemK]; rw [show List.range 3 = [0, 1, 2] from rfl]; rfl
  rw [region_vec_split secPtr] at hm0
  let secSlot (r done : Nat) : Mem 64 → Prop :=
    if r < done then ScalarMem (secPtr + BitVec.ofNat 64 (512 * r)) (rHatPoly r)
    else region (secPtr + BitVec.ofNat 64 (512 * r)) bsslMlKemScalarBytes
  let Loop1Rest : Mem 64 → Prop := RestBase ⋆ Eq mr
  let Inv1 : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 3 ∧ ml.inter ro.mem = ∅ ∧
    (secSlot 0 i.toNat ⋆ secSlot 1 i.toNat ⋆ secSlot 2 i.toNat ⋆ Loop1Rest) ml
  refine wpRoInd_loop_inv Inv1 (fun (i, ()) _ => 3 - i.toNat) (fun J1 hJ1 => ?_)
    (fun J1 (i, ()) ml hI1 ih1 => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJ1 (0#64, ()) m0 ⟨Nat.zero_le _, hd0, ?_⟩
    dsimp only [secSlot, Loop1Rest]
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.not_lt_zero, ↓reduceIte,
      show 512 * 0 = 0 from rfl, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
      BitVec.add_zero]
    fperm hm0
  · rcases hI1 with ⟨hile, hdl, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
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
      let slotPtr := secPtr + BitVec.ofNat 64 (512 * i.toNat)
      have hfocus1 : ∃ Other1 : Mem 64 → Prop,
          (region slotPtr bsslMlKemScalarBytes ⋆ Other1 ⋆ Loop1Rest) ml ∧
          (∀ m', (ScalarMem slotPtr (rHatPoly i.toNat) ⋆ Other1 ⋆ Loop1Rest) m' →
            (secSlot 0 (i.toNat + 1) ⋆ secSlot 1 (i.toNat + 1) ⋆ secSlot 2 (i.toNat + 1) ⋆
              Loop1Rest) m') := by
        have h3 : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
        rcases h3 with h | h | h
        · refine ⟨secSlot 1 0 ⋆ secSlot 2 0, ?_, fun m' hm' => ?_⟩
          · dsimp only [secSlot, slotPtr] at hml ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero, Nat.lt_irrefl, ↓reduceIte] at hml ⊢
            fperm hml
          · dsimp only [secSlot, slotPtr] at hm' ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero, show 0 < 0 + 1 from by decide,
              show ¬ (1 < 0 + 1) from by decide, show ¬ (2 < 0 + 1) from by decide,
              Nat.not_lt_zero, ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨secSlot 0 1 ⋆ secSlot 2 1, ?_, fun m' hm' => ?_⟩
          · dsimp only [secSlot, slotPtr] at hml ⊢
            simp only [h, show ¬ (1 < 1) from by decide, ↓reduceIte] at hml ⊢; fperm hml
          · dsimp only [secSlot, slotPtr] at hm' ⊢
            simp only [h, show 0 < 1 from by decide, show 0 < 1 + 1 from by decide,
              show 1 < 1 + 1 from by decide, show ¬ (2 < 1) from by decide,
              show ¬ (2 < 1 + 1) from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨secSlot 0 2 ⋆ secSlot 1 2, ?_, fun m' hm' => ?_⟩
          · dsimp only [secSlot, slotPtr] at hml ⊢
            simp only [h, show ¬ (2 < 2) from by decide, ↓reduceIte] at hml ⊢; fperm hml
          · dsimp only [secSlot, slotPtr] at hm' ⊢
            simp only [h, show 0 < 2 from by decide, show 1 < 2 from by decide,
              show 0 < 2 + 1 from by decide, show 1 < 2 + 1 from by decide,
              show 2 < 2 + 1 from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
      obtain ⟨Other1, hmlF, hUnfocus1⟩ := hfocus1
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        exact hp) ?_)
      have hiU8 : UInt8.ofBitVec (BitVec.setWidth 8 i) = UInt8.ofNat i.toNat := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]
      dsimp only [Loop1Rest] at hmlF
      rw [hRandSplit] at hmlF
      let RestNoRand1 : Mem 64 → Prop := Other1 ⋆ RestBase ⋆ Eq m_restRand
      refine wpRoInd_call_m hCbd ⟨rand32, RestNoRand1, hrandL, hro.2, hdl,
        by dsimp only [Arg.val, RestNoRand1]; rw [h512]; fperm hmlF, fun m1 hm1 hd1 => ?_⟩
      dsimp only [Arg.val] at hm1; rw [h512, hiU8] at hm1
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_call_m hNtt ⟨samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat i.toNat)),
        Eq (rand32.At randPtr) ⋆ RestNoRand1,
        samplePolyCBD2_canonical _, hro.1, hd1, by dsimp only [Arg.val]; rw [h512]; fperm hm1,
        fun m2 hm2 hd2 => ?_⟩
      dsimp only [Arg.val] at hm2; rw [h512] at hm2
      have hm2_re : (ScalarMem slotPtr (rHatPoly i.toNat) ⋆ Other1 ⋆ Loop1Rest) m2 := by
        have h1 : ((Eq (rand32.At randPtr) ⋆ Eq m_restRand) ⋆
            ScalarMem slotPtr (rHatPoly i.toNat) ⋆ Other1 ⋆ RestBase) m2 := by
          dsimp only [RestNoRand1] at hm2; fperm hm2
        rw [← hRandSplit] at h1; dsimp only [Loop1Rest]; fperm h1
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      exact ih1 (i + 1#64, ()) m2 hdec ⟨hi1Le, hd2, by rw [hi1Eq]; exact hUnfocus1 m2 hm2_re⟩
    · have hiEq : i.toNat = 3 := bv_eq_of_le_not_lt hile hlt
      have hci : BitVec.ult i (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
        (fun _ => ?_)
      have hmSec : (VecMem secPtr rHat ⋆ Loop1Rest) ml := by
        rw [hiEq] at hml; dsimp only [secSlot, VecMem] at hml ⊢; rw [hrHatEq]
        simp only [Nat.mul_zero, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
          BitVec.add_zero, show 0 < 3 from by decide, show 1 < 3 from by decide,
          show 2 < 3 from by decide, ↓reduceIte] at hml
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        fperm hml
      exact hk ml (by dsimp only [Loop1Rest] at hmSec; fperm hmSec) hdl

private theorem wpRoInd_encrypt_u_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hInvNtt : Γ.Has "bssl_mlkem_scalar_inverse_ntt" (bsslMlkemScalarInverseNttSpec ro))
    (hCbd : Γ.Has "mlkem_cbd_eta2_prf" (mlkemCbdEta2PrfSpec ro))
    (hAdd : Γ.Has "mlkem_scalar_add" mlkemScalarAddSpec)
    (hComp : Γ.Has "mlkem_compress" mlkemCompressSpec)
    (hEnc10 : Γ.Has "mlkem_scalar_encode_10" mlkemScalarEncode10Spec)
    {uPtr tmpPtr outCtPtr randPtr : BitVec 64}
    {uNttVec : PolyVec} {rand32 : List UInt8}
    {m_r m_restR : Mem 64} {RestBase : Mem 64 → Prop} {m2 : Mem 64}
    (huNttCan : vecCanonical uNttVec) (hrandL : rand32.length = 32) (hro : MlKemFullRoMem ro)
    (hRandSplit : Eq m_r = (Eq (rand32.At randPtr) ⋆ Eq m_restR))
    (hm2 : (VecMem uPtr uNttVec ⋆ region outCtPtr 320 ⋆ region (outCtPtr + 320#64) 320 ⋆
      region (outCtPtr + 640#64) 320 ⋆ region tmpPtr bsslMlKemScalarBytes ⋆
      RestBase ⋆ Eq m_r) m2)
    (hd2 : m2.inter ro.mem = ∅)
    (hk : ∀ ml2,
      let uComp (r : Nat) := polyCompress 10 (polyAdd (invNtt (uNttVec.getD r polyZero))
        (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (3 + r)))))
      (region uPtr bsslMlKemVecBytes ⋆
        Eq ((byteEncode 10 (uComp 0)).At outCtPtr) ⋆
        Eq ((byteEncode 10 (uComp 1)).At (outCtPtr + 320#64)) ⋆
        Eq ((byteEncode 10 (uComp 2)).At (outCtPtr + 640#64)) ⋆
        region tmpPtr bsslMlKemScalarBytes ⋆ RestBase ⋆ Eq m_r) ml2 →
      ml2.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k ml2) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.1, .imm (3 : BitVec 64), ()) } fun c =>
          .jnz (.var c.1)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o1 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var uPtr, .var o1.1, ()) } fun a1 =>
            .call (as := [i64]) (bs := []) "bssl_mlkem_scalar_inverse_ntt"
              (Arg.var a1.1, ()) fun _ =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.imm (3 : BitVec 64), .var p.1, ()) } fun p3 =>
            .let_ { sig := [i64], code := .trunc 64 8, args := (.var p3.1, ()) } fun b =>
            .call (as := [i64, i64, i8]) (bs := []) "mlkem_cbd_eta2_prf"
              (Arg.var tmpPtr, Arg.var randPtr, Arg.var b.1, ()) fun _ =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o2 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var uPtr, .var o2.1, ()) } fun a2 =>
            .call (as := [i64, i64]) (bs := []) "mlkem_scalar_add"
              (Arg.var a2.1, Arg.var tmpPtr, ()) fun _ =>
            .group (sig := [[i64]])
              (fun Jk => .cons (fun kp =>
                .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                        args := (.var kp.1, .imm (256 : BitVec 64), ()) } fun ck =>
                .jnz (.var ck.1)
                  (.let_ { sig := [i64, i64], code := .mul i64,
                           args := (.var p.1, .imm (512 : BitVec 64), ()) } fun l1 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var uPtr, .var l1.1, ()) } fun lv =>
                  .let_ { sig := [i64, i64], code := .mul i64,
                          args := (.var kp.1, .imm (2 : BitVec 64), ()) } fun l2 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var lv.1, .var l2.1, ()) } fun la =>
                  .let_ { sig := [i64, i64], code := .mul i64,
                          args := (.var p.1, .imm (512 : BitVec 64), ()) } fun r1 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var uPtr, .var r1.1, ()) } fun rv =>
                  .let_ { sig := [i64, i64], code := .mul i64,
                          args := (.var kp.1, .imm (2 : BitVec 64), ()) } fun r2 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var rv.1, .var r2.1, ()) } fun ra =>
                  .load i16 (.var ra.1) fun v =>
                  .call (as := [i16, i32]) (bs := [i16]) "mlkem_compress"
                    (Arg.var v, Arg.imm (10 : BitVec 32), ()) fun r =>
                  .store (t := i16) (.var r.1) (.var la.1)
                    (.let_ { sig := [i32], code := .sext 32 64,
                             args := (.imm (1 : BitVec 32), ()) } fun ok =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var kp.1, .var ok.1, ()) } fun kn =>
                    .jump Jk.1 (.var kn.1, ())))
                  (.let_ { sig := [i64, i64], code := .mul i64,
                           args := (.var p.1, .imm (320 : BitVec 64), ()) } fun o3 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var outCtPtr, .var o3.1, ()) } fun act =>
                  .let_ { sig := [i64, i64], code := .mul i64,
                          args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o4 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var uPtr, .var o4.1, ()) } fun au =>
                  .call (as := [i64, i64]) (bs := []) "mlkem_scalar_encode_10"
                    (Arg.var act.1, Arg.var au.1, ()) fun _ =>
                  .let_ { sig := [i32], code := .sext 32 64,
                          args := (.imm (1 : BitVec 32), ()) } fun oi =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var p.1, .var oi.1, ()) } fun ni =>
                  .jump Js.1 (.var ni.1, ()))) .nil)
              (fun Jk => .jump Jk.1 (.imm (0 : BitVec 64), ())))
            k) .nil)
        (fun Js => .jump Js.1 (.imm (0 : BitVec 64), ()))) m2 := by
  let uFinalPoly (r : Nat) : Poly :=
    polyAdd (invNtt (uNttVec.getD r polyZero))
      (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (3 + r))))
  let uCompPoly (r : Nat) : Poly := polyCompress 10 (uFinalPoly r)
  have huCompB : ∀ r < 3, polyBound 1024 (uCompPoly r) := fun r _ =>
    polyCompress_bound 10 (uFinalPoly r) (polyAdd_canonical _ _).1
  let uSlot (r done : Nat) : Mem 64 → Prop :=
    if r < done then ScalarMem (uPtr + BitVec.ofNat 64 (512 * r)) (uCompPoly r)
    else ScalarMem (uPtr + BitVec.ofNat 64 (512 * r)) (uNttVec.getD r polyZero)
  let ctSlot (r done : Nat) : Mem 64 → Prop :=
    if r < done then Eq ((byteEncode 10 (uCompPoly r)).At (outCtPtr + BitVec.ofNat 64 (320 * r)))
    else region (outCtPtr + BitVec.ofNat 64 (320 * r)) 320
  let Loop2Rest : Mem 64 → Prop := region tmpPtr bsslMlKemScalarBytes ⋆ RestBase ⋆ Eq m_r
  let Inv2 : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml2 =>
    i.toNat ≤ 3 ∧ ml2.inter ro.mem = ∅ ∧
    (uSlot 0 i.toNat ⋆ uSlot 1 i.toNat ⋆ uSlot 2 i.toNat ⋆
      ctSlot 0 i.toNat ⋆ ctSlot 1 i.toNat ⋆ ctSlot 2 i.toNat ⋆ Loop2Rest) ml2
  refine wpRoInd_loop_inv Inv2 (fun (i, ()) _ => 3 - i.toNat) (fun J2 hJ2 => ?_)
    (fun J2 (i, ()) ml2 hI2 ih2 => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJ2 (0#64, ()) m2 ⟨Nat.zero_le _, hd2, ?_⟩
    dsimp only [uSlot, ctSlot, Loop2Rest]
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.not_lt_zero, ↓reduceIte,
      show 512 * 0 = 0 from rfl, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
      show 320 * 1 = 320 from rfl, show 320 * 2 = 640 from rfl, BitVec.add_zero]
    fperm [VecMem] hm2
  · rcases hI2 with ⟨hile2, hdl2, hml2⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt2 : i < 3#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec2⟩ := bv_step_lt hlt2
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
      have h320 : i * (320 : BitVec 64) = BitVec.ofNat 64 (320 * i.toNat) := by
        have h3 : (320 : BitVec 64).toNat = 320 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h3, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 320 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 320 * i.toNat < 2 ^ 64), Nat.mul_comm]
      let uSlotPtr := uPtr + BitVec.ofNat 64 (512 * i.toNat)
      let ctSlotPtr := outCtPtr + BitVec.ofNat 64 (320 * i.toNat)
      have hfocus2 : ∃ Other2 : Mem 64 → Prop,
          (ScalarMem uSlotPtr (uNttVec.getD i.toNat polyZero) ⋆ region ctSlotPtr 320 ⋆
            Other2 ⋆ Loop2Rest) ml2 ∧
          (∀ m', (ScalarMem uSlotPtr (uCompPoly i.toNat) ⋆
            Eq ((byteEncode 10 (uCompPoly i.toNat)).At ctSlotPtr) ⋆ Other2 ⋆ Loop2Rest) m' →
            (uSlot 0 (i.toNat + 1) ⋆ uSlot 1 (i.toNat + 1) ⋆ uSlot 2 (i.toNat + 1) ⋆
              ctSlot 0 (i.toNat + 1) ⋆ ctSlot 1 (i.toNat + 1) ⋆ ctSlot 2 (i.toNat + 1) ⋆
              Loop2Rest) m') := by
        have h3 : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
        rcases h3 with h | h | h
        · refine ⟨uSlot 1 0 ⋆ uSlot 2 0 ⋆ ctSlot 1 0 ⋆ ctSlot 2 0, ?_, fun m' hm' => ?_⟩
          · dsimp only [uSlot, ctSlot, uSlotPtr, ctSlotPtr] at hml2 ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero, Nat.lt_irrefl, ↓reduceIte] at hml2 ⊢
            fperm hml2
          · dsimp only [uSlot, ctSlot, uSlotPtr, ctSlotPtr] at hm' ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero, show 0 < 0 + 1 from by decide,
              show ¬ (1 < 0 + 1) from by decide, show ¬ (2 < 0 + 1) from by decide,
              Nat.not_lt_zero, ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨uSlot 0 1 ⋆ uSlot 2 1 ⋆ ctSlot 0 1 ⋆ ctSlot 2 1, ?_, fun m' hm' => ?_⟩
          · dsimp only [uSlot, ctSlot, uSlotPtr, ctSlotPtr] at hml2 ⊢
            simp only [h, show ¬ (1 < 1) from by decide, ↓reduceIte] at hml2 ⊢; fperm hml2
          · dsimp only [uSlot, ctSlot, uSlotPtr, ctSlotPtr] at hm' ⊢
            simp only [h, show 0 < 1 from by decide, show 0 < 1 + 1 from by decide,
              show 1 < 1 + 1 from by decide, show ¬ (2 < 1) from by decide,
              show ¬ (2 < 1 + 1) from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨uSlot 0 2 ⋆ uSlot 1 2 ⋆ ctSlot 0 2 ⋆ ctSlot 1 2, ?_, fun m' hm' => ?_⟩
          · dsimp only [uSlot, ctSlot, uSlotPtr, ctSlotPtr] at hml2 ⊢
            simp only [h, show ¬ (2 < 2) from by decide, ↓reduceIte] at hml2 ⊢; fperm hml2
          · dsimp only [uSlot, ctSlot, uSlotPtr, ctSlotPtr] at hm' ⊢
            simp only [h, show 0 < 2 from by decide, show 1 < 2 from by decide,
              show 0 < 2 + 1 from by decide, show 1 < 2 + 1 from by decide,
              show 2 < 2 + 1 from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
      obtain ⟨Other2, hml2F, hUnfocus2⟩ := hfocus2
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_call_m hInvNtt ⟨uNttVec.getD i.toNat polyZero,
        region ctSlotPtr 320 ⋆ Other2 ⋆ Loop2Rest, huNttCan.2 i.toNat hiLt3, hro.1, hdl2,
        by dsimp only [Arg.val]; rw [h512]; fperm hml2F, fun m3 hm3 hd3 => ?_⟩
      dsimp only [Arg.val] at hm3; rw [h512] at hm3
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        exact hp) ?_)
      have h3iU8 : UInt8.ofBitVec (BitVec.setWidth 8 ((3 : BitVec 64) + i)) =
          UInt8.ofNat (3 + i.toNat) := by
        have h3n : (3 : BitVec 64).toNat = 3 := rfl
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        rw [show (UInt8.ofNat (3 + i.toNat)).toBitVec = BitVec.ofNat 8 (3 + i.toNat) from rfl,
          UInt8.toBitVec_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_add, h3n,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 3 + i.toNat < 2 ^ 64)]
      dsimp only [Loop2Rest] at hm3
      rw [hRandSplit] at hm3
      let RestNoRand2 : Mem 64 → Prop :=
        ScalarMem uSlotPtr (invNtt (uNttVec.getD i.toNat polyZero)) ⋆ region ctSlotPtr 320 ⋆
        Other2 ⋆ RestBase ⋆ Eq m_restR
      refine wpRoInd_call_m hCbd ⟨rand32, RestNoRand2, hrandL, hro.2, hd3,
        by dsimp only [RestNoRand2]; fperm hm3, fun m4 hm4 hd4 => ?_⟩
      dsimp only [Arg.val] at hm4; rw [h3iU8] at hm4
      let e1Poly := samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (3 + i.toNat)))
      have he1Can : polyCanonical e1Poly := samplePolyCBD2_canonical _
      have hm4_mr : (ScalarMem uSlotPtr (invNtt (uNttVec.getD i.toNat polyZero)) ⋆
          ScalarMem tmpPtr e1Poly ⋆ region ctSlotPtr 320 ⋆ Other2 ⋆ RestBase ⋆ Eq m_r) m4 := by
        have h1 : ((Eq (rand32.At randPtr) ⋆ Eq m_restR) ⋆
            ScalarMem uSlotPtr (invNtt (uNttVec.getD i.toNat polyZero)) ⋆
            ScalarMem tmpPtr e1Poly ⋆ region ctSlotPtr 320 ⋆ Other2 ⋆ RestBase) m4 := by
          dsimp only [RestNoRand2] at hm4; fperm hm4
        rw [← hRandSplit] at h1; fperm h1
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let RestAdd2 : Mem 64 → Prop :=
        ScalarMem tmpPtr e1Poly ⋆ region ctSlotPtr 320 ⋆ Other2 ⋆ RestBase ⋆ Eq m_r
      let RestAdd2_2 : Mem 64 → Prop :=
        region ctSlotPtr 320 ⋆ Other2 ⋆ RestBase ⋆ Eq m_r
      have hm4_a0 : (region uSlotPtr bsslMlKemScalarBytes ⋆ RestAdd2) m4 :=
        sep_mono (fun _ h => scalar_to_region512 (invNtt_canonical _).1 h)
          (by dsimp only [RestAdd2]; fperm hm4_mr)
      have hsd_tmp : ∀ mx, ScalarMem tmpPtr e1Poly mx → mx.inter ro.mem = ∅ := by
        have h1 := sep_inter_empty_split (P := ScalarMem tmpPtr e1Poly)
          (Q := ScalarMem uSlotPtr (invNtt (uNttVec.getD i.toNat polyZero)) ⋆ RestAdd2_2)
          (by dsimp only [RestAdd2_2]; fperm hm4_mr) hd4
        rw [sep_iff] at h1; obtain ⟨m0x, _, _, _, ⟨hmx0, hdx0⟩, _⟩ := h1
        intro mx hmx
        obtain ⟨bs0, hl0, rfl⟩ := scalar_to_region512 he1Can.1 hmx0
        obtain ⟨bs1, hl1, rfl⟩ := scalar_to_region512 he1Can.1 hmx
        exact At_inter_empty_of_len hdx0 (by omega)
      have hm4_a1 : (ScalarMem uSlotPtr (invNtt (uNttVec.getD i.toNat polyZero)) ⋆
          ScalarMem tmpPtr e1Poly ⋆ (fun mf => RestAdd2_2 mf ∧ mf.inter ro.mem = ∅)) m4 := by
        have h1 : ((ScalarMem uSlotPtr (invNtt (uNttVec.getD i.toNat polyZero)) ⋆
            ScalarMem tmpPtr e1Poly) ⋆ RestAdd2_2) m4 := by
          dsimp only [RestAdd2_2]; fperm hm4_mr
        have h2 := sep_inter_empty_split h1 hd4
        have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
      refine wpRoInd_call_m hAdd ⟨invNtt (uNttVec.getD i.toNat polyZero), e1Poly,
        fun mf => RestAdd2_2 mf ∧ mf.inter ro.mem = ∅,
        invNtt_canonical _, he1Can, by dsimp only [Arg.val]; rw [h512]; exact hm4_a1,
        fun m5 hm5 => ?_⟩
      dsimp only [Arg.val] at hm5; rw [h512] at hm5
      have hm5_join : (ScalarMem uSlotPtr (uFinalPoly i.toNat) ⋆
          (fun mf => RestAdd2 mf ∧ mf.inter ro.mem = ∅)) m5 := by
        have h1 : ((ScalarMem tmpPtr e1Poly ⋆ (fun mf => RestAdd2_2 mf ∧ mf.inter ro.mem = ∅)) ⋆
            ScalarMem uSlotPtr (uFinalPoly i.toNat)) m5 := by fperm hm5
        have hrep : ∀ mf, (ScalarMem tmpPtr e1Poly ⋆
            (fun mr' => RestAdd2_2 mr' ∧ mr'.inter ro.mem = ∅)) mf →
            RestAdd2 mf ∧ mf.inter ro.mem = ∅ := by
          intro mf hmf
          have h2 := sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hsd_tmp mx h⟩) hmf)
          exact ⟨by dsimp only [RestAdd2, RestAdd2_2] at h2 ⊢; fperm h2.1, h2.2⟩
        have h2 := sep_mono hrep h1; fperm h2
      obtain ⟨hm5_p, hd5⟩ := mlkem_region_update_inter hm4_a0 hd4
        (fun _ h => scalar_to_region512 (polyAdd_canonical _ _).1 h) hm5_join
      have huFinCan : polyCanonical (uFinalPoly i.toNat) := polyAdd_canonical _ _
      let InvK : Tup Val [i64] → Mem 64 → Prop := fun (k, ()) mk =>
        k.toNat ≤ 256 ∧ mk.inter ro.mem = ∅ ∧
        (ScalarMem uSlotPtr (mapPrefix (uFinalPoly i.toNat) (uCompPoly i.toNat) k.toNat) ⋆
          RestAdd2) mk
      refine wpRoInd_loop_inv InvK (fun (k, ()) _ => 256 - k.toNat) (fun JK hJK => ?_)
        (fun JK (k, ()) mk hIK ihK => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        exact hJK (0#64, ()) m5 ⟨Nat.zero_le _, hd5, by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl,
            mapPrefix_zero _ _ huFinCan.1]; exact hm5_p⟩
      · rcases hIK with ⟨hkle, hdk, hmk⟩
        dsimp only [Blocks.get]
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        by_cases hklt : k < 256#64
        · obtain ⟨hkLt, hk1Eq, hk1Le, hkDec⟩ := bv_step_lt hklt
          have hkLt256 : k.toNat < 256 := hkLt
          have hck : BitVec.ult k (256 : BitVec 64) = true := by simp [BitVec.ult, hkLt256]
          refine mlkem_wp_jnz (fun _ => ?_)
            (fun hf => by dsimp only [Arg.val] at hf; rw [hck] at hf; cases hf)
          have hkm2 : k * (2 : BitVec 64) = BitVec.ofNat 64 (2 * k.toNat) := by
            have h2n : (2 : BitVec 64).toNat = 2 := rfl
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k.toNat * 2 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * k.toNat < 2 ^ 64), Nat.mul_comm]
          have hcurL : (mapPrefix (uFinalPoly i.toNat) (uCompPoly i.toNat) k.toNat).length =
              mlkemN := by simp [mapPrefix]
          have hcurGet : (mapPrefix (uFinalPoly i.toNat) (uCompPoly i.toNat) k.toNat).getD
              k.toNat 0 = (uFinalPoly i.toNat).getD k.toNat 0 := by
            unfold mapPrefix
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range (by exact hkLt256 : k.toNat < mlkemN), Option.map_some,
              Option.getD_some, Nat.lt_irrefl, ↓reduceIte]
          have hcompGet : (uCompPoly i.toNat).getD k.toNat 0 =
              compress 10 ((uFinalPoly i.toNat).getD k.toNat 0) := by
            dsimp only [uCompPoly, polyCompress]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem (by rw [huFinCan.1]; exact hkLt256), Option.map_some,
              Option.getD_some, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [huFinCan.1]; exact hkLt256), Option.getD_some]
          have hld := load_scalar_at ro k.toNat (by rw [hcurL]; exact hkLt256) hmk
          rw [hcurGet] at hld
          obtain ⟨hst, hmk'⟩ := store_scalar_at
            (f := mapPrefix (uFinalPoly i.toNat) (uCompPoly i.toNat) k.toNat) k.toNat
            ((uCompPoly i.toNat).getD k.toNat 0) (by rw [hcurL]; exact hkLt256) hmk
          rw [mapPrefix_step _ _ k.toNat hkLt256] at hmk'
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_load (by dsimp only [Arg.val]; rw [h512, hkm2]; exact hld) ?_
          refine wpRoInd_call_m hComp ?_
          dsimp only [mlkemCompressSpec, vals, Arg.val]
          have h10n : (10 : BitVec 32).toNat = 10 := rfl
          have hfkB := huFinCan.2 k.toNat hkLt256
          have hfkToN : (BitVec.ofNat 16 ((uFinalPoly i.toNat).getD k.toNat 0)).toNat =
              (uFinalPoly i.toNat).getD k.toNat 0 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : mlkemQ = 3329 := rfl; omega)]
          refine ⟨Or.inr (Or.inr h10n), by rw [hfkToN]; exact hfkB, ?_⟩
          rw [h10n, hfkToN, ← hcompGet]
          refine mlkem_wp_store (by dsimp only [Arg.val]; rw [h512, hkm2]; exact hst) ?_
          dsimp only [Arg.val]; rw [h512, hkm2]
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hk1_eq : k + BitVec.signExtend 64 (1 : BitVec 32) = k + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hk1_eq]
          exact ihK (k + 1#64, ()) _ hkDec
            ⟨hk1Le, storeMem_inter_eq_empty_of_disjoint hdk hst, by rw [hk1Eq]; exact hmk'⟩
        · have hkEq : k.toNat = 256 := bv_eq_of_le_not_lt hkle hklt
          have hck : BitVec.ult k (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hck] at ht; cases ht)
            (fun _ => ?_)
          rw [hkEq, show (256 : Nat) = mlkemN from rfl,
            mapPrefix_full _ _ (huCompB i.toNat hiLt3).1] at hmk
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          let RestE10 : Mem 64 → Prop :=
            ScalarMem uSlotPtr (uCompPoly i.toNat) ⋆ ScalarMem tmpPtr e1Poly ⋆ Other2 ⋆
            RestBase ⋆ Eq m_r
          let RestE10_2 : Mem 64 → Prop :=
            ScalarMem tmpPtr e1Poly ⋆ Other2 ⋆ RestBase ⋆ Eq m_r
          have hmk_e0 : (region ctSlotPtr 320 ⋆ RestE10) mk := by
            dsimp only [RestAdd2, RestE10] at hmk ⊢; fperm hmk
          have hsd_u : ∀ mx, ScalarMem uSlotPtr (uCompPoly i.toNat) mx → mx.inter ro.mem = ∅ := by
            have h1 := sep_inter_empty_split (P := ScalarMem uSlotPtr (uCompPoly i.toNat))
              (Q := RestAdd2) hmk hdk
            rw [sep_iff] at h1; obtain ⟨m0x, _, _, _, ⟨hmx0, hdx0⟩, _⟩ := h1
            intro mx hmx
            obtain ⟨bs0, hl0, rfl⟩ := scalar_to_region512 (huCompB i.toNat hiLt3).1 hmx0
            obtain ⟨bs1, hl1, rfl⟩ := scalar_to_region512 (huCompB i.toNat hiLt3).1 hmx
            exact At_inter_empty_of_len hdx0 (by omega)
          have hmk_e1 : (region ctSlotPtr 320 ⋆ ScalarMem uSlotPtr (uCompPoly i.toNat) ⋆
              (fun mf => RestE10_2 mf ∧ mf.inter ro.mem = ∅)) mk := by
            have h1 : ((region ctSlotPtr 320 ⋆ ScalarMem uSlotPtr (uCompPoly i.toNat)) ⋆
                RestE10_2) mk := by dsimp only [RestE10, RestE10_2] at hmk_e0 ⊢; fperm hmk_e0
            have h2 := sep_inter_empty_split h1 hdk
            have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
          refine wpRoInd_call_m hEnc10 ⟨uCompPoly i.toNat,
            fun mf => RestE10_2 mf ∧ mf.inter ro.mem = ∅,
            huCompB i.toNat hiLt3, by dsimp only [Arg.val]; rw [h320, h512]; exact hmk_e1,
            fun m6 hm6 => ?_⟩
          dsimp only [Arg.val] at hm6; rw [h320, h512] at hm6
          have hm6_join : (Eq ((byteEncode 10 (uCompPoly i.toNat)).At ctSlotPtr) ⋆
              (fun mf => RestE10 mf ∧ mf.inter ro.mem = ∅)) m6 := by
            have h1 : ((ScalarMem uSlotPtr (uCompPoly i.toNat) ⋆
                (fun mf => RestE10_2 mf ∧ mf.inter ro.mem = ∅)) ⋆
                Eq ((byteEncode 10 (uCompPoly i.toNat)).At ctSlotPtr)) m6 := by fperm hm6
            have hrep : ∀ mf, (ScalarMem uSlotPtr (uCompPoly i.toNat) ⋆
                (fun mr' => RestE10_2 mr' ∧ mr'.inter ro.mem = ∅)) mf →
                RestE10 mf ∧ mf.inter ro.mem = ∅ := by
              intro mf hmf
              have h2 := sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hsd_u mx h⟩) hmf)
              exact ⟨by dsimp only [RestE10, RestE10_2] at h2 ⊢; fperm h2.1, h2.2⟩
            have h2 := sep_mono hrep h1; fperm h2
          obtain ⟨hm6_p, hd6⟩ := mlkem_region_update_inter hmk_e0 hdk
            (fun _ (h : Eq ((byteEncode 10 (uCompPoly i.toNat)).At ctSlotPtr) _) =>
              ⟨_, byteEncode_len 10 _ (by decide), h.symm⟩) hm6_join
          have hm6_back : (ScalarMem uSlotPtr (uCompPoly i.toNat) ⋆
              Eq ((byteEncode 10 (uCompPoly i.toNat)).At ctSlotPtr) ⋆ Other2 ⋆ Loop2Rest) m6 := by
            have h1 : (ScalarMem tmpPtr e1Poly ⋆
                (ScalarMem uSlotPtr (uCompPoly i.toNat) ⋆
                  Eq ((byteEncode 10 (uCompPoly i.toNat)).At ctSlotPtr) ⋆ Other2 ⋆
                  RestBase ⋆ Eq m_r)) m6 := by
              dsimp only [RestE10] at hm6_p; fperm hm6_p
            have h2 := sep_mono (fun _ h => scalar_to_region512 he1Can.1 h) h1
            dsimp only [Loop2Rest]; fperm h2
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hi1_eq]
          exact ih2 (i + 1#64, ()) m6 hdec2
            ⟨hi1Le, hd6, by rw [hi1Eq]; exact hUnfocus2 m6 hm6_back⟩
    · have hiEq : i.toNat = 3 := bv_eq_of_le_not_lt hile2 hlt2
      have hci : BitVec.ult i (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
        (fun _ => ?_)
      rw [hiEq] at hml2
      dsimp only [uSlot, ctSlot, Loop2Rest] at hml2
      simp only [Nat.mul_zero, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
        show 320 * 1 = 320 from rfl, show 320 * 2 = 640 from rfl, BitVec.add_zero,
        show 0 < 3 from by decide, show 1 < 3 from by decide, show 2 < 3 from by decide,
        ↓reduceIte] at hml2
      have hmUreg : (region uPtr bsslMlKemVecBytes ⋆
          Eq ((byteEncode 10 (uCompPoly 0)).At outCtPtr) ⋆
          Eq ((byteEncode 10 (uCompPoly 1)).At (outCtPtr + 320#64)) ⋆
          Eq ((byteEncode 10 (uCompPoly 2)).At (outCtPtr + 640#64)) ⋆
          region tmpPtr bsslMlKemScalarBytes ⋆ RestBase ⋆ Eq m_r) ml2 := by
        have h1 := sep_mono (fun _ h => scalar_to_region512 (huCompB 0 (by decide)).1 h)
          (by fperm hml2)
        have h2 := sep_mono (fun _ h => scalar_to_region512 (huCompB 1 (by decide)).1 h)
          (by fperm h1)
        have h3 := sep_mono (fun _ h => scalar_to_region512 (huCompB 2 (by decide)).1 h)
          (by fperm h2)
        rw [region_vec_split uPtr]; fperm h3
      exact hk ml2 hmUreg hdl2

private theorem wpRoInd_encrypt_v_phase {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hInner : Γ.Has "mlkem_scalar_inner_product" mlkemScalarInnerProductSpec)
    (hInvNtt : Γ.Has "bssl_mlkem_scalar_inverse_ntt" (bsslMlkemScalarInverseNttSpec ro))
    (hCbd : Γ.Has "mlkem_cbd_eta2_prf" (mlkemCbdEta2PrfSpec ro))
    (hAdd : Γ.Has "mlkem_scalar_add" mlkemScalarAddSpec)
    (hDec1 : Γ.Has "mlkem_scalar_decode_1" mlkemScalarDecode1Spec)
    (hDecomp : Γ.Has "mlkem_decompress" mlkemDecompressSpec)
    (hComp : Γ.Has "mlkem_compress" mlkemCompressSpec)
    (hEnc4 : Γ.Has "mlkem_scalar_encode_4" mlkemScalarEncode4Spec)
    {vPtr tmpPtr pubPtr secPtr scPtr outCtPtr msgPtr randPtr : BitVec 64}
    {t rHat : PolyVec} {msg32 rand32 : List UInt8}
    {mr m_restMsg m_restRand : Mem 64} {RestBase : Mem 64 → Prop} {ml2 : Mem 64}
    (htCan : vecCanonical t) (hrHatCan : vecCanonical rHat)
    (hmsgL : msg32.length = 32) (hrandL : rand32.length = 32) (hro : MlKemFullRoMem ro)
    (hMsgSplit : Eq mr = (Eq (msg32.At msgPtr) ⋆ Eq m_restMsg))
    (hRandSplit : Eq mr = (Eq (rand32.At randPtr) ⋆ Eq m_restRand))
    (hml2 : (region vPtr bsslMlKemScalarBytes ⋆ region tmpPtr bsslMlKemScalarBytes ⋆
      region (outCtPtr + 960#64) 128 ⋆ VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
      MulcacheMem scPtr (vecMulcache rHat) ⋆ RestBase ⋆ Eq mr) ml2)
    (hdl2 : ml2.inter ro.mem = ∅)
    (hk : ∀ m11,
      let v3Poly := polyAdd
        (polyAdd (invNtt (vecInnerProdNTT t rHat))
          (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (2 * mlkemK)))))
        (polyDecompress 1 (byteDecode 1 msg32))
      (region vPtr bsslMlKemScalarBytes ⋆ region tmpPtr bsslMlKemScalarBytes ⋆
        Eq ((byteEncode 4 (polyCompress 4 v3Poly)).At (outCtPtr + 960#64)) ⋆
        VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat) ⋆
        RestBase ⋆ Eq mr) m11 →
      m11.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k m11) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := []) "mlkem_scalar_inner_product"
        (Arg.var vPtr, Arg.var pubPtr, Arg.var secPtr, Arg.var scPtr, ()) fun _ =>
        .call (as := [i64]) (bs := []) "bssl_mlkem_scalar_inverse_ntt"
          (Arg.var vPtr, ()) fun _ =>
          .let_ { sig := [i32], code := .trunc 32 8, args := (.imm (6 : BitVec 32), ()) } fun b6 =>
            .call (as := [i64, i64, i8]) (bs := []) "mlkem_cbd_eta2_prf"
              (Arg.var tmpPtr, Arg.var randPtr, Arg.var b6.1, ()) fun _ =>
              .call (as := [i64, i64]) (bs := []) "mlkem_scalar_add"
                (Arg.var vPtr, Arg.var tmpPtr, ()) fun _ =>
                .call (as := [i64, i64]) (bs := []) "mlkem_scalar_decode_1"
                  (Arg.var tmpPtr, Arg.var msgPtr, ()) fun _ =>
                  scalarMapLoopExpr "mlkem_decompress" tmpPtr (1 : BitVec 32)
                    (.call (as := [i64, i64]) (bs := []) "mlkem_scalar_add"
                      (Arg.var vPtr, Arg.var tmpPtr, ()) fun _ =>
                      scalarMapLoopExpr "mlkem_compress" vPtr (4 : BitVec 32)
                        (.let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var outCtPtr, .imm (960 : BitVec 64), ()) } fun act4 =>
                          .call (as := [i64, i64]) (bs := []) "mlkem_scalar_encode_4"
                            (Arg.var act4.1, Arg.var vPtr, ()) fun _ => k))) ml2 := by
  let RestInn : Mem 64 → Prop :=
    VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat) ⋆
    region tmpPtr bsslMlKemScalarBytes ⋆ region (outCtPtr + 960#64) 128 ⋆ RestBase ⋆ Eq mr
  let RestInn2 : Mem 64 → Prop :=
    region tmpPtr bsslMlKemScalarBytes ⋆ region (outCtPtr + 960#64) 128 ⋆ RestBase ⋆ Eq mr
  have hm_i0 : (region vPtr bsslMlKemScalarBytes ⋆ RestInn) ml2 := by
    dsimp only [RestInn]; fperm hml2
  have hdisj_i : ∀ mx, (VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
      MulcacheMem scPtr (vecMulcache rHat)) mx → mx.inter ro.mem = ∅ :=
    disj_ro_of_regions3 (p1 := pubPtr) (p2 := secPtr) (p3 := scPtr)
      (n1 := bsslMlKemVecBytes) (n2 := bsslMlKemVecBytes) (n3 := bsslMlKemMulcacheBytes)
      (by dsimp only [RestInn, RestInn2] at hm_i0 ⊢; fperm hm_i0 :
        ((VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat)) ⋆
          (region vPtr bsslMlKemScalarBytes ⋆ RestInn2)) ml2) hdl2 fun my hmy => by
      have h1 := sep_mono (fun _ h => vec_to_region1536 (htCan.2 0 (by decide)).1
        (htCan.2 1 (by decide)).1 (htCan.2 2 (by decide)).1 h) (by fperm hmy)
      have h2 := sep_mono (fun _ h => vec_to_region1536 (hrHatCan.2 0 (by decide)).1
        (hrHatCan.2 1 (by decide)).1 (hrHatCan.2 2 (by decide)).1 h) (by fperm h1)
      have h3 := sep_mono (fun _ h => vecMulcache_to_region768 h) (by fperm h2)
      fperm h3
  have hm_i1 : (region vPtr bsslMlKemScalarBytes ⋆ VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
      MulcacheMem scPtr (vecMulcache rHat) ⋆
      (fun mf => RestInn2 mf ∧ mf.inter ro.mem = ∅)) ml2 := by
    have h1 : ((region vPtr bsslMlKemScalarBytes ⋆ VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
        MulcacheMem scPtr (vecMulcache rHat)) ⋆ RestInn2) ml2 := by
      dsimp only [RestInn, RestInn2] at hm_i0 ⊢; fperm hm_i0
    have h2 := sep_inter_empty_split h1 hdl2
    have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
  refine wpRoInd_call_m hInner ⟨t, rHat, fun mf => RestInn2 mf ∧ mf.inter ro.mem = ∅,
    htCan, hrHatCan, hm_i1, fun m3 hm3 => ?_⟩
  let v0Poly := vecInnerProdNTT t rHat
  have hv0Can : polyCanonical v0Poly := by
    dsimp only [v0Poly, vecInnerProdNTT]
    simp only [mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons, List.foldl_nil]
    exact polyAdd_canonical _ _
  have hm3_join : (ScalarMem vPtr v0Poly ⋆
      (fun mf => RestInn mf ∧ mf.inter ro.mem = ∅)) m3 := by
    have h1 : (((VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
        MulcacheMem scPtr (vecMulcache rHat)) ⋆
        (fun mf => RestInn2 mf ∧ mf.inter ro.mem = ∅)) ⋆ ScalarMem vPtr v0Poly) m3 := by
      fperm hm3
    have hrep : ∀ mf, ((VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
        MulcacheMem scPtr (vecMulcache rHat)) ⋆
        (fun mr' => RestInn2 mr' ∧ mr'.inter ro.mem = ∅)) mf →
        RestInn mf ∧ mf.inter ro.mem = ∅ := by
      intro mf hmf
      have h2 := sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hdisj_i mx h⟩) hmf)
      exact ⟨by dsimp only [RestInn, RestInn2] at h2 ⊢; fperm h2.1, h2.2⟩
    have h2 := sep_mono hrep h1; fperm h2
  obtain ⟨hm3_p, hd3⟩ := mlkem_region_update_inter hm_i0 hdl2
    (fun _ h => scalar_to_region512 hv0Can.1 h) hm3_join
  refine wpRoInd_call_m hInvNtt ⟨v0Poly, RestInn, hv0Can, hro.1, hd3, hm3_p,
    fun m4 hm4 hd4 => ?_⟩
  let v1Poly := invNtt v0Poly
  have hv1Can : polyCanonical v1Poly := invNtt_canonical v0Poly
  dsimp only [RestInn] at hm4; rw [hRandSplit] at hm4
  let RestNoRand6 : Mem 64 → Prop :=
    ScalarMem vPtr v1Poly ⋆ VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
    MulcacheMem scPtr (vecMulcache rHat) ⋆ region (outCtPtr + 960#64) 128 ⋆ RestBase ⋆ Eq m_restRand
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
    exact hp) ?_)
  refine wpRoInd_call_m hCbd ⟨rand32, RestNoRand6, hrandL, hro.2, hd4,
    by dsimp only [RestNoRand6]; fperm hm4, fun m5 hm5 hd5 => ?_⟩
  let e2Poly := samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (2 * mlkemK)))
  have he2Can : polyCanonical e2Poly := samplePolyCBD2_canonical _
  have h6eq : UInt8.ofBitVec (BitVec.setWidth 8 (6 : BitVec 32)) =
      UInt8.ofNat (2 * mlkemK) := by decide
  dsimp only [Arg.val] at hm5; rw [h6eq] at hm5
  let CommonTail : Mem 64 → Prop :=
    VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat) ⋆
    region (outCtPtr + 960#64) 128 ⋆ RestBase ⋆ Eq mr
  have hm5_mr : (ScalarMem vPtr v1Poly ⋆ ScalarMem tmpPtr e2Poly ⋆ CommonTail) m5 := by
    have h1 : ((Eq (rand32.At randPtr) ⋆ Eq m_restRand) ⋆ ScalarMem vPtr v1Poly ⋆
        ScalarMem tmpPtr e2Poly ⋆ VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
        MulcacheMem scPtr (vecMulcache rHat) ⋆ region (outCtPtr + 960#64) 128 ⋆ RestBase) m5 := by
      dsimp only [RestNoRand6] at hm5; fperm hm5
    rw [← hRandSplit] at h1; dsimp only [CommonTail]; fperm h1
  have hm5_a0 : (region vPtr bsslMlKemScalarBytes ⋆ (ScalarMem tmpPtr e2Poly ⋆ CommonTail)) m5 :=
    sep_mono (fun _ h => scalar_to_region512 hv1Can.1 h) (by fperm hm5_mr)
  have hsd_e2 : ∀ mx, ScalarMem tmpPtr e2Poly mx → mx.inter ro.mem = ∅ := by
    have h1 := sep_inter_empty_split (P := ScalarMem tmpPtr e2Poly)
      (Q := ScalarMem vPtr v1Poly ⋆ CommonTail) (by fperm hm5_mr) hd5
    rw [sep_iff] at h1; obtain ⟨m0x, _, _, _, ⟨hmx0, hdx0⟩, _⟩ := h1
    intro mx hmx
    obtain ⟨bs0, hl0, rfl⟩ := scalar_to_region512 he2Can.1 hmx0
    obtain ⟨bs1, hl1, rfl⟩ := scalar_to_region512 he2Can.1 hmx
    exact At_inter_empty_of_len hdx0 (by omega)
  have hm5_a1 : (ScalarMem vPtr v1Poly ⋆ ScalarMem tmpPtr e2Poly ⋆
      (fun mf => CommonTail mf ∧ mf.inter ro.mem = ∅)) m5 := by
    have h1 : ((ScalarMem vPtr v1Poly ⋆ ScalarMem tmpPtr e2Poly) ⋆ CommonTail) m5 := by
      fperm hm5_mr
    have h2 := sep_inter_empty_split h1 hd5
    have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
  refine wpRoInd_call_m hAdd ⟨v1Poly, e2Poly, fun mf => CommonTail mf ∧ mf.inter ro.mem = ∅,
    hv1Can, he2Can, hm5_a1, fun m6 hm6 => ?_⟩
  let v2Poly := polyAdd v1Poly e2Poly
  have hv2Can : polyCanonical v2Poly := polyAdd_canonical v1Poly e2Poly
  have hm6_join : (ScalarMem vPtr v2Poly ⋆
      (fun mf => (ScalarMem tmpPtr e2Poly ⋆ CommonTail) mf ∧ mf.inter ro.mem = ∅)) m6 := by
    have h1 : ((ScalarMem tmpPtr e2Poly ⋆ (fun mf => CommonTail mf ∧ mf.inter ro.mem = ∅)) ⋆
        ScalarMem vPtr v2Poly) m6 := by fperm hm6
    have hrep : ∀ mf, (ScalarMem tmpPtr e2Poly ⋆
        (fun mr' => CommonTail mr' ∧ mr'.inter ro.mem = ∅)) mf →
        (ScalarMem tmpPtr e2Poly ⋆ CommonTail) mf ∧ mf.inter ro.mem = ∅ := fun mf hmf =>
      sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hsd_e2 mx h⟩) hmf)
    have h2 := sep_mono hrep h1; fperm h2
  obtain ⟨hm6_p, hd6⟩ := mlkem_region_update_inter hm5_a0 hd5
    (fun _ h => scalar_to_region512 hv2Can.1 h) hm6_join
  have hm6_tmpR : (region tmpPtr bsslMlKemScalarBytes ⋆ (ScalarMem vPtr v2Poly ⋆ CommonTail)) m6 :=
    sep_mono (fun _ h => scalar_to_region512 he2Can.1 h) (by fperm hm6_p)
  dsimp only [CommonTail] at hm6_tmpR
  rw [hMsgSplit] at hm6_tmpR
  let RestNoMsg : Mem 64 → Prop :=
    ScalarMem vPtr v2Poly ⋆ VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
    MulcacheMem scPtr (vecMulcache rHat) ⋆ region (outCtPtr + 960#64) 128 ⋆ RestBase ⋆ Eq m_restMsg
  have hm6_d0 : (region tmpPtr bsslMlKemScalarBytes ⋆ (Eq (msg32.At msgPtr) ⋆ RestNoMsg)) m6 := by
    dsimp only [RestNoMsg]; fperm hm6_tmpR
  have hsd_msg : (msg32.At msgPtr).inter ro.mem = ∅ := by
    have h1 := sep_inter_empty_split (P := Eq (msg32.At msgPtr))
      (Q := region tmpPtr bsslMlKemScalarBytes ⋆ RestNoMsg) (by fperm hm6_d0) hd6
    rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
  have hm6_d1 : (region tmpPtr bsslMlKemScalarBytes ⋆ Eq (msg32.At msgPtr) ⋆
      (fun mf => RestNoMsg mf ∧ mf.inter ro.mem = ∅)) m6 := by
    have h1 : ((region tmpPtr bsslMlKemScalarBytes ⋆ Eq (msg32.At msgPtr)) ⋆ RestNoMsg) m6 := by
      fperm hm6_d0
    have h2 := sep_inter_empty_split h1 hd6
    have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
  refine wpRoInd_call_m hDec1 ⟨msg32, fun mf => RestNoMsg mf ∧ mf.inter ro.mem = ∅,
    hmsgL, hm6_d1, fun m7 hm7 => ?_⟩
  have hmsgDecB : polyBound 2 (byteDecode 1 msg32) := byteDecode_bound 1 (Or.inl rfl) msg32
  have hm7_join : (ScalarMem tmpPtr (byteDecode 1 msg32) ⋆
      (fun mf => (Eq (msg32.At msgPtr) ⋆ RestNoMsg) mf ∧ mf.inter ro.mem = ∅)) m7 := by
    have h1 : ((Eq (msg32.At msgPtr) ⋆ (fun mf => RestNoMsg mf ∧ mf.inter ro.mem = ∅)) ⋆
        ScalarMem tmpPtr (byteDecode 1 msg32)) m7 := by fperm hm7
    have hrep : ∀ mf, (Eq (msg32.At msgPtr) ⋆
        (fun mr' => RestNoMsg mr' ∧ mr'.inter ro.mem = ∅)) mf →
        (Eq (msg32.At msgPtr) ⋆ RestNoMsg) mf ∧ mf.inter ro.mem = ∅ := fun mf hmf =>
      sep_inter_empty_join (sep_mono (fun _ h => ⟨h, by subst h; exact hsd_msg⟩) hmf)
    have h2 := sep_mono hrep h1; fperm h2
  obtain ⟨hm7_p, hd7⟩ := mlkem_region_update_inter hm6_d0 hd6
    (fun _ h => scalar_to_region512 hmsgDecB.1 h) hm7_join
  have hm7_mr : (ScalarMem tmpPtr (byteDecode 1 msg32) ⋆
      (ScalarMem vPtr v2Poly ⋆ CommonTail)) m7 := by
    have h1 : ((Eq (msg32.At msgPtr) ⋆ Eq m_restMsg) ⋆
        ScalarMem tmpPtr (byteDecode 1 msg32) ⋆ ScalarMem vPtr v2Poly ⋆
        VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat) ⋆
        region (outCtPtr + 960#64) 128 ⋆ RestBase) m7 := by
      dsimp only [RestNoMsg] at hm7_p; fperm hm7_p
    rw [← hMsgSplit] at h1; dsimp only [CommonTail]; fperm h1
  refine wpRoInd_scalar_map_loop (g := decompress 1) hDecomp hmsgDecB.1
    (fun x idx ml' Q' X' hi hx hq => by
      dsimp only [mlkemDecompressSpec]
      have h1n : (1 : BitVec 32).toNat = 1 := rfl
      have hb := hmsgDecB.2 idx hi
      have hxN : x.toNat = (byteDecode 1 msg32).getD idx 0 := by
        rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨Or.inl h1n, by rw [hxN, h1n]; exact hb, ?_⟩
      rwa [h1n, hxN]) hm7_mr hd7 fun m8 hm8 hd8 => ?_
  let muPoly := polyDecompress 1 (byteDecode 1 msg32)
  have hmuCan : polyCanonical muPoly :=
    polyDecompress_canonical 1 (Or.inl rfl) (byteDecode 1 msg32) hmsgDecB
  have hm8_a0 : (region vPtr bsslMlKemScalarBytes ⋆ (ScalarMem tmpPtr muPoly ⋆ CommonTail)) m8 :=
    sep_mono (fun _ h => scalar_to_region512 hv2Can.1 h) (by fperm hm8)
  have hsd_mu : ∀ mx, ScalarMem tmpPtr muPoly mx → mx.inter ro.mem = ∅ := by
    have h1 := sep_inter_empty_split (P := ScalarMem tmpPtr muPoly)
      (Q := ScalarMem vPtr v2Poly ⋆ CommonTail) hm8 hd8
    rw [sep_iff] at h1; obtain ⟨m0x, _, _, _, ⟨hmx0, hdx0⟩, _⟩ := h1
    intro mx hmx
    obtain ⟨bs0, hl0, rfl⟩ := scalar_to_region512 hmuCan.1 hmx0
    obtain ⟨bs1, hl1, rfl⟩ := scalar_to_region512 hmuCan.1 hmx
    exact At_inter_empty_of_len hdx0 (by omega)
  have hm8_a1 : (ScalarMem vPtr v2Poly ⋆ ScalarMem tmpPtr muPoly ⋆
      (fun mf => CommonTail mf ∧ mf.inter ro.mem = ∅)) m8 := by
    have h1 : ((ScalarMem vPtr v2Poly ⋆ ScalarMem tmpPtr muPoly) ⋆ CommonTail) m8 := by
      fperm hm8
    have h2 := sep_inter_empty_split h1 hd8
    have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
  refine wpRoInd_call_m hAdd ⟨v2Poly, muPoly, fun mf => CommonTail mf ∧ mf.inter ro.mem = ∅,
    hv2Can, hmuCan, hm8_a1, fun m9 hm9 => ?_⟩
  let v3Poly := polyAdd v2Poly muPoly
  have hv3Can : polyCanonical v3Poly := polyAdd_canonical v2Poly muPoly
  have hm9_join : (ScalarMem vPtr v3Poly ⋆
      (fun mf => (ScalarMem tmpPtr muPoly ⋆ CommonTail) mf ∧ mf.inter ro.mem = ∅)) m9 := by
    have h1 : ((ScalarMem tmpPtr muPoly ⋆ (fun mf => CommonTail mf ∧ mf.inter ro.mem = ∅)) ⋆
        ScalarMem vPtr v3Poly) m9 := by fperm hm9
    have hrep : ∀ mf, (ScalarMem tmpPtr muPoly ⋆
        (fun mr' => CommonTail mr' ∧ mr'.inter ro.mem = ∅)) mf →
        (ScalarMem tmpPtr muPoly ⋆ CommonTail) mf ∧ mf.inter ro.mem = ∅ := fun mf hmf =>
      sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hsd_mu mx h⟩) hmf)
    have h2 := sep_mono hrep h1; fperm h2
  obtain ⟨hm9_p, hd9⟩ := mlkem_region_update_inter hm8_a0 hd8
    (fun _ h => scalar_to_region512 hv3Can.1 h) hm9_join
  refine wpRoInd_scalar_map_loop (g := compress 4) hComp hv3Can.1
    (fun x idx ml' Q' X' hi hx hq => by
      dsimp only [mlkemCompressSpec]
      have h4n : (4 : BitVec 32).toNat = 4 := rfl
      have hb := hv3Can.2 idx hi
      have hxN : x.toNat = v3Poly.getD idx 0 := by
        rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : mlkemQ = 3329 := rfl; omega)]
      refine ⟨Or.inr (Or.inl h4n), by rw [hxN]; exact hb, ?_⟩
      rwa [h4n, hxN]) hm9_p hd9 fun m10 hm10 hd10 => ?_
  let vComp := polyCompress 4 v3Poly
  have hvCompB : polyBound 16 vComp := polyCompress_bound 4 v3Poly hv3Can.1
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  let RestE4 : Mem 64 → Prop :=
    ScalarMem vPtr vComp ⋆ ScalarMem tmpPtr muPoly ⋆ VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
    MulcacheMem scPtr (vecMulcache rHat) ⋆ RestBase ⋆ Eq mr
  let RestE4_2 : Mem 64 → Prop :=
    ScalarMem tmpPtr muPoly ⋆ VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆
    MulcacheMem scPtr (vecMulcache rHat) ⋆ RestBase ⋆ Eq mr
  have hm10_e0 : (region (outCtPtr + 960#64) 128 ⋆ RestE4) m10 := by
    dsimp only [CommonTail, RestE4] at hm10 ⊢; fperm hm10
  have hsd_vc : ∀ mx, ScalarMem vPtr vComp mx → mx.inter ro.mem = ∅ := by
    have h1 := sep_inter_empty_split (P := ScalarMem vPtr vComp)
      (Q := ScalarMem tmpPtr muPoly ⋆ CommonTail) hm10 hd10
    rw [sep_iff] at h1; obtain ⟨m0x, _, _, _, ⟨hmx0, hdx0⟩, _⟩ := h1
    intro mx hmx
    obtain ⟨bs0, hl0, rfl⟩ := scalar_to_region512 hvCompB.1 hmx0
    obtain ⟨bs1, hl1, rfl⟩ := scalar_to_region512 hvCompB.1 hmx
    exact At_inter_empty_of_len hdx0 (by omega)
  have hm10_e1 : (region (outCtPtr + 960#64) 128 ⋆ ScalarMem vPtr vComp ⋆
      (fun mf => RestE4_2 mf ∧ mf.inter ro.mem = ∅)) m10 := by
    have h1 : ((region (outCtPtr + 960#64) 128 ⋆ ScalarMem vPtr vComp) ⋆ RestE4_2) m10 := by
      dsimp only [RestE4, RestE4_2] at hm10_e0 ⊢; fperm hm10_e0
    have h2 := sep_inter_empty_split h1 hd10
    have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
  refine wpRoInd_call_m hEnc4 ⟨vComp, fun mf => RestE4_2 mf ∧ mf.inter ro.mem = ∅,
    hvCompB, by dsimp only [Arg.val]; rw [show (960 : BitVec 64) = 960#64 from rfl]; exact hm10_e1,
    fun m11 hm11 => ?_⟩
  dsimp only [Arg.val] at hm11; rw [show (960 : BitVec 64) = 960#64 from rfl] at hm11
  have hm11_join : (Eq ((byteEncode 4 vComp).At (outCtPtr + 960#64)) ⋆
      (fun mf => RestE4 mf ∧ mf.inter ro.mem = ∅)) m11 := by
    have h1 : ((ScalarMem vPtr vComp ⋆ (fun mf => RestE4_2 mf ∧ mf.inter ro.mem = ∅)) ⋆
        Eq ((byteEncode 4 vComp).At (outCtPtr + 960#64))) m11 := by fperm hm11
    have hrep : ∀ mf, (ScalarMem vPtr vComp ⋆
        (fun mr' => RestE4_2 mr' ∧ mr'.inter ro.mem = ∅)) mf →
        RestE4 mf ∧ mf.inter ro.mem = ∅ := by
      intro mf hmf
      have h2 := sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hsd_vc mx h⟩) hmf)
      exact ⟨by dsimp only [RestE4, RestE4_2] at h2 ⊢; fperm h2.1, h2.2⟩
    have h2 := sep_mono hrep h1; fperm h2
  obtain ⟨hm11_p, hd11⟩ := mlkem_region_update_inter hm10_e0 hd10
    (fun _ (h : Eq ((byteEncode 4 vComp).At (outCtPtr + 960#64)) _) =>
      ⟨_, byteEncode_len 4 _ (by decide), h.symm⟩) hm11_join
  have hm11_regs : (region vPtr bsslMlKemScalarBytes ⋆ region tmpPtr bsslMlKemScalarBytes ⋆
      Eq ((byteEncode 4 vComp).At (outCtPtr + 960#64)) ⋆
      VecMem pubPtr t ⋆ VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat) ⋆
      RestBase ⋆ Eq mr) m11 := by
    have h1 := sep_mono (fun _ h => scalar_to_region512 hvCompB.1 h)
      (by dsimp only [RestE4] at hm11_p; fperm hm11_p)
    have h2 := sep_mono (fun _ h => scalar_to_region512 hmuCan.1 h) (by fperm h1)
    fperm h2
  exact hk m11 hm11_regs hd11

/-! ## 2. Main Proof: `mlkem_encrypt_cpa_wp` -/

/-- WP soundness proof for `mlkem_encrypt_cpa` against `mlkemEncryptCpaSpec`. -/
public theorem mlkem_encrypt_cpa_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCbd : Γ.Has "mlkem_cbd_eta2_prf" (mlkemCbdEta2PrfSpec ro))
    (hNtt : Γ.Has "bssl_mlkem_scalar_ntt" (bsslMlkemScalarNttSpec ro))
    (hMc : Γ.Has "mlkem_vec_mulcache_compute" (mlkemVecMulcacheComputeSpec ro))
    (hMatMul : Γ.Has "mlkem_matrix_mult" mlkemMatrixMultSpec)
    (hInvNtt : Γ.Has "bssl_mlkem_scalar_inverse_ntt" (bsslMlkemScalarInverseNttSpec ro))
    (hAdd : Γ.Has "mlkem_scalar_add" mlkemScalarAddSpec)
    (hComp : Γ.Has "mlkem_compress" mlkemCompressSpec)
    (hEnc10 : Γ.Has "mlkem_scalar_encode_10" mlkemScalarEncode10Spec)
    (hInner : Γ.Has "mlkem_scalar_inner_product" mlkemScalarInnerProductSpec)
    (hDec1 : Γ.Has "mlkem_scalar_decode_1" mlkemScalarDecode1Spec)
    (hDecomp : Γ.Has "mlkem_decompress" mlkemDecompressSpec)
    (hEnc4 : Γ.Has "mlkem_scalar_encode_4" mlkemScalarEncode4Spec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, mlkemEncryptCpaSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_encrypt_cpa_body xs m Q X := by
  rintro ⟨outCtPtr, pubPtr, msgPtr, randPtr, ⟨⟩⟩ m Q X
    ⟨ek, msg32, rand32, ct, t, rho, pkHash, mat, R,
      hPubMatch, hmsgL, hrandL, hencRef, hro, hd0, hm0, hMsgRead, hRandRead, hQ⟩
  -- Unpack kpkeEncrypt + bridge matA (FIPS 203) ↔ mat (BoringSSL transpose)
  have htCan : vecCanonical t := vecByteDecode12Checked_canonical hPubMatch.2.1
  have hmatCan : matCanonical mat := expandMatrixABssl_canonical hPubMatch.2.2.2.2
  obtain ⟨matA, hexpA, _, hmatEq⟩ :=
    (expandMatrixA_iff_expandMatrixABssl rho).2 mat hPubMatch.2.2.2.2
  unfold kpkeEncrypt at hencRef
  simp only [hPubMatch.1, hmsgL, hrandL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hPubMatch.2.1] at hencRef
  rw [← hPubMatch.2.2.1, hexpA] at hencRef
  simp only [Option.some.injEq] at hencRef
  subst hencRef
  -- Focus the concrete frame memory mr satisfying R mr, and split Eq mr on demand for rand32/msg32!
  have hm0_r : ((region outCtPtr mlkem768CtBytes ⋆ MlKemPubMem pubPtr t rho pkHash mat) ⋆ R) m := by
    fperm hm0
  rw [sep_iff] at hm0_r
  obtain ⟨m_own, mr, hmEq, hdjR, hm_own, hRmr⟩ := hm0_r
  have hm0_eq : (region outCtPtr mlkem768CtBytes ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq mr) m :=
    by
    have h1 := sep_iff.mpr ⟨m_own, mr, hmEq, hdjR, hm_own, rfl⟩; fperm h1
  obtain ⟨m_restMsg, hMsgSplit⟩ := eq_mem_split_readable (hMsgRead mr hRmr)
  obtain ⟨m_restRand, hRandSplit⟩ := eq_mem_split_readable (hRandRead mr hRmr)
  unfold Func.wpRoInd mlkem_encrypt_cpa_body
  dsimp only
  -- 5 stackallocs (> 256 B -> all 1-line wpRoInd_zero_mem_loop!)
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun secPtr bsSec _ hbsSecL
    hbsSecDisj m_sec hm_sec doneSec hDoneSec => ?_
  obtain ⟨hm_sec0, hd_sec0⟩ := stackalloc_region_disj hbsSecL hd0 hbsSecDisj hm_sec
  refine wpRoInd_zero_mem_loop 1536 (by decide) hm_sec0 hd_sec0 fun m_sec1 hm_sec1 hd_sec1 => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun scPtr bsSc _ hbsScL
    hbsScDisj m_sc hm_sc doneSc hDoneSc => ?_
  obtain ⟨hm_sc0, hd_sc0⟩ := stackalloc_region_disj hbsScL hd_sec1 hbsScDisj hm_sc
  refine wpRoInd_zero_mem_loop 768 (by decide) hm_sc0 hd_sc0 fun m_sc1 hm_sc1 hd_sc1 => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun uPtr bsU _ hbsUL
    hbsUDisj m_u hm_u doneU hDoneU => ?_
  obtain ⟨hm_u0, hd_u0⟩ := stackalloc_region_disj hbsUL hd_sc1 hbsUDisj hm_u
  refine wpRoInd_zero_mem_loop 1536 (by decide) hm_u0 hd_u0 fun m_u1 hm_u1 hd_u1 => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun vPtr bsV _ hbsVL
    hbsVDisj m_v hm_v doneV hDoneV => ?_
  obtain ⟨hm_v0, hd_v0⟩ := stackalloc_region_disj hbsVL hd_u1 hbsVDisj hm_v
  refine wpRoInd_zero_mem_loop 512 (by decide) hm_v0 hd_v0 fun m_v1 hm_v1 hd_v1 => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun tmpPtr bsTmp _ hbsTmpL
    hbsTmpDisj m_tmp hm_tmp doneTmp hDoneTmp => ?_
  obtain ⟨hm_tmp0, hd_tmp0⟩ := stackalloc_region_disj hbsTmpL hd_v1 hbsTmpDisj hm_tmp
  refine wpRoInd_zero_mem_loop 512 (by decide) hm_tmp0 hd_tmp0 fun m0 hm0_tmp hd0_tmp => ?_
  have hm0_all : (region secPtr bsslMlKemVecBytes ⋆ region scPtr bsslMlKemMulcacheBytes ⋆
      region uPtr bsslMlKemVecBytes ⋆ region vPtr bsslMlKemScalarBytes ⋆
      region tmpPtr bsslMlKemScalarBytes ⋆ region outCtPtr mlkem768CtBytes ⋆
      MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq mr) m0 := by
    rw [sep_iff] at hm0_tmp; obtain ⟨mtmp, mv1, rfl, hdj5, hrtmp, rfl⟩ := hm0_tmp
    rw [sep_iff] at hm_v1; obtain ⟨mv, mu1, rfl, hdj4, hrv, rfl⟩ := hm_v1
    rw [sep_iff] at hm_u1; obtain ⟨mu, msc1, rfl, hdj3, hru, rfl⟩ := hm_u1
    rw [sep_iff] at hm_sc1; obtain ⟨msc, msec1, rfl, hdj2, hrsc, rfl⟩ := hm_sc1
    rw [sep_iff] at hm_sec1; obtain ⟨msec, mm, rfl, hdj1, hrsec, rfl⟩ := hm_sec1
    have h1 := sep_iff.mpr ⟨msec, m, rfl, hdj1, hrsec, hm0_eq⟩
    have h2 := sep_iff.mpr ⟨msc, msec.union m, rfl, hdj2, hrsc, h1⟩
    have h3 := sep_iff.mpr ⟨mu, msc.union (msec.union m), rfl, hdj3, hru, h2⟩
    have h4 := sep_iff.mpr ⟨mv, mu.union (msc.union (msec.union m)), rfl, hdj4, hrv, h3⟩
    have h5 :=
      sep_iff.mpr ⟨mtmp, mv.union (mu.union (msc.union (msec.union m))), rfl, hdj5, hrtmp, h4⟩
    fperm h5
  -- Loop 1: secret.v[i] = ntt(cbd(rand32, i)) -> rHat
  let rHat : PolyVec :=
    vecNtt ((List.range mlkemK).map fun i => samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat i)))
  have hvec3 : ∀ (a b c : Poly), polyCanonical a → polyCanonical b → polyCanonical c →
      vecCanonical [a, b, c] := fun a b c ha hb hc => by
    refine ⟨rfl, fun r hr => ?_⟩
    have hk : mlkemK = 3 := rfl
    have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hrHatCan : vecCanonical rHat := by
    dsimp only [rHat, vecNtt]
    simp only [mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil]
    exact hvec3 _ _ _ (ntt_canonical _) (ntt_canonical _) (ntt_canonical _)
  let Loop1Base : Mem 64 → Prop :=
    region scPtr bsslMlKemMulcacheBytes ⋆ region uPtr bsslMlKemVecBytes ⋆
    region vPtr bsslMlKemScalarBytes ⋆ region tmpPtr bsslMlKemScalarBytes ⋆
    region outCtPtr mlkem768CtBytes ⋆ MlKemPubMem pubPtr t rho pkHash mat
  refine wpRoInd_encrypt_sec_loop (RestBase := Loop1Base) hCbd hNtt hrandL hro hRandSplit
    (by dsimp only [Loop1Base]; fperm hm0_all) hd0_tmp fun ml hmSec hdl => ?_
  -- Step 2: mlkem_vec_mulcache_compute(&scache, &secret)
  refine wpRoInd_call_m hMc ⟨rHat,
    region uPtr bsslMlKemVecBytes ⋆ region vPtr bsslMlKemScalarBytes ⋆
      region tmpPtr bsslMlKemScalarBytes ⋆ region outCtPtr mlkem768CtBytes ⋆
      MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq mr,
    hrHatCan, hro.1, hdl, by dsimp only [Loop1Base] at hmSec; fperm hmSec,
    fun m1 hm1 hd1 => ?_⟩
  -- Step 3: mlkem_matrix_mult(&u, &pub->m, &secret, &scache, 0u)
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  let RestMM : Mem 64 → Prop :=
    MatMem (pubPtr + 1600#64) mat ⋆ VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat) ⋆
    VecMem pubPtr t ⋆ Eq (rho.At (pubPtr + 1536#64)) ⋆ Eq (pkHash.At (pubPtr + 1568#64)) ⋆
    region vPtr bsslMlKemScalarBytes ⋆ region tmpPtr bsslMlKemScalarBytes ⋆
    region outCtPtr mlkem768CtBytes ⋆ Eq mr
  let RestMM2 : Mem 64 → Prop :=
    VecMem pubPtr t ⋆ Eq (rho.At (pubPtr + 1536#64)) ⋆ Eq (pkHash.At (pubPtr + 1568#64)) ⋆
    region vPtr bsslMlKemScalarBytes ⋆ region tmpPtr bsslMlKemScalarBytes ⋆
    region outCtPtr mlkem768CtBytes ⋆ Eq mr
  have hm1_mm0 : (region uPtr bsslMlKemVecBytes ⋆ RestMM) m1 := by
    dsimp only [MlKemPubMem, RestMM] at hm1 ⊢; fperm hm1
  have hdisj_mm : ∀ mx, (MatMem (pubPtr + 1600#64) mat ⋆ VecMem secPtr rHat ⋆
      MulcacheMem scPtr (vecMulcache rHat)) mx → mx.inter ro.mem = ∅ :=
    disj_ro_of_regions3 (p1 := pubPtr + 1600#64) (p2 := secPtr) (p3 := scPtr)
      (n1 := bsslMlKemMatBytes) (n2 := bsslMlKemVecBytes) (n3 := bsslMlKemMulcacheBytes)
      (by dsimp only [RestMM, RestMM2] at hm1_mm0 ⊢; fperm hm1_mm0 :
        ((MatMem (pubPtr + 1600#64) mat ⋆ VecMem secPtr rHat ⋆
          MulcacheMem scPtr (vecMulcache rHat)) ⋆
          (region uPtr bsslMlKemVecBytes ⋆ RestMM2)) m1) hd1 fun my hmy => by
      have h1 := sep_mono (fun _ h => mat_to_region4608 hmatCan h) (by fperm hmy)
      have h2 := sep_mono (fun _ h => vec_to_region1536 (hrHatCan.2 0 (by decide)).1
        (hrHatCan.2 1 (by decide)).1 (hrHatCan.2 2 (by decide)).1 h) (by fperm h1)
      have h3 := sep_mono (fun _ h => vecMulcache_to_region768 h) (by fperm h2)
      fperm h3
  have hm1_mm1 : (region uPtr bsslMlKemVecBytes ⋆ MatMem (pubPtr + 1600#64) mat ⋆
      VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat) ⋆
      (fun mf => RestMM2 mf ∧ mf.inter ro.mem = ∅)) m1 := by
    have h1 : ((region uPtr bsslMlKemVecBytes ⋆ MatMem (pubPtr + 1600#64) mat ⋆
        VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat)) ⋆ RestMM2) m1 := by
      dsimp only [RestMM, RestMM2] at hm1_mm0 ⊢; fperm hm1_mm0
    have h2 := sep_inter_empty_split h1 hd1
    have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
  refine wpRoInd_call_m hMatMul ⟨mat, rHat, fun mf => RestMM2 mf ∧ mf.inter ro.mem = ∅,
    hmatCan, hrHatCan,
    by dsimp only [Arg.val]; rw [show (1600 : BitVec 64) = 1600#64 from rfl]; exact hm1_mm1,
    fun m2 hm2 => ?_⟩
  dsimp only [Arg.val] at hm2; rw [show (1600 : BitVec 64) = 1600#64 from rfl] at hm2
  have htr0 : (BitVec.setWidth 8 (0 : BitVec 32) = 0#8) = True := by decide
  simp only [htr0, ↓reduceIte] at hm2
  rw [← hmatEq] at hm2
  let uNttVec := matTransVecMulNTT matA rHat
  have huNttCan : vecCanonical uNttVec := by
    refine ⟨by simp [uNttVec, matTransVecMulNTT, mlkemK], fun r hr => ?_⟩
    dsimp only [uNttVec, matTransVecMulNTT, vecInnerProdNTT]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by exact hr : r < mlkemK), Option.map_some, Option.getD_some]
    simp only [mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons, List.foldl_nil]
    exact polyAdd_canonical _ _
  have hm2_join : (VecMem uPtr uNttVec ⋆ (fun mf => RestMM mf ∧ mf.inter ro.mem = ∅)) m2 := by
    have h1 : (((MatMem (pubPtr + 1600#64) mat ⋆ VecMem secPtr rHat ⋆
        MulcacheMem scPtr (vecMulcache rHat)) ⋆ (fun mf => RestMM2 mf ∧ mf.inter ro.mem = ∅)) ⋆
        VecMem uPtr uNttVec) m2 := by fperm hm2
    have hrep : ∀ mf, ((MatMem (pubPtr + 1600#64) mat ⋆ VecMem secPtr rHat ⋆
        MulcacheMem scPtr (vecMulcache rHat)) ⋆ (fun mr' => RestMM2 mr' ∧
          mr'.inter ro.mem = ∅)) mf →
        RestMM mf ∧ mf.inter ro.mem = ∅ := by
      intro mf hmf
      have h2 := sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hdisj_mm mx h⟩) hmf)
      exact ⟨by dsimp only [RestMM, RestMM2] at h2 ⊢; fperm h2.1, h2.2⟩
    have h2 := sep_mono hrep h1; fperm h2
  obtain ⟨hm2_p, hd2⟩ := mlkem_region_update_inter hm1_mm0 hd1
    (fun _ h => vec_to_region1536 (huNttCan.2 0 (by decide)).1
      (huNttCan.2 1 (by decide)).1 (huNttCan.2 2 (by decide)).1 h) hm2_join
  -- Loop 2: u.v[i] -> invNtt + cbd(3+i) + add + compress 10 + encode_10
  dsimp only [RestMM] at hm2_p
  rw [region_ct_split outCtPtr] at hm2_p
  let ULoopBase : Mem 64 → Prop :=
    region vPtr bsslMlKemScalarBytes ⋆ region (outCtPtr + 960#64) 128 ⋆
    MatMem (pubPtr + 1600#64) mat ⋆ VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat) ⋆
    VecMem pubPtr t ⋆ Eq (rho.At (pubPtr + 1536#64)) ⋆ Eq (pkHash.At (pubPtr + 1568#64))
  refine wpRoInd_encrypt_u_loop (RestBase := ULoopBase) hInvNtt hCbd hAdd hComp hEnc10
    huNttCan hrandL hro hRandSplit (by dsimp only [ULoopBase]; fperm hm2_p) hd2
    fun ml2 hmUreg hdl2 => ?_
  let uCompPoly (r : Nat) : Poly :=
    polyCompress 10 (polyAdd (invNtt (uNttVec.getD r polyZero))
      (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (3 + r)))))
  -- Phase 3 (Steps 4-12): v inner_product + invNtt + cbd6 + add + decode1 + decompress1 + add +
  -- compress4 + encode4
  let VBase : Mem 64 → Prop :=
    region uPtr bsslMlKemVecBytes ⋆
    Eq ((byteEncode 10 (uCompPoly 0)).At outCtPtr) ⋆
    Eq ((byteEncode 10 (uCompPoly 1)).At (outCtPtr + 320#64)) ⋆
    Eq ((byteEncode 10 (uCompPoly 2)).At (outCtPtr + 640#64)) ⋆
    MatMem (pubPtr + 1600#64) mat ⋆ Eq (rho.At (pubPtr + 1536#64)) ⋆
    Eq (pkHash.At (pubPtr + 1568#64))
  refine wpRoInd_encrypt_v_phase (RestBase := VBase) hInner hInvNtt hCbd hAdd hDec1 hDecomp
    hComp hEnc4 htCan hrHatCan hmsgL hrandL hro hMsgSplit hRandSplit
    (by dsimp only [ULoopBase, VBase, uCompPoly] at hmUreg ⊢; fperm hmUreg) hdl2
    fun m11 hm11_p hd11 => ?_
  let v3Poly := polyAdd
    (polyAdd (invNtt (vecInnerProdNTT t rHat))
      (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (2 * mlkemK)))))
    (polyDecompress 1 (byteDecode 1 msg32))
  let vComp := polyCompress 4 v3Poly
  -- Recombine ct = c1 ++ c2 at outCtPtr
  let ctTarget :=
    vecByteEncode mlkemDu (vecCompress mlkemDu
      (vecAdd (vecInvNtt (matTransVecMulNTT matA rHat))
        ((List.range mlkemK).map fun i =>
          samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (mlkemK + i)))))) ++
    byteEncode mlkemDv (polyCompress mlkemDv v3Poly)
  have hctAt : Eq (ctTarget.At outCtPtr) =
      (Eq ((byteEncode 10 (uCompPoly 0)).At outCtPtr) ⋆
        Eq ((byteEncode 10 (uCompPoly 1)).At (outCtPtr + 320#64)) ⋆
        Eq ((byteEncode 10 (uCompPoly 2)).At (outCtPtr + 640#64)) ⋆
        Eq ((byteEncode 4 vComp).At (outCtPtr + 960#64))) := by
    let c0 := byteEncode 10 (uCompPoly 0)
    let c1 := byteEncode 10 (uCompPoly 1)
    let c2 := byteEncode 10 (uCompPoly 2)
    let c3 := byteEncode 4 vComp
    have hl0 : c0.length = 320 := byteEncode_len 10 _ (by decide)
    have hl1 : c1.length = 320 := byteEncode_len 10 _ (by decide)
    have hl2 : c2.length = 320 := byteEncode_len 10 _ (by decide)
    have hl3 : c3.length = 128 := byteEncode_len 4 _ (by decide)
    have hdef : ctTarget = c0 ++ (c1 ++ (c2 ++ c3)) := by
      have hopt : ∀ r < 3, (Option.map invNtt uNttVec[r]?).getD polyZero =
          invNtt (uNttVec[r]?.getD polyZero) := fun r hr => by
        rw [List.getElem?_eq_getElem (by rw [huNttCan.1]; exact hr)]; rfl
      dsimp only [ctTarget, c0, c1, c2, c3, uCompPoly, vComp, uNttVec,
        vecByteEncode, vecCompress, vecAdd, vecInvNtt, mlkemDu, mlkemDv, mlkemK] at hopt ⊢
      rw [show List.range 3 = [0, 1, 2] from rfl]
      simp [List.append_assoc, hopt 0 (by decide), hopt 1 (by decide), hopt 2 (by decide)]
    have ha1 := Mem.At_append_sep c2 c3 (outCtPtr + 640#64) (by omega)
    have ha2 := Mem.At_append_sep c1 (c2 ++ c3) (outCtPtr + 320#64)
      (by rw [List.length_append]; omega)
    have ha3 := Mem.At_append_sep c0 (c1 ++ (c2 ++ c3)) outCtPtr
      (by rw [List.length_append, List.length_append]; omega)
    rw [hl2, BitVec.add_assoc, show (640#64 : BitVec 64) + 320#64 = 960#64 from rfl] at ha1
    rw [hl1, BitVec.add_assoc, show (320#64 : BitVec 64) + 320#64 = 640#64 from rfl] at ha2
    rw [hl0] at ha3
    rw [hdef, ha3, ha2, ha1]; simp only [sep_assoc]; rfl
  let FinalOut : Mem 64 → Prop :=
    Eq (ctTarget.At outCtPtr) ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq mr
  have hm11_regs : (region secPtr 1536 ⋆ region scPtr 768 ⋆ region uPtr 1536 ⋆
      region vPtr 512 ⋆ region tmpPtr 512 ⋆ FinalOut) m11 := by
    have h1 : (VecMem secPtr rHat ⋆ MulcacheMem scPtr (vecMulcache rHat) ⋆
        region uPtr bsslMlKemVecBytes ⋆ region vPtr bsslMlKemScalarBytes ⋆
        region tmpPtr bsslMlKemScalarBytes ⋆
        (Eq ((byteEncode 10 (uCompPoly 0)).At outCtPtr) ⋆
          Eq ((byteEncode 10 (uCompPoly 1)).At (outCtPtr + 320#64)) ⋆
          Eq ((byteEncode 10 (uCompPoly 2)).At (outCtPtr + 640#64)) ⋆
          Eq ((byteEncode 4 vComp).At (outCtPtr + 960#64))) ⋆
        MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq mr) m11 := by
      dsimp only [VBase, MlKemPubMem, vComp, v3Poly] at hm11_p ⊢; fperm hm11_p
    rw [← hctAt] at h1
    have ha := sep_mono (fun _ h => vec_to_region1536 (hrHatCan.2 0 (by decide)).1
      (hrHatCan.2 1 (by decide)).1 (hrHatCan.2 2 (by decide)).1 h) (by fperm h1)
    have hb := sep_mono (fun _ h => vecMulcache_to_region768 h) (by fperm ha)
    dsimp only [FinalOut, bsslMlKemVecBytes, bsslMlKemMulcacheBytes, bsslMlKemScalarBytes] at hb ⊢
    fperm hb
  -- 5× bssl_memzero_u8(&secret, 1536), (&scache, 768), (&u, 1536), (&v, 512), (&tmp, 512)
  refine wpRoInd_memzero_region hZero 1536 (by decide)
    (by fperm hm11_regs : (region secPtr 1536 ⋆ (region scPtr 768 ⋆ region uPtr 1536 ⋆
      region vPtr 512 ⋆ region tmpPtr 512 ⋆ FinalOut)) m11) hd11 fun m12 hm12 hd12 => ?_
  refine wpRoInd_memzero_region hZero 768 (by decide)
    (by fperm hm12 : (region scPtr 768 ⋆ (region secPtr 1536 ⋆ region uPtr 1536 ⋆
      region vPtr 512 ⋆ region tmpPtr 512 ⋆ FinalOut)) m12) hd12 fun m13 hm13 hd13 => ?_
  refine wpRoInd_memzero_region hZero 1536 (by decide)
    (by fperm hm13 : (region uPtr 1536 ⋆ (region secPtr 1536 ⋆ region scPtr 768 ⋆
      region vPtr 512 ⋆ region tmpPtr 512 ⋆ FinalOut)) m13) hd13 fun m14 hm14 hd14 => ?_
  refine wpRoInd_memzero_region hZero 512 (by decide)
    (by fperm hm14 : (region vPtr 512 ⋆ (region secPtr 1536 ⋆ region scPtr 768 ⋆
      region uPtr 1536 ⋆ region tmpPtr 512 ⋆ FinalOut)) m14) hd14 fun m15 hm15 hd15 => ?_
  refine wpRoInd_memzero_region hZero 512 (by decide)
    (by fperm hm15 : (region tmpPtr 512 ⋆ (region secPtr 1536 ⋆ region scPtr 768 ⋆
      region uPtr 1536 ⋆ region vPtr 512 ⋆ FinalOut)) m15) hd15 fun m16 hm16 hd16 => ?_
  -- Deallocate 5 stack frames: tmp, v, u, scache, secret
  dsimp only [wpRoInd, vals, Arg.val]
  have hsTmp := sep_inter_empty_split
    (P := FinalOut ⋆ region secPtr 1536 ⋆ region scPtr 768 ⋆ region uPtr 1536 ⋆ region vPtr 512)
    (Q := region tmpPtr 512) (by fperm hm16) hd16
  rw [sep_iff] at hsTmp
  obtain ⟨m_noT, m_t', rfl, hdjT, ⟨hm_noT, hd_noT⟩, ⟨hregT, _⟩⟩ := hsTmp
  refine hDoneTmp () (m_noT.union m_t') ⟨m_noT,
    sep_iff.mpr ⟨m_noT, m_t', rfl, hdjT, rfl, hregT⟩, ?_⟩
  have hsV := sep_inter_empty_split
    (P := FinalOut ⋆ region secPtr 1536 ⋆ region scPtr 768 ⋆ region uPtr 1536)
    (Q := region vPtr 512) (by fperm hm_noT) hd_noT
  rw [sep_iff] at hsV
  obtain ⟨m_noV, m_v', rfl, hdjV, ⟨hm_noV, hd_noV⟩, ⟨hregV, _⟩⟩ := hsV
  refine hDoneV () (m_noV.union m_v') ⟨m_noV,
    sep_iff.mpr ⟨m_noV, m_v', rfl, hdjV, rfl, hregV⟩, ?_⟩
  have hsU := sep_inter_empty_split
    (P := FinalOut ⋆ region secPtr 1536 ⋆ region scPtr 768)
    (Q := region uPtr 1536) (by fperm hm_noV) hd_noV
  rw [sep_iff] at hsU
  obtain ⟨m_noU, m_u', rfl, hdjU, ⟨hm_noU, hd_noU⟩, ⟨hregU, _⟩⟩ := hsU
  refine hDoneU () (m_noU.union m_u') ⟨m_noU,
    sep_iff.mpr ⟨m_noU, m_u', rfl, hdjU, rfl, hregU⟩, ?_⟩
  have hsSc := sep_inter_empty_split (P := FinalOut ⋆ region secPtr 1536)
    (Q := region scPtr 768) (by fperm hm_noU) hd_noU
  rw [sep_iff] at hsSc
  obtain ⟨m_noSc, m_sc', rfl, hdjSc, ⟨hm_noSc, hd_noSc⟩, ⟨hregSc, _⟩⟩ := hsSc
  refine hDoneSc () (m_noSc.union m_sc') ⟨m_noSc,
    sep_iff.mpr ⟨m_noSc, m_sc', rfl, hdjSc, rfl, hregSc⟩, ?_⟩
  have hsSec := sep_inter_empty_split (P := FinalOut) (Q := region secPtr 1536)
    (by fperm hm_noSc) hd_noSc
  rw [sep_iff] at hsSec
  obtain ⟨m_out, m_s', rfl, hdjS, ⟨hm_out, hd_out⟩, ⟨hregS, _⟩⟩ := hsSec
  refine hDoneSec () (m_out.union m_s') ⟨m_out,
    sep_iff.mpr ⟨m_out, m_s', rfl, hdjS, rfl, hregS⟩, ?_⟩
  have hm_outR : (Eq (ctTarget.At outCtPtr) ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆ R) m_out := by
    have h1 : (Eq mr ⋆ (Eq (ctTarget.At outCtPtr) ⋆ MlKemPubMem pubPtr t rho pkHash mat)) m_out :=
      by
      dsimp only [FinalOut] at hm_out; fperm hm_out
    have h2 := sep_mono (fun _ (h : Eq mr _) => by subst h; exact hRmr) h1
    fperm h2
  exact hQ m_out hm_outR hd_out

#assert_std3 mlkem_encrypt_cpa_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
