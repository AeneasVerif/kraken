/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `bssl_keccak_init`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

private theorem region240_split_keccak (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 240 ⋆ R) m) :
    ∃ (st0 : List (BitVec 64)) (c0 p0 : BitVec 32) (r0 rt0 a0 s0 : BitVec 64),
      st0.length = 25 ∧
      (array64 p st0 ⋆ cell (t := i32) (p + 200#64) c0 ⋆ cell (t := i32) (p + 204#64) p0 ⋆
        cell64 (p + 208#64) r0 ⋆ cell64 (p + 216#64) rt0 ⋆
        cell64 (p + 224#64) a0 ⋆ cell64 (p + 232#64) s0 ⋆ R) m := by
  have hsp : region p 240 =
      (region p 200 ⋆ region (p + 200#64) 4 ⋆ region (p + 204#64) 4 ⋆
        region (p + 208#64) 8 ⋆ region (p + 216#64) 8 ⋆
        region (p + 224#64) 8 ⋆ region (p + 232#64) 8) := by
    rw [show (240 : Nat) = 200 + (4 + (4 + (8 + (8 + (8 + 8))))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide)]
    simp only [BitVec.add_assoc]
    rw [show (200#64 : BitVec 64) + 4#64 = 204#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + 4#64) = 208#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + (4#64 + 8#64)) = 216#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + (4#64 + (8#64 + 8#64))) = 224#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + (4#64 + (8#64 + (8#64 + 8#64)))) = 232#64 from rfl]
    simp only [sep_assoc]
  rw [hsp] at hm
  obtain ⟨st0, hm1'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array64_len 25 (by decide) h) (by fperm hm))
  obtain ⟨hstL, hm1⟩ := sep_pure_l.mp hm1'
  obtain ⟨c0, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_cell_bits (a := p + 200#64) (b := 4) h) (by fperm hm1))
  obtain ⟨p0, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_cell_bits (a := p + 204#64) (b := 4) h) (by fperm hm2))
  obtain ⟨r0, hm4⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_cell_bits (a := p + 208#64) (b := 8) h) (by fperm hm3))
  obtain ⟨rt0, hm5⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_cell_bits (a := p + 216#64) (b := 8) h) (by fperm hm4))
  obtain ⟨a0, hm6⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_cell_bits (a := p + 224#64) (b := 8) h) (by fperm hm5))
  obtain ⟨s0, hm7⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_cell_bits (a := p + 232#64) (b := 8) h) (by fperm hm6))
  exact ⟨st0, c0, p0, r0, rt0, a0, s0, hstL, by
    have hfin : (array64 p st0 ⋆ cell (t := .bits 32) (p + 200#64) c0 ⋆
      cell (t := .bits 32) (p + 204#64) p0 ⋆ cell (t := .bits 64) (p + 208#64) r0 ⋆
      cell (t := .bits 64) (p + 216#64) rt0 ⋆ cell (t := .bits 64) (p + 224#64) a0 ⋆
      cell (t := .bits 64) (p + 232#64) s0 ⋆ R) m := by fperm hm7
    exact hfin⟩

private theorem keccak_init_fill_body {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {ctxPtr cap reqOut : BitVec 64} {cfg : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hcap : 200#64 - cap = BitVec.ofNat 64 (keccakRateBytes cfg.toNat))
    (hreq : reqOut = BitVec.ofNat 64 (keccakReqOutLen cfg.toNat))
    (_hcfg : keccakConfigValid cfg.toNat = true)
    (hm : (region ctxPtr bsslKeccakCtxBytes ⋆ R) m)
    (hQ : ∀ m', (BsslKeccakAbsorbCtxMem cfg.toNat [] ctxPtr ⋆ R) m' → Q (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]]) (fun Js => .cons (fun idx =>
        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl,
                args := (.var idx.1, .imm 25#64, ()) } fun c =>
        .jnz (.var c.1)
          (.let_ { sig := [i64, i64], code := .mul i64, args := (.var idx.1, .imm 8#64, ()) }
            fun off =>
           .let_ { sig := [i64, i64], code := .add i64, args := (.var ctxPtr, .var off.1, ()) }
            fun a =>
           .store (t := i64) (.imm 0#64) (.var a.1)
            (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 1#32, ()) } fun s1 =>
             .let_ { sig := [i64, i64], code := .add i64, args := (.var idx.1, .var s1.1, ()) }
              fun i1 => .jump Js.1 (.var i1.1, ())))
          (.let_ { sig := [i64, i64], code := .add i64, args := (.var ctxPtr, .imm 200#64, ()) }
            fun p0 => .store (t := i32) (.var cfg) (.var p0.1)
           (.let_ { sig := [i64, i64], code := .add i64, args := (.var ctxPtr, .imm 204#64, ()) }
            fun p1 => .store (t := i32) (.imm 0#32) (.var p1.1)
           (.let_ { sig := [i64, i64], code := .add i64, args := (.var ctxPtr, .imm 208#64, ()) }
            fun p2 => .store (t := i64) (.var reqOut) (.var p2.1)
           (.let_ { sig := [i64, i64], code := .sub i64, args := (.imm 200#64, .var cap, ()) }
            fun rt =>
            .let_ { sig := [i64, i64], code := .add i64, args := (.var ctxPtr, .imm 216#64, ()) }
            fun p3 => .store (t := i64) (.var rt.1) (.var p3.1)
           (.let_ { sig := [i64, i64], code := .add i64, args := (.var ctxPtr, .imm 224#64, ()) }
            fun p4 => .store (t := i64) (.imm 0#64) (.var p4.1)
           (.let_ { sig := [i64, i64], code := .add i64, args := (.var ctxPtr, .imm 232#64, ()) }
            fun p5 => .store (t := i64) (.imm 0#64) (.var p5.1)
           (.ret (.imm 1#32, ()))))))))) .nil)
        (fun Js => .jump Js.1 (.imm 0#64, ()))) m := by
  obtain ⟨st0, c0, p0, r0, rt0, a0, s0, hstL, hsp⟩ := region240_split_keccak ctxPtr hm
  let Tail : Mem 64 → Prop :=
    cell (t := i32) (ctxPtr + 200#64) c0 ⋆ cell (t := i32) (ctxPtr + 204#64) p0 ⋆
    cell64 (ctxPtr + 208#64) r0 ⋆ cell64 (ctxPtr + 216#64) rt0 ⋆
    cell64 (ctxPtr + 224#64) a0 ⋆ cell64 (ctxPtr + 232#64) s0 ⋆ R
  have hm0 : (array64 ctxPtr st0 ⋆ Tail) m := by dsimp only [Tail]; fperm hsp
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 25 ∧ (array64 ctxPtr (List.replicate i.toNat 0#64 ++ st0.drop i.toNat) ⋆ Tail) ml
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 25 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hInv ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m ⟨Nat.zero_le _, by simpa using hm0⟩
  · rcases hInv with ⟨hile, hml⟩
    by_cases hlt : i < 25#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hiLt25 : i.toNat < 25 := hiLt
      have hcmp : BitVec.ult i 25#64 = true := by simp [BitVec.ult, hiLt25]
      have hcurL : (List.replicate i.toNat 0#64 ++ st0.drop i.toNat).length = 25 := by
        simp [List.length_drop, hstL]; omega
      have hmul8 : i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2 ^ 64), Nat.mul_comm]
      obtain ⟨hst, hml'⟩ := store_array64_at i.toNat 0#64 (by omega) hml
      have hset : (List.replicate i.toNat 0#64 ++ st0.drop i.toNat).set i.toNat 0#64 =
          List.replicate (i.toNat + 1) 0#64 ++ st0.drop (i.toNat + 1) := by
        rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
          List.drop_eq_getElem_cons (by omega : i.toNat < st0.length), List.set_cons_zero,
          List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [hset] at hml'
      dsimp only [Blocks.get, wpRoInd, Op.wp, op2, OpCode.wp, vals, Arg.val, i64]
      refine ⟨fun _ => ?_, fun hf => (by
        simp only [liftCmp, CmpOp.evalBits, Arg.val, hcmp] at hf; cases hf)⟩
      dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hmul8]
      refine ⟨hst, ?_⟩
      have hi1_eq : i + BitVec.signExtend 64 1#32 = i + 1#64 := by rw [bv64_signExtend_one]
      rw [hi1_eq]
      exact ih (i + 1#64, ()) _ hdec ⟨hi1Le, by simpa [hi1Eq] using hml'⟩
    · have hiEq : i.toNat = 25 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i 25#64 = false := by simp [BitVec.ult]; omega
      dsimp only [Blocks.get, wpRoInd, Op.wp, op2, OpCode.wp, vals, Arg.val, i64]
      refine ⟨fun ht => (by simp only [liftCmp, CmpOp.evalBits, Arg.val, hcmp] at ht; cases ht),
        fun _ => ?_⟩
      dsimp only [wpRoInd, Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i32, i64]
      rw [hiEq, ← hstL, List.drop_length, List.append_nil, hstL] at hml
      dsimp only [Tail] at hml
      obtain ⟨hs0, hm1⟩ := store_cell (t := i32) (a := ctxPtr + 200#64) cfg (by decide)
        (by fperm hml)
      obtain ⟨hs1, hm2⟩ := store_cell (t := i32) (a := ctxPtr + 204#64) 0#32 (by decide)
        (by fperm hm1)
      obtain ⟨hs2, hm3⟩ := store_cell64 (a := ctxPtr + 208#64) reqOut (by fperm hm2)
      obtain ⟨hs3, hm4⟩ := store_cell64 (a := ctxPtr + 216#64) (200#64 - cap) (by fperm hm3)
      obtain ⟨hs4, hm5⟩ := store_cell64 (a := ctxPtr + 224#64) 0#64 (by fperm hm4)
      obtain ⟨hs5, hm6⟩ := store_cell64 (a := ctxPtr + 232#64) 0#64 (by fperm hm5)
      refine ⟨hs0, hs1, hs2, hs3, hs4, hs5, ?_⟩
      refine hQ _ ?_
      have hst_nil : keccakStreamAbsorbState (keccakRateBytes cfg.toNat) [] =
          List.replicate 25 0#64 := by
        simp [keccakStreamAbsorbState, Nat.zero_div, keccakAbsorbBlocksAux, keccakXorBytes_nil]
      have hmod0 : ([] : List UInt8).length % keccakRateBytes cfg.toNat = 0 := Nat.zero_mod _
      have hcfg_eq : BitVec.ofNat 32 cfg.toNat = cfg := by simp
      dsimp only [BsslKeccakAbsorbCtxMem, BsslKeccakCtxRawMem]
      rw [hst_nil, hmod0, hcfg_eq, ← hreq, ← hcap]
      fperm hm6

/-- WP soundness proof for `bssl_keccak_init` against `bsslKeccakInitSpec`. -/
public theorem bssl_keccak_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslKeccakInitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_keccak_init_body xs m Q X := by
  rintro ⟨ctxPtr, cfg, ⟨⟩⟩ m Q X hpre
  unfold bsslKeccakInitSpec at hpre
  unfold Func.wpRoInd bssl_keccak_init_body
  dsimp only at hpre ⊢
  by_cases hv : keccakConfigValid cfg.toNat = true
  · simp only [hv, not_true_eq_false, ↓reduceIte] at hpre
    rcases hpre with ⟨R, hm, hQ⟩
    have hlt5 : cfg.toNat < 5 := (keccakConfigValid_props hv).1
    have hcases : cfg = 0#32 ∨ cfg = 1#32 ∨ cfg = 2#32 ∨ cfg = 3#32 ∨ cfg = 4#32 := by
      have h : cfg.toNat = 0 ∨ cfg.toNat = 1 ∨ cfg.toNat = 2 ∨ cfg.toNat = 3 ∨ cfg.toNat = 4 := by
        omega
      rcases h with h | h | h | h | h
      · left; exact BitVec.eq_of_toNat_eq h
      · right; left; exact BitVec.eq_of_toNat_eq h
      · right; right; left; exact BitVec.eq_of_toNat_eq h
      · right; right; right; left; exact BitVec.eq_of_toNat_eq h
      · right; right; right; right; exact BitVec.eq_of_toNat_eq h
    let InvJoin : Tup Val [i64, i64] → Mem 64 → Prop := fun (cap, req, ()) ml =>
      ml = m ∧ 200#64 - cap = BitVec.ofNat 64 (keccakRateBytes cfg.toNat) ∧
      req = BitVec.ofNat 64 (keccakReqOutLen cfg.toNat)
    refine wpRoInd_group1 (ts := [i64, i64]) InvJoin (fun J hJ => ?_)
      (fun _ xs ml hI => by
        rcases xs with ⟨cap, req, ⟨⟩⟩
        rcases hI with ⟨rfl, hcap, hreq⟩
        exact keccak_init_fill_body hcap hreq hv hm hQ)
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      (sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl, rfl⟩)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at hpre
    have hge5 : 5 ≤ cfg.toNat := by
      unfold keccakConfigValid at hv; simp only [decide_eq_true_eq] at hv; omega
    have hne0 : cfg ≠ 0#32 := fun h => by subst h; simp at hge5
    have hne1 : cfg ≠ 1#32 := fun h => by subst h; simp at hge5
    have hne2 : cfg ≠ 2#32 := fun h => by subst h; simp at hge5
    have hne3 : cfg ≠ 3#32 := fun h => by subst h; simp at hge5
    have hne4 : cfg ≠ 4#32 := fun h => by subst h; simp at hge5
    refine wpRoInd_group1 (ts := [i64, i64]) (fun _ _ => False) (fun _ _ => ?_)
      (fun _ _ _ hf => False.elim hf)
    sym => fsteps_nogrp

#assert_std3 bssl_keccak_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
