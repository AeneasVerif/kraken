/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof of `bssl_bio_mem_bgets`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem bv8_zext32_eq_10 :
    ∀ x : BitVec 8, decide (BitVec.setWidth 32 x = 10#32) = decide (x = 10#8) := by
  decide

private theorem wpRoInd_store_zero_byte_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {s off : BitVec 64} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hst : storeOk m i8 (s + off))
    (hk : wpRoInd ro Γ Ψ Q X k (storeMem m i8 (s + off) 0#8)) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var s, .var off, ()) } fun ps =>
       .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0#32, ()) } fun z8 =>
       .store (t := i8) (.var z8.1) (.var ps.1) k) m :=
  ⟨hst, hk⟩

private theorem bgets_exit_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {b s : BitVec 64} {bio : BSSL_BIO_MEM}
    {buf taken dst0 : List UInt8} {R : Mem 64 → Prop} {ml : Mem 64} {Jx : Cont [i64]}
    (hbufNe : bio.buf ≠ 0#64) (hcap : bio.cap = BitVec.ofNat 64 buf.length)
    (hwrLe : bio.wr.toNat ≤ buf.length) (hbufLt : buf.length < 2 ^ 64)
    (hdst0L : dst0.length = taken.length + 1)
    (hnFit : bio.rd.toNat + taken.length ≤ bio.wr.toNat)
    (hn32 : taken.length < 2 ^ 32)
    (hJx_cl : ∀ xs ml', wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var s, .var xs.1, ()) } fun ps =>
       .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0#32, ()) } fun z8 =>
       .store (t := i8) (.var z8.1) (.var ps.1)
       (.let_ { sig := [i64, i64], code := .add i64, args := (.var b, .imm 16#64, ()) } fun pr1 =>
        .load i64 (.var pr1.1) fun rd0 =>
        .let_ { sig := [i64, i64], code := .add i64, args := (.var rd0, .var xs.1, ()) } fun rd1 =>
        .let_ { sig := [i64, i64], code := .add i64, args := (.var b, .imm 16#64, ()) } fun pr2 =>
        .store (t := i64) (.var rd1.1) (.var pr2.1)
        (.group (sig := [[]])
          (fun _ => .cons (fun _ =>
            .let_ { sig := [i64], code := .trunc 64 32, args := (.var xs.1, ()) } fun r32 =>
            .ret (rs := [i32]) (.var r32.1, ())) .nil)
          (fun Js2 =>
            .let_ { sig := [i64, i64], code := .add i64, args := (.var b, .imm 16#64, ()) }
              fun pr3 =>
            .load i64 (.var pr3.1) fun rd2 =>
            .let_ { sig := [i64, i64], code := .add i64, args := (.var b, .imm 24#64, ()) }
              fun pw3 =>
            .load i64 (.var pw3.1) fun wr2 =>
            .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl,
                    args := (.var rd2, .var wr2, ()) } fun ceq =>
            .jnz (.var ceq.1)
              (.let_ { sig := [i64, i64], code := .add i64, args := (.var b, .imm 16#64, ()) }
                fun pr4 =>
               .store (t := i64) (.imm 0#64) (.var pr4.1)
               (.let_ { sig := [i64, i64], code := .add i64, args := (.var b, .imm 24#64, ()) }
                 fun pw4 =>
                .store (t := i64) (.imm 0#64) (.var pw4.1) (.jump Js2.1 ())))
              (.jump Js2.1 ()))))) ml' → Jx xs ml')
    (hQ : let n := taken.length
      let bio' := if bio.rd.toNat + n = bio.wr.toNat then { bio with rd := 0#64, wr := 0#64 }
        else { bio with rd := BitVec.ofNat 64 (bio.rd.toNat + n) }
      ∀ m', BioMemWf bio' buf →
        (BioMemState b bio' buf ⋆ Eq ((taken ++ [(0 : UInt8)]).At s) ⋆ R) m' →
        Q (BitVec.ofNat 32 n, ()) m')
    (hml : (BioMemState b bio buf ⋆ Eq ((taken ++ dst0.drop taken.length).At s) ⋆ R) ml) :
    Jx (BitVec.ofNat 64 taken.length, ()) ml := by
  let n := taken.length
  refine hJx_cl (BitVec.ofNat 64 n, ()) ml ?_
  have hcurL : (taken ++ dst0.drop n).length = n + 1 := by simp [n, List.length_drop, hdst0L]
  obtain ⟨hst, hm1⟩ := store_byte_off s (taken ++ dst0.drop n) (n + 1) n 0#8
    (BioMemState b bio buf ⋆ R) ml hcurL (by omega) (by omega) (by fperm hml)
  have hset : (taken ++ dst0.drop n).set n (UInt8.ofNat (0#8).toNat) =
      taken ++ [(0 : UInt8)] := by
    rw [show UInt8.ofNat (0#8).toNat = (0 : UInt8) from rfl,
      List.set_append_right _ _ (by simp [n]), show n - taken.length = 0 by omega,
      List.drop_eq_getElem_cons (by omega : n < dst0.length), List.set_cons_zero,
      show dst0.drop (n + 1) = [] from List.drop_of_length_le (by omega)]
  rw [hset] at hm1
  have hrdAdd : bio.rd + BitVec.ofNat 64 n = BitVec.ofNat 64 (bio.rd.toNat + n) := by
    rw [← bv64_add_ofNat (by omega : bio.rd.toNat + n < 2 ^ 64)]; simp
  have hrc : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n :=
    bv64_trunc32_ofNat hn32
  refine wpRoInd_store_zero_byte_step hst ?_
  dsimp only [BioMemState] at hm1; rw [bioMem_At_eq_cells] at hm1
  by_cases hdrain : bio.rd.toNat + n = bio.wr.toNat
  · have hQ' := hQ; dsimp only at hQ'; rw [ite_eq_left hdrain] at hQ'
    have heqW : bio.rd + BitVec.ofNat 64 n = bio.wr := by rw [hrdAdd, hdrain]; simp
    sym => fsteps; tactic =>
      rw [hrc]; refine hQ' _ ⟨hbufNe, hcap, Nat.le_refl _, Nat.zero_le _, hbufLt⟩ ?_
      dsimp only [BioMemState]; rw [bioMem_At_eq_cells]; fperm
  · have hQ' := hQ; dsimp only at hQ'; rw [ite_eq_right hdrain] at hQ'
    have hneW : bio.rd + BitVec.ofNat 64 n ≠ bio.wr := by
      rw [hrdAdd]; intro h; apply hdrain
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bio.rd.toNat + n < 2 ^ 64)] at this
      exact this
    sym => fsteps; tactic =>
      rw [hrc]; refine hQ' _ ⟨hbufNe, hcap, (by
        dsimp only; rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bio.rd.toNat + n < 2 ^ 64)]; omega),
        hwrLe, hbufLt⟩ ?_
      dsimp only [BioMemState]; rw [bioMem_At_eq_cells, ← hrdAdd]; fperm

private theorem bgets_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {b s mt : BitVec 64} {bio : BSSL_BIO_MEM}
    {buf dst0 : List UInt8} {maxTake : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Jx : Cont [i64]}
    (hwrLe : bio.wr.toNat ≤ buf.length) (hbufLt : buf.length < 2 ^ 64)
    (hmaxPos : 0 < maxTake) (hmaxAv : bio.rd.toNat + maxTake ≤ bio.wr.toNat)
    (hmax32 : maxTake < 2 ^ 32)
    (hmt : mt = BitVec.ofNat 64 maxTake)
    (hdst0L : dst0.length =
      (takeUpToInclusive ((buf.drop bio.rd.toNat).take maxTake) 10).length + 1)
    (hmLoop : (BioMemState b bio buf ⋆ Eq (dst0.At s) ⋆ R) m)
    (hExit : ∀ ml,
      let taken := takeUpToInclusive ((buf.drop bio.rd.toNat).take maxTake) 10
      (BioMemState b bio buf ⋆ Eq ((taken ++ dst0.drop taken.length).At s) ⋆ R) ml →
      Jx (BitVec.ofNat 64 taken.length, ()) ml) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun iv =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl,
                  args := (.var iv.1, .var mt, ()) } fun clt =>
          .jnz (.var clt.1)
            (.load i64 (.var b) fun vbuf =>
             .let_ { sig := [i64, i64], code := .add i64, args := (.var b, .imm 16#64, ()) }
               fun prd =>
             .load i64 (.var prd.1) fun vrd =>
             .let_ { sig := [i64, i64], code := .add i64, args := (.var vrd, .var iv.1, ()) }
               fun off =>
             .let_ { sig := [i64, i64], code := .add i64, args := (.var vbuf, .var off.1, ()) }
               fun pch =>
             .load i8 (.var pch.1) fun ch =>
             .let_ { sig := [i64, i64], code := .add i64, args := (.var s, .var iv.1, ()) }
               fun ps =>
             .store (t := i8) (.var ch) (.var ps.1)
             (.let_ { sig := [i64, i64], code := .add i64, args := (.var iv.1, .imm 1#64, ()) }
               fun iv1 =>
              .let_ { sig := [i8], code := .zext 8 32, args := (.var ch, ()) } fun ch32 =>
              .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
                      args := (.var ch32.1, .imm 10#32, ()) } fun ceq =>
              .jnz (.var ceq.1) (.jump Jx (.var iv1.1, ())) (.jump Js.1 (.var iv1.1, ()))))
            (.jump Jx (.var iv.1, ()))) .nil)
        (fun Js => .jump Js.1 (.imm 0#64, ()))) m := by
  subst hmt
  let slice := (buf.drop bio.rd.toNat).take maxTake
  let taken := takeUpToInclusive slice 10
  let n := taken.length
  have hdst0L' : dst0.length = n + 1 := hdst0L
  have hsliceL : slice.length = maxTake :=
    List.length_take_of_le (by simp [List.length_drop]; omega)
  have hnPos : 0 < n := takeUpToInclusive_length_pos (by omega) 10
  have hnLeMax : n ≤ maxTake := hsliceL ▸ takeUpToInclusive_length_le slice 10
  have htakenEq : taken = slice.take n := takeUpToInclusive_eq_take slice 10
  have hmaxLt : maxTake < 2 ^ 64 := by omega
  refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat)
    (fun i => (BitVec.ofNat 64 i, ())) (fun i => n - i)
    (fun i ml => i ≤ n ∧ (i = n → n = maxTake) ∧
      (BioMemState b bio buf ⋆ Eq ((taken.take i ++ dst0.drop i).At s) ⋆ R) ml)
    (fun J hJ => hJ 0 m ⟨Nat.zero_le _, fun h0 => by omega, by simpa using hmLoop⟩)
    (fun J i ml ⟨hi, hEndEq, hml⟩ ih => ?_)
  rw [Blocks.get_here]
  by_cases hilt : i < n
  · have hiMax : i < maxTake := by omega
    have hiBuf : bio.rd.toNat + i < buf.length := by omega
    have hiSlice : i < slice.length := by omega
    have hchEq : buf[bio.rd.toNat + i]'hiBuf = slice[i]'hiSlice := by
      simp [slice, List.getElem_take, List.getElem_drop]
    have hchTaken : slice[i]'hiSlice = taken[i]'hilt := by
      have := congrArg (fun l => l[i]?) htakenEq
      rw [List.getElem?_eq_getElem hilt, List.getElem?_take_of_lt hilt,
        List.getElem?_eq_getElem hiSlice] at this
      exact (Option.some.inj this).symm
    have hmlBio : (cell64 b bio.buf ⋆ cell64 (b + 8#64) bio.cap ⋆
        cell64 (b + 16#64) bio.rd ⋆ cell64 (b + 24#64) bio.wr ⋆
        cell (t := i32) (b + 32#64) bio.flags ⋆ cell (t := i32) (b + 36#64) bio.eof ⋆
        Eq (buf.At bio.buf) ⋆ Eq ((taken.take i ++ dst0.drop i).At s) ⋆ R) ml := by
      dsimp only [BioMemState] at hml; rw [bioMem_At_eq_cells] at hml; fperm hml
    have hldBuf : loadVal (roLoadMem ro.mem ml) i64 b = some bio.buf :=
      loadVal_roLoadMem_of_mem (loadVal_cell64 (by fperm hmlBio))
    have hldRd : loadVal (roLoadMem ro.mem ml) i64 (b + 16#64) = some bio.rd :=
      loadVal_roLoadMem_of_mem (loadVal_cell64 (by fperm hmlBio))
    have hldCh : loadVal (roLoadMem ro.mem ml) i8 (bio.buf + (bio.rd + BitVec.ofNat 64 i)) =
        some (buf[bio.rd.toNat + i]'hiBuf).toBitVec := by
      rw [show bio.rd + BitVec.ofNat 64 i = BitVec.ofNat 64 (bio.rd.toNat + i) from by
        rw [← bv64_add_ofNat (by omega : bio.rd.toNat + i < 2 ^ 64)]; simp]
      exact load_byte_off_ro ro bio.buf buf buf.length (bio.rd.toNat + i) _ ml rfl
        hiBuf hbufLt (by fperm hmlBio)
    have hcurL : (taken.take i ++ dst0.drop i).length = n + 1 := by
      simp [List.length_take_of_le (by omega : i ≤ n), List.length_drop, hdst0L']; omega
    obtain ⟨hst, hml'⟩ := store_byte_off s (taken.take i ++ dst0.drop i) (n + 1) i
      (buf[bio.rd.toNat + i]'hiBuf).toBitVec (BioMemState b bio buf ⋆ R) ml hcurL
      (by omega) (by omega) (by fperm hml)
    have hset : (taken.take i ++ dst0.drop i).set i
        (UInt8.ofNat (buf[bio.rd.toNat + i]'hiBuf).toBitVec.toNat) =
        taken.take (i + 1) ++ dst0.drop (i + 1) := by
      rw [UInt8.toNat_toBitVec, UInt8.ofNat_toNat, hchEq, hchTaken,
        List.set_append_right _ _ (by simp [List.length_take_of_le (by omega : i ≤ n)]),
        List.length_take_of_le (by omega : i ≤ n), Nat.sub_self,
        List.drop_eq_getElem_cons (by omega : i < dst0.length), List.set_cons_zero,
        List.take_succ_eq_append_getElem hilt, List.append_assoc, List.singleton_append]
    rw [hset] at hml'
    dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i64, i32, i8]
    have hultT : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 maxTake) = true := by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt hmaxLt, hiMax]
    rw [hultT]
    refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    refine ⟨bio.buf, hldBuf, bio.rd, hldRd, (buf[bio.rd.toNat + i]'hiBuf).toBitVec, hldCh, hst, ?_⟩
    rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from
      bv64_add_ofNat (a := i) (b := 1) (by omega), bv8_zext32_eq_10, hchEq]
    rw [hchEq] at hml'
    have h10iff :
        decide ((slice[i]'hiSlice).toBitVec = 10#8) = decide (slice[i]'hiSlice = 10) := by
      by_cases h10 : slice[i]'hiSlice = 10
      · rw [h10]; rfl
      · rw [decide_eq_false h10, decide_eq_false]
        exact fun hz => h10 (UInt8.eq_of_toBitVec_eq hz)
    rw [h10iff]
    by_cases hiLast : i + 1 < n
    · have hne10 := takeUpToInclusive_no_stop_before slice 10 i hiLast
      rw [decide_eq_false hne10]
      refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
      exact ih (i + 1) _ (by omega) ⟨by omega, fun h => by omega, by fperm hml'⟩
    · have hiEnd : i + 1 = n := by omega
      rw [hiEnd, List.take_length] at hml'
      rcases takeUpToInclusive_last slice 10 (by omega) with hstop | hnMax
      · have h10 : slice[i]'hiSlice = 10 := by
          have hidx : i = n - 1 := by omega
          simpa [hidx] using hstop
        rw [decide_eq_true h10]
        refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        rw [hiEnd]; exact hExit _ (by fperm hml')
      · by_cases h10 : slice[i]'hiSlice = 10
        · rw [decide_eq_true h10]
          refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
          rw [hiEnd]; exact hExit _ (by fperm hml')
        · rw [decide_eq_false h10]
          refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
          rw [hiEnd]
          exact ih n _ (by omega)
            ⟨Nat.le_refl _, fun _ => hsliceL ▸ hnMax, by rw [List.take_length]; fperm hml'⟩
  · have hiEq : i = n := by omega
    have hnMax : n = maxTake := hEndEq hiEq
    dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i64, i32, i8]
    have hultF : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 maxTake) = false := by
      rw [hiEq, hnMax]; simp [BitVec.ult]
    rw [hultF]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    rw [hiEq] at hml ⊢
    rw [List.take_length] at hml
    exact hExit ml hml

/-- WP soundness proof for `bssl_bio_mem_bgets` against `bsslBioMemBgetsSpec`. -/
public theorem bssl_bio_mem_bgets_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslBioMemBgetsSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_bio_mem_bgets_body xs m Q X := by
  rintro ⟨b, s, l, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_bio_mem_bgets_body, bsslBioMemBgetsSpec] at hpre ⊢
  by_cases hbad : b = 0#64 ∨ s = 0#64 ∨ l.sle 0#32
  · rw [ite_eq_left hbad] at hpre; rcases hbad with rfl | rfl | hneg
    · sym => fsteps
    · by_cases hb : b = 0#64 <;> ((try subst hb); sym => fsteps)
    · by_cases hb : b = 0#64
      · subst hb; sym => fsteps
      · by_cases hs : s = 0#64 <;> ((try subst hs); sym => fsteps)
  · rw [ite_eq_right hbad] at hpre
    have hb : b ≠ 0#64 := fun h => hbad (Or.inl h)
    have hs : s ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hpos : l.sle 0#32 = false := by
      cases h : l.sle 0#32; rfl; exact absurd h (fun hc => hbad (Or.inr (Or.inr hc)))
    obtain ⟨hlPos, hlLt⟩ := bv32_sle0_false_pos hpos
    by_cases hl1 : l = 1#32
    · subst hl1; rw [ite_eq_left rfl] at hpre
      rcases hpre with ⟨R, hreg, hQ⟩
      have hc := sep_mono (fun _ hf => region_to_cell_bits (b := 1) hf) hreg
      rw [sep_ex_l] at hc; obtain ⟨b0, hc⟩ := hc
      change (cell (t := i8) s b0 ⋆ R) m at hc; clear hreg
      obtain ⟨hst, hm'⟩ := store_cell (t := i8) 0#8 (by decide) hc
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i64, i32, i8]
      intro _ _
      rw [show decide (b = (0 : BitVec 64)) = false from decide_eq_false hb,
        show decide (s = (0 : BitVec 64)) = false from decide_eq_false hs,
        show (1#32 : BitVec 32).sle (0 : BitVec 32) = false by decide,
        show decide ((1#32 : BitVec 32) = (1 : BitVec 32)) = true by decide,
        show s + BitVec.signExtend 64 (0 : BitVec 32) = s from by simp,
        show BitVec.setWidth 8 (0 : BitVec 32) = 0#8 from rfl]
      exact ⟨fun hf => Bool.noConfusion hf, fun _ =>
        ⟨fun hf => Bool.noConfusion hf, fun _ =>
          ⟨fun hf => Bool.noConfusion hf, fun _ =>
            ⟨fun _ => ⟨hst, hQ _ hm'⟩, fun hf => Bool.noConfusion hf⟩⟩⟩⟩
    · rw [ite_eq_right hl1] at hpre
      have hlGe2 : 2 ≤ l.toNat := by
        have : l.toNat ≠ 1 := fun h => hl1 (BitVec.eq_of_toNat_eq h); omega
      rcases hpre with ⟨bio, R0, hm0, hrest⟩
      by_cases hbadBio : bio.buf = 0#64 ∨ bio.wr.ult bio.rd
      · rw [ite_eq_left hbadBio] at hrest
        rw [bioMem_At_eq_cells] at hm0
        rcases hbadBio with hbuf0 | hwrlt
        · rw [hbuf0] at hm0; sym => fsteps
        · by_cases hbuf0 : bio.buf = 0#64
          · rw [hbuf0] at hm0; sym => fsteps
          · sym => fsteps
      · rw [ite_eq_right hbadBio] at hrest
        have hbufNe : bio.buf ≠ 0#64 := fun h => hbadBio (Or.inl h)
        have hwrGe : bio.wr.ult bio.rd = false := by
          cases h : bio.wr.ult bio.rd; rfl; exact absurd h (fun hc => hbadBio (Or.inr hc))
        have hrdLe : bio.rd.toNat ≤ bio.wr.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not] at hwrGe; omega
        by_cases hav0 : bio.wr.toNat - bio.rd.toNat = 0
        · rw [ite_eq_left hav0] at hrest
          rw [bioMem_At_eq_cells] at hm0
          have heq : bio.wr = bio.rd := BitVec.eq_of_toNat_eq (by omega)
          by_cases heof : bio.eof = 0#32
          · simp only [heof, ne_eq, not_true_eq_false, ↓reduceIte] at hrest; sym => fsteps
          · simp only [heof, ne_eq, not_false_eq_true, ↓reduceIte] at hrest; sym => fsteps
        · rw [ite_eq_right hav0] at hrest
          rcases hrest with ⟨buf, R, ⟨_, hcap, _, hwrLe, hbufLt⟩, hm, hQ⟩
          clear hm0
          let avail := bio.wr.toNat - bio.rd.toNat
          let maxTake := min (l.toNat - 1) avail
          let slice := (buf.drop bio.rd.toNat).take maxTake
          let taken := takeUpToInclusive slice 10
          let n := taken.length
          have hsliceL : slice.length = maxTake :=
            List.length_take_of_le (by simp [List.length_drop]; omega)
          have hnLeMax : n ≤ maxTake := hsliceL ▸ takeUpToInclusive_length_le slice 10
          have hnFit : bio.rd.toNat + n ≤ bio.wr.toNat := by omega
          have hn32 : n < 2 ^ 32 := by omega
          obtain ⟨dst0, hdst0L, hmDst⟩ := region_to_eq_At (p := s) (n := n + 1) (by fperm hm)
          have hlsub : BitVec.signExtend 64 (l - (1 : BitVec 32)) =
              BitVec.ofNat 64 (l.toNat - 1) := by
            have h1 : (l - (1 : BitVec 32)).toNat = l.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
            rw [bv32_sext64_pos (by omega), h1]
          have hsubAv : bio.wr - bio.rd = BitVec.ofNat 64 avail := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hrdLe), BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
          have hmBio : (cell64 b bio.buf ⋆ cell64 (b + 8#64) bio.cap ⋆ cell64 (b + 16#64) bio.rd ⋆
              cell64 (b + 24#64) bio.wr ⋆ cell (t := i32) (b + 32#64) bio.flags ⋆
              cell (t := i32) (b + 36#64) bio.eof ⋆ Eq (buf.At bio.buf) ⋆
              Eq (dst0.At s) ⋆ R) m := by
            dsimp only [BioMemState] at hmDst; rw [bioMem_At_eq_cells] at hmDst; fperm hmDst
          clear hm hmDst
          have hsextN : (BitVec.signExtend 64 (l - (1 : BitVec 32))).toNat = l.toNat - 1 := by
            rw [hlsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l.toNat - 1 < 2 ^ 64)]
          have hsubN : (bio.wr - bio.rd).toNat = avail := by
            rw [hsubAv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
          sym =>
            fsteps <;> tactic =>
              have hmLoop : (BioMemState b bio buf ⋆ Eq (dst0.At s) ⋆ R) m := by
                dsimp only [BioMemState]; rw [bioMem_At_eq_cells]; fperm hmBio
              refine bgets_loop_wp hwrLe hbufLt (by omega) (by omega) (by omega)
                (by first | (rw [hsubAv]; congr 1; omega) | (rw [hlsub]; congr 1; omega))
                hdst0L hmLoop (fun ml hml =>
                  bgets_exit_wp hbufNe hcap hwrLe hbufLt hdst0L hnFit hn32 ‹_› hQ hml)

#assert_std3 bssl_bio_mem_bgets_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
