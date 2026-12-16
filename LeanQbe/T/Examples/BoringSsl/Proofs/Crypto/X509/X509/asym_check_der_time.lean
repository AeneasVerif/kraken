/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `asym_check_der_time`

Proves `asym_check_der_time_wp` against `asymCheckDerTimeSpec ro` (RFC 5280 UTCTime `0x17` &
GeneralizedTime `0x18`, normalization to 14-byte `YYYYMMDDHHMMSS`, Gregorian + leap-year bounds).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private abbrev parseDerTime14Raw (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match bs with
  | 0x17 :: _ =>
    match derGetTlv bs 0x17 with
    | some (t, rest) =>
      if t.length != 13 || t.getD 12 0 != 0x5a then none
      else if !(t.take 12).all (fun b => decide (0x30 ≤ b.toNat) && decide (b.toNat ≤ 0x39)) then
        none
      else
        let pfx : List UInt8 :=
          if decide (t.getD 0 0 ≥ 0x35) then [0x31, 0x39] else [0x32, 0x30]
        some (pfx ++ t.take 12, rest)
    | none => none
  | 0x18 :: _ =>
    match derGetTlv bs 0x18 with
    | some (t, rest) =>
      if t.length != 15 || t.getD 14 0 != 0x5a then none
      else if !(t.take 14).all (fun b => decide (0x30 ≤ b.toNat) && decide (b.toNat ≤ 0x39)) then
        none
      else some (t.take 14, rest)
    | none => none
  | _ => none

private theorem parseDerTime14_eq_raw (bs : List UInt8) :
    parseDerTime14 bs =
      match parseDerTime14Raw bs with
      | none => none
      | some (t14, rest) =>
        let yHi := dec2Ascii t14 0; let yLo := dec2Ascii t14 2
        let mon := dec2Ascii t14 4; let day := dec2Ascii t14 6
        let hour := dec2Ascii t14 8; let min := dec2Ascii t14 10; let sec := dec2Ascii t14 12
        if decide (mon < 1) || decide (mon > 12) || decide (day < 1) ||
           decide (hour > 23) || decide (min > 59) || decide (sec > 59) then none
        else
          let maxDay :=
            if mon == 4 || mon == 6 || mon == 9 || mon == 11 then 30
            else if mon == 2 then
              let leap := if yLo != 0 then (yLo % 4 == 0) else (yHi % 4 == 0)
              if leap then 29 else 28
            else 31
          if decide (day ≤ maxDay) then some (t14, rest) else none := rfl

private theorem parseDerTime14_of_raw {bs t14 rem : List UInt8}
    (hp : parseDerTime14Raw bs = some (t14, rem)) :
    let yHi := dec2Ascii t14 0; let yLo := dec2Ascii t14 2
    let mon := dec2Ascii t14 4; let day := dec2Ascii t14 6
    let hour := dec2Ascii t14 8; let min := dec2Ascii t14 10; let sec := dec2Ascii t14 12
    let bad := decide (mon < 1) || decide (mon > 12) || decide (day < 1) ||
      decide (hour > 23) || decide (min > 59) || decide (sec > 59)
    let maxDay :=
      if mon == 4 || mon == 6 || mon == 9 || mon == 11 then 30
      else if mon == 2 then
        let leap := if yLo != 0 then (yLo % 4 == 0) else (yHi % 4 == 0)
        if leap then 29 else 28
      else 31
    parseDerTime14 bs = if !bad && decide (day ≤ maxDay) then some (t14, rem) else none := by
  dsimp only; rw [parseDerTime14_eq_raw, hp]; dsimp only
  by_cases hb : (decide (dec2Ascii t14 4 < 1) || decide (dec2Ascii t14 4 > 12) ||
      decide (dec2Ascii t14 6 < 1) || decide (dec2Ascii t14 8 > 23) ||
      decide (dec2Ascii t14 10 > 59) || decide (dec2Ascii t14 12 > 59)) = true
  · rw [hb]; rfl
  · have hbF := Bool.eq_false_iff.mpr hb; rw [hbF]; rfl

private theorem dec2_bv32_eq (b0 b1 : UInt8)
    (h0 : 0x30 ≤ b0.toNat ∧ b0.toNat ≤ 0x39) (h1 : 0x30 ≤ b1.toNat ∧ b1.toNat ≤ 0x39) :
    (BitVec.setWidth 32 b0.toBitVec - 48#32) * 10#32 + (BitVec.setWidth 32 b1.toBitVec - 48#32) =
      BitVec.ofNat 32 ((b0.toNat - 0x30) * 10 + (b1.toNat - 0x30)) := by
  have hz0 : (BitVec.setWidth 32 b0.toBitVec).toNat = b0.toNat := by
    rw [Base.bv_zext_toNat (by decide), UInt8.toNat_toBitVec]
  have hz1 : (BitVec.setWidth 32 b1.toBitVec).toNat = b1.toNat := by
    rw [Base.bv_zext_toNat (by decide), UInt8.toNat_toBitVec]
  have hs0 : (BitVec.setWidth 32 b0.toBitVec - 48#32).toNat = b0.toNat - 0x30 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hz0]; exact h0.1), hz0]; rfl
  have hs1 : (BitVec.setWidth 32 b1.toBitVec - 48#32).toNat = b1.toNat - 0x30 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hz1]; exact h1.1), hz1]; rfl
  apply BitVec.eq_of_toNat_eq
  have hm1 : (b0.toNat - 0x30) * 10 < 2 ^ 32 := by omega
  have hm2 : (b0.toNat - 0x30) * 10 + (b1.toNat - 0x30) < 2 ^ 32 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_mul, hs0, hs1,
    show (10#32 : BitVec 32).toNat = 10 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2]

private theorem bv32_and3_eq0_iff (n : Nat) (hn : n < 100) :
    (BitVec.ofNat 32 n &&& 3#32 == 0#32) = (n % 4 == 0) := by
  have hlt : n < 2 ^ 32 := by omega
  have hand : (BitVec.ofNat 32 n &&& 3#32).toNat = n % 4 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  by_cases h0 : n % 4 = 0
  · rw [beq_iff_eq.mpr h0]; apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq; rw [hand, h0]; rfl
  · rw [beq_eq_false_iff_ne.mpr h0]; apply beq_eq_false_iff_ne.mpr; intro heq
    have := congrArg BitVec.toNat heq; rw [hand] at this; exact h0 this

private theorem region_to_bytes_sep {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  obtain ⟨ml, mr, hu, hd, ⟨bs, hlen, rfl⟩, hmr⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨bs.At p, mr, hu, hd, rfl, hmr⟩⟩

private theorem store_u8_at_off {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (v : UInt8) (hi : i < bs.length) (hfit : bs.length < 2 ^ 64)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    storeOk m i8 (p + BitVec.ofNat 64 i) ∧
      (Eq ((bs.set i v).At p) ⋆ R) (storeMem m i8 (p + BitVec.ofNat 64 i) v.toBitVec) := by
  have h := Base.store_byte_off p bs bs.length i v.toBitVec R m rfl hi hfit hm
  have hv : UInt8.ofNat v.toBitVec.toNat = v := by rw [UInt8.toNat_toBitVec, UInt8.ofNat_toNat]
  rwa [hv] at h

private theorem dec2Ascii_eq_getElem {t14 : List UInt8} (h14 : t14.length = 14) {off : Nat}
    (ho : off + 1 < 14) :
    dec2Ascii t14 off =
      ((t14[off]'(by omega)).toNat - 0x30) * 10 + ((t14[off + 1]'(by omega)).toNat - 0x30) := by
  unfold dec2Ascii
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : off < t14.length),
    List.getElem?_eq_getElem (by omega : off + 1 < t14.length)]

private theorem list_all_take_iff (xs : List UInt8) (n : Nat) (hn : n ≤ xs.length)
    (P : UInt8 → Bool) :
    (xs.take n).all P = true ↔ ∀ i (hi : i < n), P (xs[i]'(by omega)) = true := by
  rw [List.all_eq_true]; constructor
  · intro h i hi
    have hmem : xs[i]'(by omega) ∈ xs.take n := by
      have : (xs.take n)[i]'(by rw [List.length_take]; omega) = xs[i]'(by omega) :=
        List.getElem_take
      rw [← this]; exact List.getElem_mem _
    exact h _ hmem
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hi; rw [List.getElem_take]; exact h i (by omega)

private theorem wpRoInd_load_dec2 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {out14Ptr : BitVec 64} {t14 : List UInt8}
    {off : Nat} {k : Tup Val [i32] → Expr Val Cont rs}
    (h14 : t14.length = 14) (ho : off + 1 < 14)
    (h0 : 0x30 ≤ (t14[off]'(by omega)).toNat ∧ (t14[off]'(by omega)).toNat ≤ 0x39)
    (h1 : 0x30 ≤ (t14[off + 1]'(by omega)).toNat ∧ (t14[off + 1]'(by omega)).toNat ≤ 0x39)
    (hld0 : loadVal (roLoadMem ro.mem m) i8
      (out14Ptr + BitVec.signExtend 64 (BitVec.ofNat 32 off)) =
      some (t14[off]'(by omega)).toBitVec)
    (hld1 : loadVal (roLoadMem ro.mem m) i8
      (out14Ptr + BitVec.signExtend 64 (BitVec.ofNat 32 (off + 1))) =
      some (t14[off + 1]'(by omega)).toBitVec)
    (hk : wpRoInd ro Γ Ψ Q X (k (BitVec.ofNat 32 (dec2Ascii t14 off), ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64,
               args := (Arg.imm (BitVec.ofNat 32 off), ()) } fun a0 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var out14Ptr, Arg.var a0.fst, ()) } fun a1 =>
       .load i8 (Arg.var a1.fst) fun b0 =>
       .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var b0, ()) } fun z0 =>
       .let_ { sig := [i32, i32], code := OpCode.sub i32,
               args := (Arg.var z0.fst, Arg.imm 48#32, ()) } fun s0 =>
       .let_ { sig := [i32, i32], code := OpCode.mul i32,
               args := (Arg.var s0.fst, Arg.imm 10#32, ()) } fun m0 =>
       .let_ { sig := [i32], code := OpCode.sext 32 64,
               args := (Arg.imm (BitVec.ofNat 32 (off + 1)), ()) } fun a2 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var out14Ptr, Arg.var a2.fst, ()) } fun a3 =>
       .load i8 (Arg.var a3.fst) fun b1 =>
       .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var b1, ()) } fun z1 =>
       .let_ { sig := [i32, i32], code := OpCode.sub i32,
               args := (Arg.var z1.fst, Arg.imm 48#32, ()) } fun s1 =>
       .let_ { sig := [i32, i32], code := OpCode.add i32,
               args := (Arg.var m0.fst, Arg.var s1.fst, ()) } k) m := by
  refine ⟨(t14[off]'(by omega)).toBitVec, hld0, ?_⟩
  change wpRoInd ro Γ Ψ Q X
    (.let_ { sig := [i32], code := OpCode.sext 32 64,
             args := (Arg.imm (BitVec.ofNat 32 (off + 1)), ()) } fun a2 =>
     .let_ { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var out14Ptr, Arg.var a2.fst, ()) } fun a3 =>
     .load i8 (Arg.var a3.fst) fun b1 =>
     .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var b1, ()) } fun z1 =>
     .let_ { sig := [i32, i32], code := OpCode.sub i32,
             args := (Arg.var z1.fst, Arg.imm 48#32, ()) } fun s1 =>
     .let_ { sig := [i32, i32], code := OpCode.add i32,
             args := (Arg.var ((BitVec.setWidth 32 (t14[off]'(by omega)).toBitVec - 48#32) *
               10#32), Arg.var s1.fst, ()) } k) m
  refine ⟨(t14[off + 1]'(by omega)).toBitVec, hld1, ?_⟩
  change wpRoInd ro Γ Ψ Q X (k ((BitVec.setWidth 32 (t14[off]'(by omega)).toBitVec - 48#32) * 10#32
    + (BitVec.setWidth 32 (t14[off + 1]'(by omega)).toBitVec - 48#32), ())) m
  rw [dec2_bv32_eq _ _ h0 h1, ← dec2Ascii_eq_getElem h14 ho]; exact hk

private theorem wpRoInd_time_calendar {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {vPtr out14Ptr pT : BitVec 64} {v : CBS}
    {b0 : UInt8} {bsRest t14 rem : List UInt8} {R : Mem 64 → Prop} {mC : Mem 64} {dT : Cont [i32]}
    (ht14L : t14.length = 14)
    (hDigs : ∀ i (hi : i < 14), 0x30 ≤ (t14[i]'(by omega)).toNat ∧ (t14[i]'(by omega)).toNat ≤ 0x39)
    (hmC : (region pT 16 ⋆ Eq (CBS.At
      { data := v.data + BitVec.ofNat 64 ((b0 :: bsRest).length - rem.length),
        len := BitVec.ofNat 64 rem.length } vPtr) ⋆
      Eq (t14.At out14Ptr) ⋆ R) mC)
    (hParsed : parseDerTime14Raw (b0 :: bsRest) = some (t14, rem))
    (hFailT : ∀ mOut, (region pT 16 ⋆ region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) mOut →
      parseDerTime14 (b0 :: bsRest) = none → dT (0#32, ()) mOut)
    (hOkT : parseDerTime14 (b0 :: bsRest) = some (t14, rem) → dT (1#32, ()) mC) :
    let yHi := dec2Ascii t14 0; let yLo := dec2Ascii t14 2
    let mon := dec2Ascii t14 4; let day := dec2Ascii t14 6
    let hour := dec2Ascii t14 8; let min := dec2Ascii t14 10; let sec := dec2Ascii t14 12
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pT 16) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region pT 16) m_out)
      (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
               args := (Arg.var (BitVec.ofNat 32 mon), Arg.imm 1#32, ()) } fun c1 =>
       .jnz (Arg.var c1.fst) (.jump dT (Arg.imm 0#32, ()))
       (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                args := (Arg.var (BitVec.ofNat 32 mon), Arg.imm 12#32, ()) } fun c2 =>
        .jnz (Arg.var c2.fst) (.jump dT (Arg.imm 0#32, ()))
        (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                 args := (Arg.var (BitVec.ofNat 32 day), Arg.imm 1#32, ()) } fun c3 =>
         .jnz (Arg.var c3.fst) (.jump dT (Arg.imm 0#32, ()))
         (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                  args := (Arg.var (BitVec.ofNat 32 hour), Arg.imm 23#32, ()) } fun c4 =>
          .jnz (Arg.var c4.fst) (.jump dT (Arg.imm 0#32, ()))
          (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 32 min), Arg.imm 59#32, ()) } fun c5 =>
           .jnz (Arg.var c5.fst) (.jump dT (Arg.imm 0#32, ()))
           (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofNat 32 sec), Arg.imm 59#32, ()) } fun c6 =>
            .jnz (Arg.var c6.fst) (.jump dT (Arg.imm 0#32, ()))
            (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun md =>
              .group (sig := [[i32]]) (fun _ => Blocks.cons (fun rv =>
                .jump dT (Arg.var rv.fst, ())) Blocks.nil) (fun Jr =>
              .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool rfl,
                      args := (Arg.var (BitVec.ofNat 32 day), Arg.var md.fst, ()) } fun cl =>
              .jnz (Arg.var cl.fst) (.jump Jr.fst (Arg.imm 1#32, ()))
                (.jump Jr.fst (Arg.imm 0#32, ())))) Blocks.nil) (fun Jmd =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                     args := (Arg.var (BitVec.ofNat 32 mon), Arg.imm 4#32, ()) } fun e4 =>
             .jnz (Arg.var e4.fst) (.jump Jmd.fst (Arg.imm 30#32, ()))
             (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var (BitVec.ofNat 32 mon), Arg.imm 6#32, ()) } fun e6 =>
              .jnz (Arg.var e6.fst) (.jump Jmd.fst (Arg.imm 30#32, ()))
              (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofNat 32 mon), Arg.imm 9#32, ()) } fun e9 =>
               .jnz (Arg.var e9.fst) (.jump Jmd.fst (Arg.imm 30#32, ()))
               (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var (BitVec.ofNat 32 mon), Arg.imm 11#32, ()) } fun e11 =>
                .jnz (Arg.var e11.fst) (.jump Jmd.fst (Arg.imm 30#32, ()))
                (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun md =>
                  .jump Jmd.fst (Arg.var md.fst, ())) Blocks.nil) (fun Jf =>
                 .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                         args := (Arg.var (BitVec.ofNat 32 mon), Arg.imm 2#32, ()) } fun e2 =>
                 .jnz (Arg.var e2.fst)
                   (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun lp =>
                     .group (sig := [[i32]]) (fun _ => Blocks.cons (fun md =>
                       .jump Jf.fst (Arg.var md.fst, ())) Blocks.nil) (fun J28 =>
                     .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                             args := (Arg.var lp.fst, Arg.imm 0#32, ()) } fun nl =>
                     .jnz (Arg.var nl.fst) (.jump J28.fst (Arg.imm 29#32, ()))
                       (.jump J28.fst (Arg.imm 28#32, ())))) Blocks.nil) (fun Jlp =>
                    .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                            args := (Arg.var (BitVec.ofNat 32 yLo), Arg.imm 0#32, ()) } fun nyl =>
                    .jnz (Arg.var nyl.fst)
                      (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun r =>
                        .jump Jlp.fst (Arg.var r.fst, ())) Blocks.nil) (fun Jlo =>
                       .let_ { sig := [i32, i32], code := OpCode.and i32,
                               args := (Arg.var (BitVec.ofNat 32 yLo), Arg.imm 3#32, ()) } fun a1 =>
                       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                               args := (Arg.var a1.fst, Arg.imm 0#32, ()) } fun q1 =>
                       .jnz (Arg.var q1.fst) (.jump Jlo.fst (Arg.imm 1#32, ()))
                         (.jump Jlo.fst (Arg.imm 0#32, ()))))
                      (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun r =>
                        .jump Jlp.fst (Arg.var r.fst, ())) Blocks.nil) (fun Jhi =>
                       .let_ { sig := [i32, i32], code := OpCode.and i32,
                               args := (Arg.var (BitVec.ofNat 32 yHi), Arg.imm 3#32, ()) } fun a2 =>
                       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                               args := (Arg.var a2.fst, Arg.imm 0#32, ()) } fun q2 =>
                       .jnz (Arg.var q2.fst) (.jump Jhi.fst (Arg.imm 1#32, ()))
                         (.jump Jhi.fst (Arg.imm 0#32, ()))))))
                   (.jump Jf.fst (Arg.imm 31#32, ()))))))))))))))) mC := by
  let yHi := dec2Ascii t14 0; let yLo := dec2Ascii t14 2
  let mon := dec2Ascii t14 4; let day := dec2Ascii t14 6
  let hour := dec2Ascii t14 8; let min := dec2Ascii t14 10; let sec := dec2Ascii t14 12
  have hLt100 : ∀ off (ho : off + 1 < 14), dec2Ascii t14 off < 100 := fun off ho => by
    rw [dec2Ascii_eq_getElem ht14L ho]
    have h1 := hDigs off (by omega); have h2 := hDigs (off + 1) (by omega); omega
  have hyHi : yHi < 100 := hLt100 0 (by decide)
  have hyLo : yLo < 100 := hLt100 2 (by decide)
  have hmon : mon < 100 := hLt100 4 (by decide)
  have hday : day < 100 := hLt100 6 (by decide)
  have hhour : hour < 100 := hLt100 8 (by decide)
  have hmin : min < 100 := hLt100 10 (by decide)
  have hsec : sec < 100 := hLt100 12 (by decide)
  have hParseEq := parseDerTime14_of_raw hParsed
  have hmCReg : (region pT 16 ⋆ region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) mC := by
    have r1 := cbs_At_to_region (p := vPtr) (by fperm hmC)
    have r2 := bytes_to_region_sep (p := out14Ptr) ht14L (by fperm r1); fperm r2
  have hBadRet : (decide (mon < 1) || decide (mon > 12) || decide (day < 1) ||
      decide (hour > 23) || decide (min > 59) || decide (sec > 59)) = true →
      dT (0#32, ()) mC := fun hB => by
    have hNone : parseDerTime14 (b0 :: bsRest) = none := by
      rw [hParseEq]; dsimp only; rw [hB]; rfl
    exact hFailT mC hmCReg hNone
  have hUlt32 : ∀ a b : Nat, a < 100 → b < 100 →
      (BitVec.ofNat 32 a).ult (BitVec.ofNat 32 b) = decide (a < b) := fun a b ha hb => by
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
  have hEq32 : ∀ a b : Nat, a < 100 → b < 100 →
      (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = (a == b) := fun a b ha hb => by
    by_cases h : a = b
    · rw [h]; simp
    · simp [beq_eq_false_iff_ne.mpr h]; intro heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)] at this; exact h this
  by_cases c1 : mon < 1
  · change ((BitVec.ofNat 32 mon).ult 1#32 = true → _) ∧
      ((BitVec.ofNat 32 mon).ult 1#32 = false → _)
    rw [hUlt32 mon 1 hmon (by decide), decide_eq_true c1]
    exact ⟨fun _ => hBadRet (by simp [c1]), fun hf => absurd hf (by decide)⟩
  change ((BitVec.ofNat 32 mon).ult 1#32 = true → _) ∧ ((BitVec.ofNat 32 mon).ult 1#32 = false → _)
  rw [hUlt32 mon 1 hmon (by decide), decide_eq_false c1]
  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
  by_cases c2 : 12 < mon
  · change ((12#32 : BitVec 32).ult (BitVec.ofNat 32 mon) = true → _) ∧
      ((12#32 : BitVec 32).ult (BitVec.ofNat 32 mon) = false → _)
    rw [hUlt32 12 mon (by decide) hmon, decide_eq_true c2]
    exact ⟨fun _ => hBadRet (by simp [c2]), fun hf => absurd hf (by decide)⟩
  change ((12#32 : BitVec 32).ult (BitVec.ofNat 32 mon) = true → _) ∧
    ((12#32 : BitVec 32).ult (BitVec.ofNat 32 mon) = false → _)
  rw [hUlt32 12 mon (by decide) hmon, decide_eq_false c2]
  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
  by_cases c3 : day < 1
  · change ((BitVec.ofNat 32 day).ult 1#32 = true → _) ∧
      ((BitVec.ofNat 32 day).ult 1#32 = false → _)
    rw [hUlt32 day 1 hday (by decide), decide_eq_true c3]
    exact ⟨fun _ => hBadRet (by simp [c3]), fun hf => absurd hf (by decide)⟩
  change ((BitVec.ofNat 32 day).ult 1#32 = true → _) ∧ ((BitVec.ofNat 32 day).ult 1#32 = false → _)
  rw [hUlt32 day 1 hday (by decide), decide_eq_false c3]
  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
  by_cases c4 : 23 < hour
  · change ((23#32 : BitVec 32).ult (BitVec.ofNat 32 hour) = true → _) ∧
      ((23#32 : BitVec 32).ult (BitVec.ofNat 32 hour) = false → _)
    rw [hUlt32 23 hour (by decide) hhour, decide_eq_true c4]
    exact ⟨fun _ => hBadRet (by simp [c4]), fun hf => absurd hf (by decide)⟩
  change ((23#32 : BitVec 32).ult (BitVec.ofNat 32 hour) = true → _) ∧
    ((23#32 : BitVec 32).ult (BitVec.ofNat 32 hour) = false → _)
  rw [hUlt32 23 hour (by decide) hhour, decide_eq_false c4]
  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
  by_cases c5 : 59 < min
  · change ((59#32 : BitVec 32).ult (BitVec.ofNat 32 min) = true → _) ∧
      ((59#32 : BitVec 32).ult (BitVec.ofNat 32 min) = false → _)
    rw [hUlt32 59 min (by decide) hmin, decide_eq_true c5]
    exact ⟨fun _ => hBadRet (by simp [c5]), fun hf => absurd hf (by decide)⟩
  change ((59#32 : BitVec 32).ult (BitVec.ofNat 32 min) = true → _) ∧
    ((59#32 : BitVec 32).ult (BitVec.ofNat 32 min) = false → _)
  rw [hUlt32 59 min (by decide) hmin, decide_eq_false c5]
  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
  by_cases c6 : 59 < sec
  · change ((59#32 : BitVec 32).ult (BitVec.ofNat 32 sec) = true → _) ∧
      ((59#32 : BitVec 32).ult (BitVec.ofNat 32 sec) = false → _)
    rw [hUlt32 59 sec (by decide) hsec, decide_eq_true c6]
    exact ⟨fun _ => hBadRet (by simp [c6]), fun hf => absurd hf (by decide)⟩
  change ((59#32 : BitVec 32).ult (BitVec.ofNat 32 sec) = true → _) ∧
    ((59#32 : BitVec 32).ult (BitVec.ofNat 32 sec) = false → _)
  rw [hUlt32 59 sec (by decide) hsec, decide_eq_false c6]
  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
  let maxDay : Nat :=
    if mon == 4 || mon == 6 || mon == 9 || mon == 11 then 30
    else if mon == 2 then
      let leap := if yLo != 0 then (yLo % 4 == 0) else (yHi % 4 == 0)
      if leap then 29 else 28
    else 31
  have hMaxLt : maxDay < 100 := by
    dsimp only [maxDay]
    by_cases h1 : (mon == 4 || mon == 6 || mon == 9 || mon == 11) = true
    · rw [ite_eq_left h1]; decide
    · rw [ite_eq_right h1]
      by_cases h2 : (mon == 2) = true
      · rw [ite_eq_left h2]
        by_cases h3 : (if (yLo != 0) = true then yLo % 4 == 0 else yHi % 4 == 0) = true
        · rw [ite_eq_left h3]; decide
        · rw [ite_eq_right h3]; decide
      · rw [ite_eq_right h2]; decide
  have hOkParse : parseDerTime14 (b0 :: bsRest) =
      if decide (day ≤ maxDay) then some (t14, rem) else none := by
    rw [hParseEq]; dsimp only [maxDay]
    have hGood : (decide (mon < 1) || decide (mon > 12) || decide (day < 1) ||
        decide (hour > 23) || decide (min > 59) || decide (sec > 59)) = false := by
      simp [c1, c2, c3, c4, c5, c6]
    rw [hGood]; rfl
  refine wpRoInd_join_group (fun (md, ()) mj => mj = mC ∧ md = BitVec.ofNat 32 maxDay) ?_ ?_
  · rintro _ ⟨md, ⟨⟩⟩ mj ⟨hmj, rfl⟩; subst mj
    refine wpRoInd_join_group (fun (rc, ()) mk => mk = mC ∧
        rc = if day ≤ maxDay then 1#32 else 0#32)
      (fun _ ⟨rc, ⟨⟩⟩ mk h => by
        rcases h with ⟨hmk, rfl⟩; subst mk
        by_cases hle : day ≤ maxDay
        · rw [ite_eq_left hle]; exact hOkT (by rw [hOkParse, decide_eq_true hle]; rfl)
        · rw [ite_eq_right hle]
          exact hFailT mC hmCReg (by rw [hOkParse, decide_eq_false hle]; rfl))
      fun Jr hJr => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
    have hUle : (BitVec.ofNat 32 day).ule (BitVec.ofNat 32 maxDay) = decide (day ≤ maxDay) := by
      simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : day < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : maxDay < 2 ^ 32)]
    rw [hUle]; by_cases hle : day ≤ maxDay
    · rw [decide_eq_true hle]
      exact ⟨fun _ => hJr (1#32, ()) mC ⟨rfl, by simp [hle]⟩, fun hf => absurd hf (by decide)⟩
    · rw [decide_eq_false hle]
      exact ⟨fun ht => absurd ht (by decide), fun _ => hJr (0#32, ()) mC ⟨rfl, by simp [hle]⟩⟩
  · intro Jmd hJmd
    have hJ30 : (mon = 4 ∨ mon = 6 ∨ mon = 9 ∨ mon = 11) → Jmd (30#32, ()) mC := fun h30 => by
      have hm30 : maxDay = 30 := by
        dsimp only [maxDay]; rcases h30 with h | h | h | h <;> rw [h] <;> rfl
      exact hJmd (30#32, ()) mC ⟨rfl, by rw [hm30]⟩
    by_cases m4 : mon = 4
    · change ((BitVec.ofNat 32 mon == 4#32) = true → _) ∧
        ((BitVec.ofNat 32 mon == 4#32) = false → _)
      rw [hEq32 mon 4 hmon (by decide), beq_iff_eq.mpr m4]
      exact ⟨fun _ => hJ30 (Or.inl m4), fun hf => absurd hf (by decide)⟩
    change ((BitVec.ofNat 32 mon == 4#32) = true → _) ∧ ((BitVec.ofNat 32 mon == 4#32) = false → _)
    rw [hEq32 mon 4 hmon (by decide), beq_eq_false_iff_ne.mpr m4]
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    by_cases m6 : mon = 6
    · change ((BitVec.ofNat 32 mon == 6#32) = true → _) ∧
        ((BitVec.ofNat 32 mon == 6#32) = false → _)
      rw [hEq32 mon 6 hmon (by decide), beq_iff_eq.mpr m6]
      exact ⟨fun _ => hJ30 (Or.inr (Or.inl m6)), fun hf => absurd hf (by decide)⟩
    change ((BitVec.ofNat 32 mon == 6#32) = true → _) ∧ ((BitVec.ofNat 32 mon == 6#32) = false → _)
    rw [hEq32 mon 6 hmon (by decide), beq_eq_false_iff_ne.mpr m6]
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    by_cases m9 : mon = 9
    · change ((BitVec.ofNat 32 mon == 9#32) = true → _) ∧
        ((BitVec.ofNat 32 mon == 9#32) = false → _)
      rw [hEq32 mon 9 hmon (by decide), beq_iff_eq.mpr m9]
      exact ⟨fun _ => hJ30 (Or.inr (Or.inr (Or.inl m9))), fun hf => absurd hf (by decide)⟩
    change ((BitVec.ofNat 32 mon == 9#32) = true → _) ∧ ((BitVec.ofNat 32 mon == 9#32) = false → _)
    rw [hEq32 mon 9 hmon (by decide), beq_eq_false_iff_ne.mpr m9]
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    by_cases m11 : mon = 11
    · change ((BitVec.ofNat 32 mon == 11#32) = true → _) ∧
        ((BitVec.ofNat 32 mon == 11#32) = false → _)
      rw [hEq32 mon 11 hmon (by decide), beq_iff_eq.mpr m11]
      exact ⟨fun _ => hJ30 (Or.inr (Or.inr (Or.inr m11))), fun hf => absurd hf (by decide)⟩
    change ((BitVec.ofNat 32 mon == 11#32) = true → _) ∧
      ((BitVec.ofNat 32 mon == 11#32) = false → _)
    rw [hEq32 mon 11 hmon (by decide), beq_eq_false_iff_ne.mpr m11]
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    refine wpRoInd_join_group (fun (md, ()) mj => mj = mC ∧ md = BitVec.ofNat 32 maxDay)
      (fun _ xs mj h => hJmd xs mj h) fun Jf hJf => ?_
    by_cases m2 : mon = 2
    · change ((BitVec.ofNat 32 mon == 2#32) = true → _) ∧
        ((BitVec.ofNat 32 mon == 2#32) = false → _)
      rw [hEq32 mon 2 hmon (by decide), beq_iff_eq.mpr m2]
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      let leapB : Bool := if yLo != 0 then (yLo % 4 == 0) else (yHi % 4 == 0)
      have hMaxFeb : maxDay = if leapB then 29 else 28 := by dsimp only [maxDay, leapB]; simp [m2]
      refine wpRoInd_join_group (fun (lp, ()) mj => mj = mC ∧
          lp = if leapB then 1#32 else 0#32) ?_ ?_
      · rintro _ ⟨lp, ⟨⟩⟩ mj ⟨hmj, rfl⟩; subst mj
        refine wpRoInd_join_group (fun (md, ()) mk => mk = mC ∧ md = BitVec.ofNat 32 maxDay)
          (fun _ xs mk h => hJf xs mk h) fun J28 hJ28 => ?_
        dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
          CmpOp.evalBits, i32]
        cases hlp : leapB
        · exact ⟨fun ht => absurd ht (by decide),
            fun _ => hJ28 (28#32, ()) mC ⟨rfl, by rw [hMaxFeb, hlp]; rfl⟩⟩
        · exact ⟨fun _ => hJ28 (29#32, ()) mC ⟨rfl, by rw [hMaxFeb, hlp]; rfl⟩,
            fun hf => absurd hf (by decide)⟩
      · intro Jlp hJlp
        by_cases hyl : yLo = 0
        · change ((BitVec.ofNat 32 yLo != 0#32) = true → _) ∧
            ((BitVec.ofNat 32 yLo != 0#32) = false → _)
          have hne0 : (BitVec.ofNat 32 yLo != 0#32) = false := by rw [hyl]; rfl
          rw [hne0]; refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
          refine wpRoInd_join_group (fun (r, ()) mj => mj = mC ∧
              r = if yHi % 4 = 0 then 1#32 else 0#32)
            (fun _ ⟨r, ⟨⟩⟩ mj h => by
              rcases h with ⟨hmj, rfl⟩; subst mj
              exact hJlp (if yHi % 4 = 0 then 1#32 else 0#32, ()) mC
                ⟨rfl, by dsimp only [leapB]; simp [hyl]⟩) fun Jhi hJhi => ?_
          dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
            CmpOp.evalBits, i32]
          change ((BitVec.ofNat 32 yHi &&& 3#32 == 0#32) = true → _) ∧
            ((BitVec.ofNat 32 yHi &&& 3#32 == 0#32) = false → _)
          rw [bv32_and3_eq0_iff yHi hyHi]
          by_cases h4 : yHi % 4 = 0
          · rw [beq_iff_eq.mpr h4]
            exact ⟨fun _ => hJhi (1#32, ()) mC ⟨rfl, by simp [h4]⟩,
              fun hf => absurd hf (by decide)⟩
          · rw [beq_eq_false_iff_ne.mpr h4]
            exact ⟨fun ht => absurd ht (by decide),
              fun _ => hJhi (0#32, ()) mC ⟨rfl, by simp [h4]⟩⟩
        · change ((BitVec.ofNat 32 yLo != 0#32) = true → _) ∧
            ((BitVec.ofNat 32 yLo != 0#32) = false → _)
          have hne0 : (BitVec.ofNat 32 yLo != 0#32) = true := by
            rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : yLo < 2 ^ 32)] at this
            exact hyl this
          rw [hne0]; refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          refine wpRoInd_join_group (fun (r, ()) mj => mj = mC ∧
              r = if yLo % 4 = 0 then 1#32 else 0#32)
            (fun _ ⟨r, ⟨⟩⟩ mj h => by
              rcases h with ⟨hmj, rfl⟩; subst mj
              exact hJlp (if yLo % 4 = 0 then 1#32 else 0#32, ()) mC
                ⟨rfl, by dsimp only [leapB]; simp [hyl]⟩) fun Jlo hJlo => ?_
          dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
            CmpOp.evalBits, i32]
          change ((BitVec.ofNat 32 yLo &&& 3#32 == 0#32) = true → _) ∧
            ((BitVec.ofNat 32 yLo &&& 3#32 == 0#32) = false → _)
          rw [bv32_and3_eq0_iff yLo hyLo]
          by_cases h4 : yLo % 4 = 0
          · rw [beq_iff_eq.mpr h4]
            exact ⟨fun _ => hJlo (1#32, ()) mC ⟨rfl, by simp [h4]⟩,
              fun hf => absurd hf (by decide)⟩
          · rw [beq_eq_false_iff_ne.mpr h4]
            exact ⟨fun ht => absurd ht (by decide),
              fun _ => hJlo (0#32, ()) mC ⟨rfl, by simp [h4]⟩⟩
    · change ((BitVec.ofNat 32 mon == 2#32) = true → _) ∧
        ((BitVec.ofNat 32 mon == 2#32) = false → _)
      rw [hEq32 mon 2 hmon (by decide), beq_eq_false_iff_ne.mpr m2]
      have hMax31 : maxDay = 31 := by dsimp only [maxDay]; simp [m4, m6, m9, m11, m2]
      exact ⟨fun ht => absurd ht (by decide),
        fun _ => hJf (31#32, ()) mC ⟨rfl, by rw [hMax31]⟩⟩

/-- Store two literal ASCII century prefix bytes (`out14[0] = c0`, `out14[1] = c1`) and jump. -/
private theorem wpRoInd_store_pfx2 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {out14Ptr : BitVec 64} {out0 : List UInt8}
    {c0 c1 : UInt8} {R F : Mem 64 → Prop} {pT : BitVec 64} {tBs : List UInt8}
    {m : Mem 64} {Jp : Cont []}
    (houtL : out0.length = 14)
    (hm : (Eq (out0.At out14Ptr) ⋆ R) m)
    (hfb : X509FrameBytesReadable ro m F pT tBs)
    (hJp : ∀ m', (Eq (((out0.set 0 c0).set 1 c1).At out14Ptr) ⋆ R) m' →
      X509FrameBytesReadable ro m' F pT tBs → Jp () m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun o0 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var out14Ptr, Arg.var o0.fst, ()) } fun p0 =>
       .let_ { sig := [i32], code := OpCode.trunc 32 8,
               args := (Arg.imm (BitVec.ofNat 32 c0.toNat), ()) } fun v0 =>
       .store (t := i8) (Arg.var v0.fst) (Arg.var p0.fst)
       (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1#32, ()) } fun o1 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var out14Ptr, Arg.var o1.fst, ()) } fun p1 =>
        .let_ { sig := [i32], code := OpCode.trunc 32 8,
                args := (Arg.imm (BitVec.ofNat 32 c1.toNat), ()) } fun v1 =>
        .store (t := i8) (Arg.var v1.fst) (Arg.var p1.fst) (.jump Jp ()))) m := by
  have ht0 : BitVec.setWidth 8 (BitVec.ofNat 32 c0.toNat) = c0.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp
  have ht1 : BitVec.setWidth 8 (BitVec.ofNat 32 c1.toNat) = c1.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨s0, m1⟩ := store_u8_at_off (p := out14Ptr) (bs := out0) 0 c0 (by omega) (by omega) hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at s0 m1
  obtain ⟨s1, m2⟩ := store_u8_at_off (p := out14Ptr) (bs := out0.set 0 c0) 1 c1
    (by simp [houtL]) (by simp [houtL]) m1
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  rw [Base.bv64_signExtend_zero, BitVec.add_zero, Base.bv64_signExtend_one, ht0, ht1]
  exact ⟨s0, s1, hJp _ m2 (frameBytesReadable_store s1 (frameBytesReadable_store s0 hfb))⟩

/-- GeneralizedTime (`0x18`, `YYYYMMDDHHMMSSZ`) parsing branch of `asym_check_der_time`. -/
private theorem wpRoInd_time_gen {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {vPtr out14Ptr pT : BitVec 64} {v : CBS}
    {bsRest : List UInt8} {R : Mem 64 → Prop} {m1 : Mem 64} {dT : Cont [i32]} {JCal : Cont []}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hv0 : vPtr ≠ 0#64) (hpTNe : pT ≠ 0#64) (hvDataNe : v.data ≠ 0#64)
    (hbsLen : (0x18 :: bsRest).length = v.len.toNat)
    (hm1S : (region pT 16 ⋆ Eq (v.At vPtr) ⋆ region out14Ptr 14 ⋆ R) m1)
    (hfb1 : X509FrameBytesReadable ro m1 R v.data (0x18 :: bsRest))
    (hFailT : ∀ mOut, (region pT 16 ⋆ region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) mOut →
      parseDerTime14 (0x18 :: bsRest) = none → dT (0#32, ()) mOut)
    (hJCal : ∀ mC (t14 rem : List UInt8) (ht14L : t14.length = 14),
      (∀ i (hi : i < 14), 0x30 ≤ (t14[i]'(by omega)).toNat ∧ (t14[i]'(by omega)).toNat ≤ 0x39) →
      (region pT 16 ⋆ Eq (CBS.At
        { data := v.data + BitVec.ofNat 64 ((0x18 :: bsRest).length - rem.length),
          len := BitVec.ofNat 64 rem.length } vPtr) ⋆ Eq (t14.At out14Ptr) ⋆ R) mC →
      parseDerTime14Raw (0x18 :: bsRest) = some (t14, rem) → JCal () mC) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pT 16) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region pT 16) m_out)
      (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 24#32, ()) } fun tg =>
       .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
         (Arg.var vPtr, Arg.var tg.fst, Arg.var pT, ()) fun r =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun ok =>
       .jnz (Arg.var ok.fst)
         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pT, Arg.imm 8#64, ()) } fun lp =>
          .load i64 (Arg.var lp.fst) fun tl =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var tl, Arg.imm 15#64, ()) } fun n15 =>
          .jnz (Arg.var n15.fst) (.jump dT (Arg.imm 0#32, ()))
            (.load i64 (Arg.var pT) fun td =>
             .let_ { sig := [i32], code := OpCode.sext 32 64,
                     args := (Arg.imm 14#32, ()) } fun s14 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var td, Arg.var s14.fst, ()) } fun zp =>
             .load i8 (Arg.var zp.fst) fun zb =>
             .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var zb, ()) } fun zw =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var zw.fst, Arg.imm 90#32, ()) } fun nz =>
             .jnz (Arg.var nz.fst) (.jump dT (Arg.imm 0#32, ()))
               (.group (sig := [[i64]]) (fun Jl => Blocks.cons (fun iv =>
                 .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                         args := (Arg.var iv.fst, Arg.imm 14#64, ()) } fun lt =>
                 .jnz (Arg.var lt.fst)
                   (.load i64 (Arg.var pT) fun d1 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var d1, Arg.var iv.fst, ()) } fun a1 =>
                    .load i8 (Arg.var a1.fst) fun b1 =>
                    .let_ { sig := [i8], code := OpCode.zext 8 32,
                            args := (Arg.var b1, ()) } fun w1 =>
                    .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                            args := (Arg.var w1.fst, Arg.imm 48#32, ()) } fun lo =>
                    .jnz (Arg.var lo.fst) (.jump dT (Arg.imm 0#32, ()))
                      (.load i64 (Arg.var pT) fun d2 =>
                       .let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var d2, Arg.var iv.fst, ()) } fun a2 =>
                       .load i8 (Arg.var a2.fst) fun b2 =>
                       .let_ { sig := [i8], code := OpCode.zext 8 32,
                               args := (Arg.var b2, ()) } fun w2 =>
                       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                               args := (Arg.var w2.fst, Arg.imm 57#32, ()) } fun hi =>
                       .jnz (Arg.var hi.fst) (.jump dT (Arg.imm 0#32, ()))
                         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var out14Ptr, Arg.var iv.fst, ()) } fun dp =>
                          .load i64 (Arg.var pT) fun d3 =>
                          .let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var d3, Arg.var iv.fst, ()) } fun a3 =>
                          .load i8 (Arg.var a3.fst) fun b3 =>
                          .store (t := i8) (Arg.var b3) (Arg.var dp.fst)
                            (.let_ { sig := [i32], code := OpCode.sext 32 64,
                                     args := (Arg.imm 1#32, ()) } fun one =>
                             .let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var iv.fst, Arg.var one.fst, ()) } fun nx =>
                             .jump Jl.fst (Arg.var nx.fst, ())))))
                   (.jump JCal ())) Blocks.nil) fun Jl =>
                 .jump Jl.fst (Arg.imm 0#64, ()))))
         (.jump dT (Arg.imm 0#32, ()))) m1 := by
  refine wpRoInd_call_der_u32_jnz hDer hv0 hpTNe hvDataNe hbsLen
    (by fperm hm1S) (frameBytesReadable_weaken_R hfb1
      (fun _ hmr => ⟨region out14Ptr 14, by fperm hmr⟩)) ?_ ?_
  · intro hNone
    have hN : parseDerTime14 (0x18 :: bsRest) = none := by
      unfold parseDerTime14; have h18n : derGetTlv (0x18 :: bsRest) 0x18 = none := hNone
      simp [h18n]
    exact hFailT m1 (by have r := cbs_At_to_region (p := vPtr) (by fperm hm1S); fperm r) hN
  · intro tBs rem m2 hD18 hhdr18 hsum18 _ _ hm2 hdom2 _ _
    let hdr18 := (0x18 :: bsRest).length - (tBs.length + rem.length)
    let v' : CBS := { data := v.data + BitVec.ofNat 64 hdr18 + BitVec.ofNat 64 tBs.length,
                      len := BitVec.ofNat 64 rem.length }
    let cT : CBS := { data := v.data + BitVec.ofNat 64 hdr18, len := BitVec.ofNat 64 tBs.length }
    have hm2Reg : (region pT 16 ⋆ region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) m2 := by
      have r1 := cbs_At_to_region (p := pT) (by fperm hm2)
      have r2 := cbs_At_to_region (p := vPtr) (by fperm r1); fperm r2
    have hTfit : tBs.length < 2 ^ 64 := by have := v.len.isLt; omega
    have hfbT : X509FrameBytesReadable ro m2 R cT.data tBs := by
      have h := frameBytesReadable_slice (frameBytesReadable_ro_inter hfb1
        (mem_inter_ro_of_same_dom hdom2)) (off := hdr18) (len := tBs.length)
        (by omega) (hbsLen ▸ Nat.le_of_lt v.len.isLt)
      have hv := (derGetTlv_some_slice hD18).2.2.1; exact hv.symm ▸ h
    refine ⟨cT.len, load_cbs_len_ro (p := pT) (by fperm hm2), ?_⟩
    by_cases ht15 : tBs.length ≠ 15
    · have hNe15 : (cT.len != 15#64) = true := by
        rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
        simp [cT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTfit] at this; exact ht15 this
      have hN : parseDerTime14 (0x18 :: bsRest) = none := by
        unfold parseDerTime14
        have h18s : derGetTlv (0x18 :: bsRest) 0x18 = some (tBs, rem) := hD18
        simp [h18s, ht15]
      exact ⟨fun _ => hFailT m2 hm2Reg hN, fun hf => absurd (hNe15.symm.trans hf) (by decide)⟩
    have htEq15 : tBs.length = 15 := Classical.not_not.mp ht15
    have hEq15 : (cT.len != 15#64) = false := by simp [cT, htEq15]
    refine ⟨fun ht => absurd (hEq15.symm.trans ht) (by decide), fun _ => ?_⟩
    have hBrT : BytesReadable ro m2 cT.data tBs :=
      bytesReadable_of_frame (by fperm hm2 : (_ ⋆ R) m2) hfbT
    have hLdT14 := load_byte_of_bytesReadable hBrT (i := 14) (by omega) hTfit
    refine ⟨cT.data, load_cbs_data_ro (p := pT) (by fperm hm2),
      (tBs[14]'(by omega)).toBitVec, by
        dsimp only [Arg.val, lift2, i64]
        rw [show BitVec.signExtend 64 14#32 = 14#64 by decide]; exact hLdT14, ?_⟩
    have hGet14 : tBs.getD 14 0 = tBs[14]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 14 < tBs.length)]
    by_cases hz : tBs[14]'(by omega) ≠ 0x5a
    · have hNeZ : (BitVec.setWidth 32 (tBs[14]'(by omega)).toBitVec != 90#32) = true := by
        rw [bne_iff_ne]; intro heq; exact hz ((bv8_zext32_eq_iff _ 0x5a).mp heq)
      have hN : parseDerTime14 (0x18 :: bsRest) = none := by
        unfold parseDerTime14
        have h18s : derGetTlv (0x18 :: bsRest) 0x18 = some (tBs, rem) := hD18
        simp [h18s, htEq15, hz]
      exact ⟨fun _ => hFailT m2 hm2Reg hN, fun hf => absurd (hNeZ.symm.trans hf) (by decide)⟩
    have hzEq : tBs[14]'(by omega) = 0x5a := Classical.not_not.mp hz
    have hEqZ : (BitVec.setWidth 32 (tBs[14]'(by omega)).toBitVec != 90#32) = false := by
      rw [hzEq]; rfl
    refine ⟨fun ht => absurd (hEqZ.symm.trans ht) (by decide), fun _ => ?_⟩
    obtain ⟨out0, hout0L, hm2B⟩ := region_to_bytes_sep (p := out14Ptr) (n := 14) (by fperm hm2)
    refine wpRoInd_loop_group (fun remK (idx, ()) mL =>
        ∃ (k : Nat) (_ : k ≤ 14) (buf : List UInt8),
          remK = 14 - k ∧ idx = BitVec.ofNat 64 k ∧ buf.length = 14 ∧
          buf.take k = tBs.take k ∧
          (∀ j (hj : j < k), 0x30 ≤ (tBs[j]'(by omega)).toNat ∧
            (tBs[j]'(by omega)).toNat ≤ 0x39) ∧
          (Eq (v'.At vPtr) ⋆ Eq (cT.At pT) ⋆ Eq (buf.At out14Ptr) ⋆ R) mL ∧
          X509FrameBytesReadable ro mL R cT.data tBs) ?_ fun Jl hJl =>
      hJl 14 (0#64, ()) m2 ⟨0, Nat.zero_le 14, out0, rfl, rfl, hout0L, rfl,
        fun _ hj => absurd hj (Nat.not_lt_zero _), by fperm hm2B, hfbT⟩
    intro Jl _ ⟨idx, ⟨⟩⟩ mL ihL ⟨k, hk, buf, _, hidx, hbufL, hbufTake, hPrev, hmL, hfbTL⟩
    subst hidx; dsimp only [Blocks.get]
    have hmLReg : (region pT 16 ⋆ region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) mL := by
      have r1 := cbs_At_to_region (p := pT) (by fperm hmL)
      have r2 := cbs_At_to_region (p := vPtr) (by fperm r1)
      have r3 := bytes_to_region_sep (p := out14Ptr) hbufL (by fperm r2); fperm r3
    by_cases hklt : k < 14
    · have hUlt : (BitVec.ofNat 64 k).ult 14#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          show (14#64 : BitVec 64).toNat = 14 from rfl, decide_eq_true_eq]; exact hklt
      refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
      have hBrTL : BytesReadable ro mL cT.data tBs :=
        bytesReadable_of_frame (by fperm hmL : (_ ⋆ R) mL) hfbTL
      let bk := tBs[k]'(by omega)
      have hLdk := load_byte_of_bytesReadable hBrTL (i := k) (by omega) hTfit
      refine ⟨cT.data, load_cbs_data_ro (p := pT) (by fperm hmL), bk.toBitVec, hLdk, ?_⟩
      by_cases hLo : bk.toNat < 0x30
      · have hB : (BitVec.setWidth 32 bk.toBitVec).ult 48#32 = true := by
          simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
            UInt8.toNat_toBitVec, show (48#32 : BitVec 32).toNat = 0x30 from rfl,
            decide_eq_true_eq]; exact hLo
        have hAllF : (tBs.take 14).all (fun b => decide (0x30 ≤ b.toNat) &&
            decide (b.toNat ≤ 0x39)) = false := by
          apply Bool.eq_false_iff.mpr; intro hall
          have h := (list_all_take_iff tBs 14 (by omega) _).mp hall k hklt
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          have : bk = tBs[k]'(by omega) := rfl; rw [← this] at h; omega
        have hN : parseDerTime14 (0x18 :: bsRest) = none := by
          unfold parseDerTime14
          have h18s : derGetTlv (0x18 :: bsRest) 0x18 = some (tBs, rem) := hD18
          simp [h18s, htEq15, hzEq, hAllF]
        exact ⟨fun _ => hFailT mL hmLReg hN, fun hf => absurd (hB.symm.trans hf) (by decide)⟩
      have hBF : (BitVec.setWidth 32 bk.toBitVec).ult 48#32 = false := by
        simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
          UInt8.toNat_toBitVec, show (48#32 : BitVec 32).toNat = 0x30 from rfl,
          decide_eq_false_iff_not]; exact hLo
      refine ⟨fun ht => absurd (hBF.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨cT.data, load_cbs_data_ro (p := pT) (by fperm hmL), bk.toBitVec, hLdk, ?_⟩
      by_cases hHi : 0x39 < bk.toNat
      · have hB : (57#32 : BitVec 32).ult (BitVec.setWidth 32 bk.toBitVec) = true := by
          simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
            UInt8.toNat_toBitVec, show (57#32 : BitVec 32).toNat = 0x39 from rfl,
            decide_eq_true_eq]; exact hHi
        have hAllF : (tBs.take 14).all (fun b => decide (0x30 ≤ b.toNat) &&
            decide (b.toNat ≤ 0x39)) = false := by
          apply Bool.eq_false_iff.mpr; intro hall
          have h := (list_all_take_iff tBs 14 (by omega) _).mp hall k hklt
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          have : bk = tBs[k]'(by omega) := rfl; rw [← this] at h; omega
        have hN : parseDerTime14 (0x18 :: bsRest) = none := by
          unfold parseDerTime14
          have h18s : derGetTlv (0x18 :: bsRest) 0x18 = some (tBs, rem) := hD18
          simp [h18s, htEq15, hzEq, hAllF]
        exact ⟨fun _ => hFailT mL hmLReg hN, fun hf => absurd (hB.symm.trans hf) (by decide)⟩
      have hHiF : (57#32 : BitVec 32).ult (BitVec.setWidth 32 bk.toBitVec) = false := by
        simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
          UInt8.toNat_toBitVec, show (57#32 : BitVec 32).toNat = 0x39 from rfl,
          decide_eq_false_iff_not]; exact hHi
      refine ⟨fun ht => absurd (hHiF.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨cT.data, load_cbs_data_ro (p := pT) (by fperm hmL), bk.toBitVec, hLdk, ?_⟩
      obtain ⟨hst, hmL'⟩ := store_u8_at_off (p := out14Ptr) (bs := buf) k bk (by omega) (by omega)
        (by fperm hmL)
      refine ⟨hst, ?_⟩
      have hAdd1 : BitVec.ofNat 64 k + BitVec.signExtend 64 (1 : BitVec 32) =
          BitVec.ofNat 64 (k + 1) := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
      change Jl (BitVec.ofNat 64 k + BitVec.signExtend 64 (1 : BitVec 32), ())
        (storeMem mL i8 (out14Ptr + BitVec.ofNat 64 k) bk.toBitVec)
      rw [hAdd1]
      have hTakeNext : (buf.set k bk).take (k + 1) = tBs.take (k + 1) := by
        rw [List.take_succ_eq_append_getElem (by simp [hbufL]; omega), List.getElem_set_self,
          List.take_set_of_le (Nat.le_refl _), hbufTake,
          List.take_succ_eq_append_getElem (by omega)]
      exact ihL (14 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
        ⟨k + 1, by omega, buf.set k bk, rfl, rfl, by simp [hbufL], hTakeNext,
          fun j hj => by
            by_cases hjk : j = k
            · subst hjk; dsimp only [bk] at hLo hHi; omega
            · exact hPrev j (by omega),
          by fperm hmL', frameBytesReadable_store hst hfbTL⟩
    · have hk14 : k = 14 := by omega
      subst hk14
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      have hBufEq : buf = tBs.take 14 := by rw [← hbufTake, ← hbufL, List.take_length]
      have hDigs14 : ∀ j (hj : j < 14),
          0x30 ≤ ((tBs.take 14)[j]'(by simp [htEq15]; omega)).toNat ∧
          ((tBs.take 14)[j]'(by simp [htEq15]; omega)).toNat ≤ 0x39 := fun j hj => by
        rw [List.getElem_take]; exact hPrev j hj
      have hConsEq : (0x18 :: bsRest).length - rem.length = hdr18 + tBs.length := by omega
      have hv'Eq : v' =
          ({ data := v.data + BitVec.ofNat 64 ((0x18 :: bsRest).length - rem.length),
             len := BitVec.ofNat 64 rem.length } : CBS) := by
        dsimp only [v']; congr 1; rw [hConsEq, BitVec.ofNat_add, BitVec.add_assoc]
      have hAllT : (tBs.take 14).all (fun b => decide (0x30 ≤ b.toNat) &&
          decide (b.toNat ≤ 0x39)) = true :=
        (list_all_take_iff tBs 14 (by omega) _).mpr fun j hj => by
          have := hPrev j hj; simp [this.1, this.2]
      refine hJCal mL (tBs.take 14) rem (by simp [htEq15]) hDigs14
        (by rw [← hBufEq, ← hv'Eq]
            have r := cbs_At_to_region (p := pT) (by fperm hmL); fperm r) ?_
      unfold parseDerTime14Raw
      have h18s : derGetTlv (0x18 :: bsRest) 0x18 = some (tBs, rem) := hD18
      simp only [h18s, htEq15, hGet14, hzEq, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hAllT, Bool.not_true]

/-- Canonical FrameCalc V2.9 WP proof for `asym_check_der_time`. -/
public theorem asym_check_der_time_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro)) :
    ∀ a m Q X, asymCheckDerTimeSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_check_der_time_body a m Q X := by
  rintro ⟨vPtr, out14Ptr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_check_der_time_body
  dsimp only [asymCheckDerTimeSpec] at hspec
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pT m1 hm1 hDisj1 hNull1 dT hdT => ?_
  have hRetNull : Q (0#32, ()) m → dT (0#32, ()) m1 := fun hq =>
    hdT (0#32, ()) m1 (Eq m) (by fperm hm1) fun _ heq => heq ▸ hq
  by_cases hv0 : vPtr = 0#64
  · subst hv0; rw [ite_eq_left (Or.inl rfl)] at hspec
    exact wpRoInd_jnz_eq0_zero (hRetNull hspec)
  refine wpRoInd_jnz_eq0_ne hv0 ?_
  by_cases ho0 : out14Ptr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr rfl)] at hspec
    exact wpRoInd_jnz_eq0_zero (hRetNull hspec)
  refine wpRoInd_jnz_eq0_ne ho0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hv0 h; exact ho0 h)] at hspec
  obtain ⟨v, R0, hmV0, hBody⟩ := hspec
  have hLdVLen1 : loadVal (roLoadMem ro.mem m1) i64 (vPtr + 8#64) = some v.len :=
    load_cbs_len_ro (p := vPtr) (by have h := sep_subst_eq_l (by fperm hm1) hmV0; fperm h)
  refine ⟨v.len, hLdVLen1, ?_⟩
  by_cases hvl0 : v.len = 0#64
  · rw [ite_eq_left hvl0] at hBody; rw [hvl0]; exact wpRoInd_jnz_eq0_zero (hRetNull hBody)
  refine wpRoInd_jnz_eq0_ne hvl0 ?_
  rw [ite_eq_right hvl0] at hBody
  obtain ⟨hNull, hvDataNe, bs, R, hbsLen, hmVOut, hfb0, hMatch⟩ := hBody
  obtain ⟨hNull1', hpTNe⟩ := hNull1 hNull
  have hBsPos : 0 < bs.length := by
    have : v.len.toNat ≠ 0 := fun hz => hvl0 (BitVec.eq_of_toNat_eq hz); omega
  rcases bs with _ | ⟨b0, bsRest⟩
  · simp at hBsPos
  have hm1S : (region pT 16 ⋆ Eq (v.At vPtr) ⋆ region out14Ptr 14 ⋆ R) m1 := by
    have h := sep_subst_eq_l (by fperm hm1) hmVOut; fperm h
  have hfb1 : X509FrameBytesReadable ro m1 R v.data (b0 :: bsRest) :=
    frameBytesReadable_ro_inter hfb0 hDisj1
  have hFailT : ∀ mOut, (region pT 16 ⋆ region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) mOut →
      parseDerTime14 (b0 :: bsRest) = none → dT (0#32, ()) mOut := fun mOut hmO hNone => by
    rw [hNone] at hMatch
    exact hdT (0#32, ()) mOut (region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) (by fperm hmO) hMatch
  let CalPre : Tup Val [] → Mem 64 → Prop := fun () mC =>
    ∃ (t14 rem : List UInt8) (ht14L : t14.length = 14),
      (∀ i (hi : i < 14), 0x30 ≤ (t14[i]'(by omega)).toNat ∧ (t14[i]'(by omega)).toNat ≤ 0x39) ∧
      (region pT 16 ⋆ Eq (CBS.At
        { data := v.data + BitVec.ofNat 64 ((b0 :: bsRest).length - rem.length),
          len := BitVec.ofNat 64 rem.length } vPtr) ⋆ Eq (t14.At out14Ptr) ⋆ R) mC ∧
      parseDerTime14Raw (b0 :: bsRest) = some (t14, rem)
  refine wpRoInd_join_group CalPre ?_ ?_
  · rintro _ ⟨⟩ mC ⟨t14, rem, ht14L, hDigs, hmC, hParsed⟩
    dsimp only [Blocks.get]
    have hLd14 : ∀ (i : Nat) (hi : i < 14),
        loadVal (roLoadMem ro.mem mC) i8 (out14Ptr + BitVec.ofNat 64 i) =
          some (t14[i]'(by omega)).toBitVec := fun i hi =>
      Base.load_byte_off_ro ro out14Ptr t14 14 i (region pT 16 ⋆ Eq (({
          data := v.data + BitVec.ofNat 64 ((b0 :: bsRest).length - rem.length),
          len := BitVec.ofNat 64 rem.length } : CBS).At vPtr) ⋆ R) mC ht14L hi (by decide)
        (by fperm hmC)
    have hse : ∀ k : Nat, k < 14 →
        BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
      intro k hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | decide | omega
    have hLdIdx : ∀ (k : Nat) (hk : k < 14),
        loadVal (roLoadMem ro.mem mC) i8
          (out14Ptr + BitVec.signExtend 64 (BitVec.ofNat 32 k)) =
          some (t14[k]'(by omega)).toBitVec := fun k hk => by rw [hse k hk]; exact hLd14 k hk
    refine wpRoInd_load_dec2 ht14L (off := 0) (by decide)
      (hDigs 0 (by decide)) (hDigs 1 (by decide)) (hLdIdx 0 (by decide)) (hLdIdx 1 (by decide)) ?_
    refine wpRoInd_load_dec2 ht14L (off := 2) (by decide)
      (hDigs 2 (by decide)) (hDigs 3 (by decide)) (hLdIdx 2 (by decide)) (hLdIdx 3 (by decide)) ?_
    refine wpRoInd_load_dec2 ht14L (off := 4) (by decide)
      (hDigs 4 (by decide)) (hDigs 5 (by decide)) (hLdIdx 4 (by decide)) (hLdIdx 5 (by decide)) ?_
    refine wpRoInd_load_dec2 ht14L (off := 6) (by decide)
      (hDigs 6 (by decide)) (hDigs 7 (by decide)) (hLdIdx 6 (by decide)) (hLdIdx 7 (by decide)) ?_
    refine wpRoInd_load_dec2 ht14L (off := 8) (by decide)
      (hDigs 8 (by decide)) (hDigs 9 (by decide)) (hLdIdx 8 (by decide)) (hLdIdx 9 (by decide)) ?_
    refine wpRoInd_load_dec2 ht14L (off := 10) (by decide) (hDigs 10 (by decide))
      (hDigs 11 (by decide)) (hLdIdx 10 (by decide)) (hLdIdx 11 (by decide)) ?_
    refine wpRoInd_load_dec2 ht14L (off := 12) (by decide) (hDigs 12 (by decide))
      (hDigs 13 (by decide)) (hLdIdx 12 (by decide)) (hLdIdx 13 (by decide)) ?_
    exact wpRoInd_time_calendar ht14L hDigs hmC hParsed hFailT fun hOk => by
      rw [hOk] at hMatch; exact hdT (1#32, ()) mC _ (by fperm hmC) hMatch
  · intro JCal hJCal
    have hLdVData : loadVal (roLoadMem ro.mem m1) i64 vPtr = some v.data :=
      load_cbs_data_ro (p := vPtr) (by fperm hm1S)
    have hBr1 : BytesReadable ro m1 v.data (b0 :: bsRest) :=
      bytesReadable_of_frame (by fperm hm1S : (_ ⋆ R) m1) hfb1
    have hLdB0 := load_byte_of_bytesReadable hBr1 (i := 0) (by simp) (hbsLen ▸ v.len.isLt)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLdB0
    refine ⟨v.data, hLdVData, b0.toBitVec, by
      dsimp only [Arg.val, lift2, i64]
      rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
      exact hLdB0, ?_⟩
    by_cases h17 : b0 = 0x17
    · subst h17
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      refine wpRoInd_call_der_u32_jnz hDer hv0 hpTNe hvDataNe hbsLen
        (by fperm hm1S) (frameBytesReadable_weaken_R hfb1
          (fun _ hmr => ⟨region out14Ptr 14, by fperm hmr⟩)) ?_ ?_
      · intro hNone
        have hN : parseDerTime14 (0x17 :: bsRest) = none := by
          unfold parseDerTime14; have h17n : derGetTlv (0x17 :: bsRest) 0x17 = none := hNone
          simp [h17n]
        exact hFailT m1 (by have r := cbs_At_to_region (p := vPtr) (by fperm hm1S); fperm r) hN
      · intro tBs rem m2 hD17 hhdr17 hsum17 _ _ hm2 hdom2 _ _
        let hdr17 := (0x17 :: bsRest).length - (tBs.length + rem.length)
        let v' : CBS := { data := v.data + BitVec.ofNat 64 hdr17 + BitVec.ofNat 64 tBs.length,
                          len := BitVec.ofNat 64 rem.length }
        let cT : CBS := { data := v.data + BitVec.ofNat 64 hdr17,
                          len := BitVec.ofNat 64 tBs.length }
        have hm2Reg : (region pT 16 ⋆ region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) m2 := by
          have r1 := cbs_At_to_region (p := pT) (by fperm hm2)
          have r2 := cbs_At_to_region (p := vPtr) (by fperm r1); fperm r2
        have hTfit : tBs.length < 2 ^ 64 := by have := v.len.isLt; omega
        have hfbT : X509FrameBytesReadable ro m2 R cT.data tBs := by
          have h := frameBytesReadable_slice (frameBytesReadable_ro_inter hfb1
            (mem_inter_ro_of_same_dom hdom2)) (off := hdr17) (len := tBs.length)
            (by omega) (hbsLen ▸ Nat.le_of_lt v.len.isLt)
          have hv := (derGetTlv_some_slice hD17).2.2.1; exact hv.symm ▸ h
        refine ⟨cT.len, load_cbs_len_ro (p := pT) (by fperm hm2), ?_⟩
        by_cases ht13 : tBs.length ≠ 13
        · have hNe13 : (cT.len != 13#64) = true := by
            rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
            simp [cT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTfit] at this; exact ht13 this
          have hN : parseDerTime14 (0x17 :: bsRest) = none := by
            unfold parseDerTime14
            have h17s : derGetTlv (0x17 :: bsRest) 0x17 = some (tBs, rem) := hD17
            simp [h17s, ht13]
          exact ⟨fun _ => hFailT m2 hm2Reg hN, fun hf => absurd (hNe13.symm.trans hf) (by decide)⟩
        have htEq13 : tBs.length = 13 := Classical.not_not.mp ht13
        have hEq13 : (cT.len != 13#64) = false := by simp [cT, htEq13]
        refine ⟨fun ht => absurd (hEq13.symm.trans ht) (by decide), fun _ => ?_⟩
        have hBrT : BytesReadable ro m2 cT.data tBs :=
          bytesReadable_of_frame (by fperm hm2 : (_ ⋆ R) m2) hfbT
        have hLdT : ∀ (i : Nat) (hi : i < 13),
            loadVal (roLoadMem ro.mem m2) i8 (cT.data + BitVec.ofNat 64 i) =
              some (tBs[i]'(by omega)).toBitVec := fun i hi =>
          load_byte_of_bytesReadable hBrT (by omega) hTfit
        refine ⟨cT.data, load_cbs_data_ro (p := pT) (by fperm hm2),
          (tBs[12]'(by omega)).toBitVec, by
            dsimp only [Arg.val, lift2, i64]
            rw [show BitVec.signExtend 64 (12 : BitVec 32) = 12#64 by decide]
            exact hLdT 12 (by decide), ?_⟩
        have hGet12 : tBs.getD 12 0 = tBs[12]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 12 < tBs.length)]
        by_cases hz : tBs[12]'(by omega) ≠ 0x5a
        · have hNeZ : (BitVec.setWidth 32 (tBs[12]'(by omega)).toBitVec != 90#32) = true := by
            rw [bne_iff_ne]; intro heq; exact hz ((bv8_zext32_eq_iff _ 0x5a).mp heq)
          have hN : parseDerTime14 (0x17 :: bsRest) = none := by
            unfold parseDerTime14
            have h17s : derGetTlv (0x17 :: bsRest) 0x17 = some (tBs, rem) := hD17
            simp [h17s, htEq13, hz]
          exact ⟨fun _ => hFailT m2 hm2Reg hN, fun hf => absurd (hNeZ.symm.trans hf) (by decide)⟩
        have hzEq : tBs[12]'(by omega) = 0x5a := Classical.not_not.mp hz
        have hEqZ : (BitVec.setWidth 32 (tBs[12]'(by omega)).toBitVec != 90#32) = false := by
          rw [hzEq]; rfl
        refine ⟨fun ht => absurd (hEqZ.symm.trans ht) (by decide), fun _ => ?_⟩
        refine wpRoInd_loop_pure (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
          (μ := fun i => 12 - i)
          (Inv := fun i => ∃ (_ : i ≤ 12), ∀ j (hj : j < i),
            0x30 ≤ (tBs[j]'(by omega)).toNat ∧ (tBs[j]'(by omega)).toNat ≤ 0x39)
          (hentry := fun J hJ => hJ 0 ⟨Nat.zero_le 12, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
          (hbody := fun J i ⟨hi, hPrev⟩ ih => by
            dsimp only [Blocks.get]
            by_cases hilt : i < 12
            · have hUlt : (BitVec.ofNat 64 i).ult 12#64 = true := by
                simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
                  show (12#64 : BitVec 64).toNat = 12 from rfl, decide_eq_true_eq]; exact hilt
              refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
              refine ⟨cT.data, load_cbs_data_ro (p := pT) (by fperm hm2),
                (tBs[i]'(by omega)).toBitVec, hLdT i (by omega), ?_⟩
              let bi := tBs[i]'(by omega)
              by_cases hLo : bi.toNat < 0x30
              · have hB : (BitVec.setWidth 32 bi.toBitVec).ult 48#32 = true := by
                  simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                    UInt8.toNat_toBitVec, show (48#32 : BitVec 32).toNat = 0x30 from rfl,
                    decide_eq_true_eq]; exact hLo
                have hAllF : (tBs.take 12).all (fun b => decide (0x30 ≤ b.toNat) &&
                    decide (b.toNat ≤ 0x39)) = false := by
                  apply Bool.eq_false_iff.mpr; intro hall
                  have h := (list_all_take_iff tBs 12 (by omega) _).mp hall i hilt
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                  have : bi = tBs[i]'(by omega) := rfl; rw [← this] at h; omega
                have hN : parseDerTime14 (0x17 :: bsRest) = none := by
                  unfold parseDerTime14
                  have h17s : derGetTlv (0x17 :: bsRest) 0x17 = some (tBs, rem) := hD17
                  simp [h17s, htEq13, hzEq, hAllF]
                exact ⟨fun _ => hFailT m2 hm2Reg hN,
                  fun hf => absurd (hB.symm.trans hf) (by decide)⟩
              have hBF : (BitVec.setWidth 32 bi.toBitVec).ult 48#32 = false := by
                simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                  UInt8.toNat_toBitVec, show (48#32 : BitVec 32).toNat = 0x30 from rfl,
                  decide_eq_false_iff_not]; exact hLo
              refine ⟨fun ht => absurd (hBF.symm.trans ht) (by decide), fun _ => ?_⟩
              refine ⟨cT.data, load_cbs_data_ro (p := pT) (by fperm hm2),
                bi.toBitVec, hLdT i (by omega), ?_⟩
              by_cases hHi : 0x39 < bi.toNat
              · have hB : (57#32 : BitVec 32).ult (BitVec.setWidth 32 bi.toBitVec) = true := by
                  simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                    UInt8.toNat_toBitVec, show (57#32 : BitVec 32).toNat = 0x39 from rfl,
                    decide_eq_true_eq]; exact hHi
                have hAllF : (tBs.take 12).all (fun b => decide (0x30 ≤ b.toNat) &&
                    decide (b.toNat ≤ 0x39)) = false := by
                  apply Bool.eq_false_iff.mpr; intro hall
                  have h := (list_all_take_iff tBs 12 (by omega) _).mp hall i hilt
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                  have : bi = tBs[i]'(by omega) := rfl; rw [← this] at h; omega
                have hN : parseDerTime14 (0x17 :: bsRest) = none := by
                  unfold parseDerTime14
                  have h17s : derGetTlv (0x17 :: bsRest) 0x17 = some (tBs, rem) := hD17
                  simp [h17s, htEq13, hzEq, hAllF]
                exact ⟨fun _ => hFailT m2 hm2Reg hN,
                  fun hf => absurd (hB.symm.trans hf) (by decide)⟩
              have hHiF : (57#32 : BitVec 32).ult (BitVec.setWidth 32 bi.toBitVec) = false := by
                simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                  UInt8.toNat_toBitVec, show (57#32 : BitVec 32).toNat = 0x39 from rfl,
                  decide_eq_false_iff_not]; exact hHi
              refine ⟨fun ht => absurd (hHiF.symm.trans ht) (by decide), fun _ => ?_⟩
              have hAdd : BitVec.ofNat 64 i + BitVec.signExtend 64 (1 : BitVec 32) =
                  BitVec.ofNat 64 (i + 1) := by
                rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
              change J (BitVec.ofNat 64 i + BitVec.signExtend 64 (1 : BitVec 32), ()) m2
              rw [hAdd]
              exact ih (i + 1) (by omega)
                (show ∃ (_ : i + 1 ≤ 12), ∀ j (hj : j < i + 1),
                    0x30 ≤ (tBs[j]'(by omega)).toNat ∧ (tBs[j]'(by omega)).toNat ≤ 0x39 from
                  ⟨by omega, fun j hj => by
                    by_cases hji : j = i
                    · subst hji; dsimp only [bi] at hLo hHi; omega
                    · exact hPrev j (by omega)⟩)
            · have hi12 : i = 12 := by omega
              subst hi12
              refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
              let pfx : List UInt8 :=
                if decide (tBs.getD 0 0 ≥ 0x35) then [0x31, 0x39] else [0x32, 0x30]
              obtain ⟨out0, hout0L, hm2B⟩ := region_to_bytes_sep (p := out14Ptr) (n := 14)
                (by fperm hm2)
              refine wpRoInd_join_group (fun () mP =>
                  ∃ curOut : List UInt8, curOut.length = 14 ∧ curOut.take 2 = pfx ∧
                    (Eq (v'.At vPtr) ⋆ Eq (cT.At pT) ⋆ Eq (curOut.At out14Ptr) ⋆ R) mP ∧
                    X509FrameBytesReadable ro mP R cT.data tBs) ?_ ?_
              · rintro _ ⟨⟩ mP ⟨curOut, hcurL, hcurPfx, hmP, hfbTP⟩
                refine wpRoInd_loop_group (fun remK (idx, ()) mL =>
                    ∃ (k : Nat) (buf : List UInt8),
                      k ≤ 12 ∧ remK = 12 - k ∧ idx = BitVec.ofNat 64 k ∧
                      buf.length = 14 ∧ buf.take (k + 2) = pfx ++ tBs.take k ∧
                      (Eq (v'.At vPtr) ⋆ Eq (cT.At pT) ⋆ Eq (buf.At out14Ptr) ⋆ R) mL ∧
                      X509FrameBytesReadable ro mL R cT.data tBs) ?_ fun Jl hJl =>
                  hJl 12 (0#64, ()) mP ⟨0, curOut, Nat.zero_le 12, rfl, rfl, hcurL,
                    by simpa using hcurPfx, hmP, hfbTP⟩
                intro Jl _ ⟨idx, ⟨⟩⟩ mL ihL ⟨k, buf, hk, _, hidx, hbufL, hbufTake, hmL, hfbTL⟩
                subst hidx; dsimp only [Blocks.get]
                by_cases hklt : k < 12
                · have hUlt : (BitVec.ofNat 64 k).ult 12#64 = true := by
                    simp only [BitVec.ult, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                      show (12#64 : BitVec 64).toNat = 12 from rfl, decide_eq_true_eq]; exact hklt
                  refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
                  have hBrTL : BytesReadable ro mL cT.data tBs :=
                    bytesReadable_of_frame (by fperm hmL : (_ ⋆ R) mL) hfbTL
                  refine ⟨cT.data, load_cbs_data_ro (p := pT) (by fperm hmL),
                    (tBs[k]'(by omega)).toBitVec,
                    load_byte_of_bytesReadable hBrTL (by omega) hTfit, ?_⟩
                  have hOff2 : BitVec.ofNat 64 k + 2#64 = BitVec.ofNat 64 (k + 2) := by
                    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : k + 2 < 2 ^ 64)]
                  obtain ⟨hst, hmL'⟩ := store_u8_at_off (p := out14Ptr) (bs := buf) (k + 2)
                    (tBs[k]'(by omega)) (by omega) (by omega) (by fperm hmL)
                  change storeOk mL i8 (out14Ptr + (BitVec.ofNat 64 k + 2#64)) ∧ _
                  rw [hOff2]; refine ⟨hst, ?_⟩
                  have hAdd1 : BitVec.ofNat 64 k + BitVec.signExtend 64 (1 : BitVec 32) =
                      BitVec.ofNat 64 (k + 1) := by
                    rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
                    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
                  change Jl (BitVec.ofNat 64 k + BitVec.signExtend 64 (1 : BitVec 32), ())
                    (storeMem mL i8 (out14Ptr + (BitVec.ofNat 64 k + 2#64))
                      (tBs[k]'(by omega)).toBitVec)
                  rw [hOff2, hAdd1]
                  have hTakeNext : (buf.set (k + 2) (tBs[k]'(by omega))).take (k + 1 + 2) =
                      pfx ++ tBs.take (k + 1) := by
                    rw [show k + 1 + 2 = (k + 2) + 1 by omega,
                      List.take_succ_eq_append_getElem (by simp [hbufL]; omega),
                      List.getElem_set_self, List.take_set_of_le (Nat.le_refl _), hbufTake,
                      List.take_succ_eq_append_getElem (by omega), List.append_assoc]
                  exact ihL (12 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
                    ⟨k + 1, buf.set (k + 2) (tBs[k]'(by omega)), by omega, rfl, rfl,
                      by simp [hbufL], hTakeNext, by fperm hmL',
                      frameBytesReadable_store hst hfbTL⟩
                · have hk12 : k = 12 := by omega
                  subst hk12
                  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
                  have hBufEq : buf = pfx ++ tBs.take 12 := by
                    rw [show (12 : Nat) + 2 = 14 from rfl] at hbufTake
                    rw [← hbufTake, ← hbufL, List.take_length]
                  have hpL : pfx.length = 2 := by dsimp only [pfx]; split <;> rfl
                  have hDigs14 : ∀ j (hj : j < 14),
                      0x30 ≤ ((pfx ++ tBs.take 12)[j]'(by simp [hpL, htEq13]; omega)).toNat ∧
                      ((pfx ++ tBs.take 12)[j]'(by simp [hpL, htEq13]; omega)).toNat ≤ 0x39 := by
                    intro j hj
                    by_cases hj2 : j < 2
                    · rw [List.getElem_append_left (by omega)]
                      have h1 : 0x30 ≤ (0x31 : UInt8).toNat ∧ (0x31 : UInt8).toNat ≤ 0x39 :=
                        by decide
                      have h9 : 0x30 ≤ (0x39 : UInt8).toNat ∧ (0x39 : UInt8).toNat ≤ 0x39 :=
                        by decide
                      have h2 : 0x30 ≤ (0x32 : UInt8).toNat ∧ (0x32 : UInt8).toNat ≤ 0x39 :=
                        by decide
                      have h0 : 0x30 ≤ (0x30 : UInt8).toNat ∧ (0x30 : UInt8).toNat ≤ 0x39 :=
                        by decide
                      rcases j with _ | _ | _ <;> (try omega) <;>
                        (dsimp only [pfx]; split <;> assumption)
                    · simp only [List.getElem_append_right (by omega : pfx.length ≤ j),
                        hpL, List.getElem_take]
                      exact hPrev (j - 2) (by omega)
                  have hConsEq : (0x17 :: bsRest).length - rem.length = hdr17 + tBs.length := by
                    omega
                  have hv'Eq : v' =
                      ({ data := v.data + BitVec.ofNat 64 ((0x17 :: bsRest).length - rem.length),
                         len := BitVec.ofNat 64 rem.length } : CBS) := by
                    dsimp only [v']; congr 1; rw [hConsEq, BitVec.ofNat_add, BitVec.add_assoc]
                  have hAllT : (tBs.take 12).all (fun b => decide (0x30 ≤ b.toNat) &&
                      decide (b.toNat ≤ 0x39)) = true :=
                    (list_all_take_iff tBs 12 (by omega) _).mpr fun j hj => by
                      have := hPrev j hj; simp [this.1, this.2]
                  refine hJCal () mL ⟨pfx ++ tBs.take 12, rem,
                    by dsimp only [pfx]; split <;> simp [htEq13], hDigs14,
                    by rw [← hBufEq, ← hv'Eq]
                       have r := cbs_At_to_region (p := pT) (by fperm hmL); fperm r, ?_⟩
                  unfold parseDerTime14Raw
                  have h17s : derGetTlv (0x17 :: bsRest) 0x17 = some (tBs, rem) := hD17
                  simp only [h17s, htEq13, hGet12, hzEq, bne_self_eq_false, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte, hAllT, Bool.not_true, pfx]
              · intro Jp hJp
                refine ⟨cT.data, load_cbs_data_ro (p := pT) (by fperm hm2),
                  (tBs[0]'(by omega)).toBitVec, by
                    dsimp only [Arg.val, lift2, i64]
                    rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero,
                      BitVec.add_zero]
                    have h0 := hLdT 0 (by decide)
                    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0, ?_⟩
                have hGet0 : tBs.getD 0 0 = tBs[0]'(by omega) := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by omega : 0 < tBs.length)]
                have hUge : (53#32 : BitVec 32).ule
                    (BitVec.setWidth 32 (tBs[0]'(by omega)).toBitVec) =
                    decide (tBs.getD 0 0 ≥ 0x35) := by
                  rw [hGet0]
                  simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                    UInt8.toNat_toBitVec, show (53#32 : BitVec 32).toNat = 0x35 from rfl,
                    UInt8.le_iff_toNat_le, ge_iff_le]; rfl
                change ((53#32 : BitVec 32).ule (BitVec.setWidth 32 (tBs[0]'(by omega)).toBitVec) =
                  true → _) ∧ ((53#32 : BitVec 32).ule
                    (BitVec.setWidth 32 (tBs[0]'(by omega)).toBitVec) = false → _)
                rw [hUge]; by_cases h5 : tBs.getD 0 0 ≥ 0x35
                · rw [decide_eq_true h5]
                  refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
                  refine wpRoInd_store_pfx2 (c0 := 0x31) (c1 := 0x39) hout0L (by fperm hm2B) hfbT
                    fun mP' hmP' hfbP' => hJp () mP' ⟨(out0.set 0 0x31).set 1 0x39,
                      by simp [hout0L], ?_, by fperm hmP', hfbP'⟩
                  have hpfxEq : pfx = [0x31, 0x39] := by
                    dsimp only [pfx]; rw [decide_eq_true h5]; rfl
                  rw [hpfxEq]; apply List.ext_getElem
                  · simp [hout0L]
                  · intro j hj1 _; have hj2 : j < 2 := by simp [hout0L] at hj1; exact hj1
                    rcases j with _ | _ | _ <;> (try omega) <;> simp
                · rw [decide_eq_false h5]
                  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
                  refine wpRoInd_store_pfx2 (c0 := 0x32) (c1 := 0x30) hout0L (by fperm hm2B) hfbT
                    fun mP' hmP' hfbP' => hJp () mP' ⟨(out0.set 0 0x32).set 1 0x30,
                      by simp [hout0L], ?_, by fperm hmP', hfbP'⟩
                  have hpfxEq : pfx = [0x32, 0x30] := by
                    dsimp only [pfx]; rw [decide_eq_false h5]; rfl
                  rw [hpfxEq]; apply List.ext_getElem
                  · simp [hout0L]
                  · intro j hj1 _; have hj2 : j < 2 := by simp [hout0L] at hj1; exact hj1
                    rcases j with _ | _ | _ <;> (try omega) <;> simp)
    · have hNe17 : (BitVec.setWidth 32 b0.toBitVec == 23#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact h17 ((bv8_zext32_eq_iff b0 0x17).mp heq)
      refine ⟨fun ht => absurd (hNe17.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨v.data, hLdVData, b0.toBitVec, by
        dsimp only [Arg.val, lift2, i64]
        rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
        exact hLdB0, ?_⟩
      by_cases h18 : b0 = 0x18
      · subst h18
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        exact wpRoInd_time_gen hDer hv0 hpTNe hvDataNe hbsLen hm1S hfb1 hFailT
          fun mC t14 rem ht14L hDigs hmC hRaw => hJCal () mC ⟨t14, rem, ht14L, hDigs, hmC, hRaw⟩
      · have hNe18 : (BitVec.setWidth 32 b0.toBitVec == 24#32) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; exact h18 ((bv8_zext32_eq_iff b0 0x18).mp heq)
        have hN : parseDerTime14 (b0 :: bsRest) = none := by
          have hRaw : parseDerTime14Raw (b0 :: bsRest) = none := by
            unfold parseDerTime14Raw
            split
            · rename_i heq; exact absurd (List.cons.inj heq).1 h17
            · rename_i heq; exact absurd (List.cons.inj heq).1 h18
            · rfl
          rw [parseDerTime14_eq_raw, hRaw]
        exact ⟨fun ht => absurd (hNe18.symm.trans ht) (by decide), fun _ =>
          hFailT m1 (by have r := cbs_At_to_region (p := vPtr) (by fperm hm1S); fperm r) hN⟩

#assert_std3 asym_check_der_time_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
