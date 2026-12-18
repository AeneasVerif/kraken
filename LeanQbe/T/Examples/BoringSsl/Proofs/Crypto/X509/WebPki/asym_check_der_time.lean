/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `asym_check_der_time`

Proves `asym_check_der_time_wp` against `asymCheckDerTimeSpec ro`:
parses RFC 5280 `UTCTime` (`0x17`) or `GeneralizedTime` (`0x18`) via `bssl_der_get_tlv` (`0x83`),
normalizes to 14-byte `YYYYMMDDHHMMSS`, and delegates calendar validation to `asym_validate_time14`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private abbrev parseDerTime14Raw24 (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match bs with
  | 0x17 :: _ =>
    match derGetTlv24 bs 0x17 with
    | some (t, rest) =>
      if t.length != 13 || t.getD 12 0 != 0x5a then none
      else
        let pfx : List UInt8 :=
          if decide (t.getD 0 0 ≥ 0x35) then [0x31, 0x39] else [0x32, 0x30]
        some (pfx ++ t.take 12, rest)
    | none => none
  | 0x18 :: _ =>
    match derGetTlv24 bs 0x18 with
    | some (t, rest) =>
      if t.length != 15 || t.getD 14 0 != 0x5a then none
      else some (t.take 14, rest)
    | none => none
  | _ => none

private theorem parseDerTime14WebPki_eq_raw (bs : List UInt8) :
    parseDerTime14WebPki bs =
      match parseDerTime14Raw24 bs with
      | some (t14, rest) => if isValidTime14 t14 then some (t14, rest) else none
      | none => none := rfl

private theorem isValidTime14_false_of_bad_utc_digit {pfx tBs : List UInt8}
    (ht13 : tBs.length = 13) {i : Nat} (hi : i < 12)
    (hbad : (tBs[i]'(by omega)).toNat < 0x30 ∨ 0x39 < (tBs[i]'(by omega)).toNat) :
    isValidTime14 (pfx ++ tBs.take 12) = false := by
  unfold isValidTime14
  have hAllF : (pfx ++ tBs.take 12).all isAsciiDigit = false := by
    apply Bool.eq_false_iff.mpr; intro hall
    have hmem : tBs[i]'(by omega) ∈ pfx ++ tBs.take 12 := by
      refine List.mem_append_right pfx ?_
      have htk : (tBs.take 12)[i]'(by rw [List.length_take]; omega) = tBs[i]'(by omega) :=
        List.getElem_take
      rw [← htk]; exact List.getElem_mem _
    have hd := List.all_eq_true.mp hall _ hmem
    simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    omega
  simp [hAllF]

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

/-- Store two literal ASCII century prefix bytes (`out14[0] = c0`, `out14[1] = c1`) and jump. -/
private theorem wpRoInd_store_pfx2 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {out14Ptr : BitVec 64} {out0 : List UInt8}
    {c0 c1 : UInt8} {R F : Mem 64 → Prop} {pT : BitVec 64} {tBs : List UInt8}
    {m : Mem 64} {Jp : Cont []}
    (houtL : out0.length = 14)
    (hm : (Eq (out0.At out14Ptr) ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m F pT tBs)
    (hJp : ∀ m', (Eq (((out0.set 0 c0).set 1 c1).At out14Ptr) ⋆ R) m' →
      WebPkiFrameBytesReadable ro m' F pT tBs → Jp () m') :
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
private theorem wpRoInd_time_gen24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {vPtr out14Ptr pT : BitVec 64} {v : CBS}
    {bsRest : List UInt8} {R : Mem 64 → Prop} {m1 : Mem 64} {dT : Cont [i32]} {JVal : Cont []}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hv0 : vPtr ≠ 0#64) (hpTNe : pT ≠ 0#64) (hvDataNe : v.data ≠ 0#64)
    (hbsLen : (0x18 :: bsRest).length = v.len.toNat)
    (hm1S : (region pT 16 ⋆ Eq (v.At vPtr) ⋆ region out14Ptr 14 ⋆ R) m1)
    (hfb1 : WebPkiFrameBytesReadable ro m1 R v.data (0x18 :: bsRest))
    (hFailT : ∀ mOut, (region pT 16 ⋆ region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) mOut →
      parseDerTime14WebPki (0x18 :: bsRest) = none → dT (0#32, ()) mOut)
    (hJVal : ∀ mC (t14 rem : List UInt8), t14.length = 14 →
      (region pT 16 ⋆ Eq (CBS.At
        { data := v.data + BitVec.ofNat 64 ((0x18 :: bsRest).length - rem.length),
          len := BitVec.ofNat 64 rem.length } vPtr) ⋆ Eq (t14.At out14Ptr) ⋆ R) mC →
      parseDerTime14Raw24 (0x18 :: bsRest) = some (t14, rem) → JVal () mC) :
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
                   (.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var out14Ptr, Arg.var iv.fst, ()) } fun dp =>
                    .load i64 (Arg.var pT) fun d3 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var d3, Arg.var iv.fst, ()) } fun a3 =>
                    .load i8 (Arg.var a3.fst) fun b3 =>
                    .store (t := i8) (Arg.var b3) (Arg.var dp.fst)
                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var iv.fst, Arg.imm 1#64, ()) } fun nx =>
                       .jump Jl.fst (Arg.var nx.fst, ())))
                   (.jump JVal ())) Blocks.nil) fun Jl =>
                 .jump Jl.fst (Arg.imm 0#64, ()))))
         (.jump dT (Arg.imm 0#32, ()))) m1 := by
  refine wpRoInd_call_der24_u32_jnz hDer hv0 hpTNe hvDataNe hbsLen
    (by fperm hm1S) (frameBytesReadable_weaken_R hfb1
      (fun _ hmr => ⟨region out14Ptr 14, by fperm hmr⟩)) ?_ ?_
  · intro hNone
    have hN : parseDerTime14WebPki (0x18 :: bsRest) = none := by
      rw [parseDerTime14WebPki_eq_raw]; unfold parseDerTime14Raw24
      have h18n : derGetTlv24 (0x18 :: bsRest) 0x18 = none := hNone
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
    have hfbT : WebPkiFrameBytesReadable ro m2 R cT.data tBs := by
      have h := frameBytesReadable_slice (frameBytesReadable_ro_inter hfb1
        (mem_inter_ro_of_same_dom hdom2)) (off := hdr18) (len := tBs.length)
        (by omega) (hbsLen ▸ Nat.le_of_lt v.len.isLt)
      have hv := (derGetTlv24_some_slice hD18).2.2.1; exact hv.symm ▸ h
    refine ⟨cT.len, load_cbs_len_ro (p := pT) (by fperm hm2), ?_⟩
    by_cases ht15 : tBs.length ≠ 15
    · have hNe15 : (cT.len != 15#64) = true := by
        rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
        simp [cT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTfit] at this; exact ht15 this
      have hN : parseDerTime14WebPki (0x18 :: bsRest) = none := by
        rw [parseDerTime14WebPki_eq_raw]; unfold parseDerTime14Raw24
        have h18s : derGetTlv24 (0x18 :: bsRest) 0x18 = some (tBs, rem) := hD18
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
      have hN : parseDerTime14WebPki (0x18 :: bsRest) = none := by
        rw [parseDerTime14WebPki_eq_raw]; unfold parseDerTime14Raw24
        have h18s : derGetTlv24 (0x18 :: bsRest) 0x18 = some (tBs, rem) := hD18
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
          (Eq (v'.At vPtr) ⋆ Eq (cT.At pT) ⋆ Eq (buf.At out14Ptr) ⋆ R) mL ∧
          WebPkiFrameBytesReadable ro mL R cT.data tBs) ?_ fun Jl hJl =>
      hJl 14 (0#64, ()) m2 ⟨0, Nat.zero_le 14, out0, rfl, rfl, hout0L, rfl, by fperm hm2B, hfbT⟩
    intro Jl _ ⟨idx, ⟨⟩⟩ mL ihL ⟨k, hk, buf, _, hidx, hbufL, hbufTake, hmL, hfbTL⟩
    subst hidx; dsimp only [Blocks.get]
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
      obtain ⟨hst, hmL'⟩ := store_u8_at_off (p := out14Ptr) (bs := buf) k bk (by omega) (by omega)
        (by fperm hmL)
      refine ⟨hst, ?_⟩
      have hAdd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) :=
        bv64_add_one_eq k (by omega)
      change Jl (BitVec.ofNat 64 k + 1#64, ())
        (storeMem mL i8 (out14Ptr + BitVec.ofNat 64 k) bk.toBitVec)
      rw [hAdd1]
      have hTakeNext : (buf.set k bk).take (k + 1) = tBs.take (k + 1) := by
        rw [List.take_succ_eq_append_getElem (by simp [hbufL]; omega), List.getElem_set_self,
          List.take_set_of_le (Nat.le_refl _), hbufTake,
          List.take_succ_eq_append_getElem (by omega)]
      exact ihL (14 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
        ⟨k + 1, by omega, buf.set k bk, rfl, rfl, by simp [hbufL], hTakeNext,
          by fperm hmL', frameBytesReadable_store hst hfbTL⟩
    · have hk14 : k = 14 := by omega
      subst hk14
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      have hBufEq : buf = tBs.take 14 := by rw [← hbufTake, ← hbufL, List.take_length]
      have hConsEq : (0x18 :: bsRest).length - rem.length = hdr18 + tBs.length := by omega
      have hv'Eq : v' =
          ({ data := v.data + BitVec.ofNat 64 ((0x18 :: bsRest).length - rem.length),
             len := BitVec.ofNat 64 rem.length } : CBS) := by
        dsimp only [v']; congr 1; rw [hConsEq, BitVec.ofNat_add, BitVec.add_assoc]
      refine hJVal mL (tBs.take 14) rem (by simp [htEq15])
        (by rw [← hBufEq, ← hv'Eq]
            have r := cbs_At_to_region (p := pT) (by fperm hmL); fperm r) ?_
      unfold parseDerTime14Raw24
      have h18s : derGetTlv24 (0x18 :: bsRest) 0x18 = some (tBs, rem) := hD18
      simp only [h18s, htEq15, hGet14, hzEq, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]

/-- Canonical FrameCalc V2.9 WP proof for `asym_check_der_time`. -/
public theorem asym_check_der_time_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hVal : Γ.Has "asym_validate_time14" (asymValidateTime14Spec ro)) :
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
  obtain ⟨_, hpTNe⟩ := hNull1 hNull
  have hBsPos : 0 < bs.length := by
    have : v.len.toNat ≠ 0 := fun hz => hvl0 (BitVec.eq_of_toNat_eq hz); omega
  rcases bs with _ | ⟨b0, bsRest⟩
  · simp at hBsPos
  have hm1S : (region pT 16 ⋆ Eq (v.At vPtr) ⋆ region out14Ptr 14 ⋆ R) m1 := by
    have h := sep_subst_eq_l (by fperm hm1) hmVOut; fperm h
  have hfb1 : WebPkiFrameBytesReadable ro m1 R v.data (b0 :: bsRest) :=
    frameBytesReadable_ro_inter hfb0 hDisj1
  have hFailT : ∀ mOut, (region pT 16 ⋆ region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) mOut →
      parseDerTime14WebPki (b0 :: bsRest) = none → dT (0#32, ()) mOut := fun mOut hmO hNone => by
    rw [hNone] at hMatch
    exact hdT (0#32, ()) mOut (region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) (by fperm hmO) hMatch
  let ValPre : Tup Val [] → Mem 64 → Prop := fun () mC =>
    ∃ (t14 rem : List UInt8), t14.length = 14 ∧
      (region pT 16 ⋆ Eq (CBS.At
        { data := v.data + BitVec.ofNat 64 ((b0 :: bsRest).length - rem.length),
          len := BitVec.ofNat 64 rem.length } vPtr) ⋆ Eq (t14.At out14Ptr) ⋆ R) mC ∧
      parseDerTime14Raw24 (b0 :: bsRest) = some (t14, rem)
  refine wpRoInd_join_group ValPre ?_ ?_
  · rintro _ ⟨⟩ mC ⟨t14, rem, ht14L, hmC, hRaw⟩
    refine wpRoInd_call_has hVal (fun r mv => mv = mC ∧
        r.1 = if isValidTime14 t14 then 1#32 else 0#32) ?_ ?_
    · dsimp only [asymValidateTime14Spec, vals, Arg.val]
      rw [ite_eq_right ho0]
      exact ⟨t14, ht14L, Or.inl ⟨_, by fperm hmC⟩, rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ mv ⟨hmv, hrc⟩; subst mv; subst hrc
      cases hOk : isValidTime14 t14 with
      | true =>
        have hP : parseDerTime14WebPki (b0 :: bsRest) = some (t14, rem) := by
          rw [parseDerTime14WebPki_eq_raw, hRaw]; dsimp only; rw [hOk]; rfl
        rw [hP] at hMatch
        exact hdT (1#32, ()) mC _ (by fperm hmC) hMatch
      | false =>
        have hP : parseDerTime14WebPki (b0 :: bsRest) = none := by
          rw [parseDerTime14WebPki_eq_raw, hRaw]; dsimp only; rw [hOk]; rfl
        have hmCReg : (region pT 16 ⋆ region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) mC := by
          have r1 := cbs_At_to_region (p := vPtr) (by fperm hmC)
          have r2 := bytes_to_region_sep (p := out14Ptr) ht14L (by fperm r1); fperm r2
        exact hFailT mC hmCReg hP
  · intro JVal hJVal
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
      refine wpRoInd_call_der24_u32_jnz hDer hv0 hpTNe hvDataNe hbsLen
        (by fperm hm1S) (frameBytesReadable_weaken_R hfb1
          (fun _ hmr => ⟨region out14Ptr 14, by fperm hmr⟩)) ?_ ?_
      · intro hNone
        have hN : parseDerTime14WebPki (0x17 :: bsRest) = none := by
          rw [parseDerTime14WebPki_eq_raw]; unfold parseDerTime14Raw24
          have h17n : derGetTlv24 (0x17 :: bsRest) 0x17 = none := hNone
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
        have hfbT : WebPkiFrameBytesReadable ro m2 R cT.data tBs := by
          have h := frameBytesReadable_slice (frameBytesReadable_ro_inter hfb1
            (mem_inter_ro_of_same_dom hdom2)) (off := hdr17) (len := tBs.length)
            (by omega) (hbsLen ▸ Nat.le_of_lt v.len.isLt)
          have hv := (derGetTlv24_some_slice hD17).2.2.1; exact hv.symm ▸ h
        refine ⟨cT.len, load_cbs_len_ro (p := pT) (by fperm hm2), ?_⟩
        by_cases ht13 : tBs.length ≠ 13
        · have hNe13 : (cT.len != 13#64) = true := by
            rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
            simp [cT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTfit] at this; exact ht13 this
          have hN : parseDerTime14WebPki (0x17 :: bsRest) = none := by
            rw [parseDerTime14WebPki_eq_raw]; unfold parseDerTime14Raw24
            have h17s : derGetTlv24 (0x17 :: bsRest) 0x17 = some (tBs, rem) := hD17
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
          have hN : parseDerTime14WebPki (0x17 :: bsRest) = none := by
            rw [parseDerTime14WebPki_eq_raw]; unfold parseDerTime14Raw24
            have h17s : derGetTlv24 (0x17 :: bsRest) 0x17 = some (tBs, rem) := hD17
            simp [h17s, htEq13, hz]
          exact ⟨fun _ => hFailT m2 hm2Reg hN, fun hf => absurd (hNeZ.symm.trans hf) (by decide)⟩
        have hzEq : tBs[12]'(by omega) = 0x5a := Classical.not_not.mp hz
        have hEqZ : (BitVec.setWidth 32 (tBs[12]'(by omega)).toBitVec != 90#32) = false := by
          rw [hzEq]; rfl
        refine ⟨fun ht => absurd (hEqZ.symm.trans ht) (by decide), fun _ => ?_⟩
        let pfx : List UInt8 :=
          if decide (tBs.getD 0 0 ≥ 0x35) then [0x31, 0x39] else [0x32, 0x30]
        have hRaw17 : parseDerTime14Raw24 (0x17 :: bsRest) = some (pfx ++ tBs.take 12, rem) := by
          unfold parseDerTime14Raw24
          have h17s : derGetTlv24 (0x17 :: bsRest) 0x17 = some (tBs, rem) := hD17
          simp only [h17s, htEq13, hGet12, hzEq, bne_self_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, pfx]
        refine wpRoInd_loop_pure (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
          (μ := fun i => 12 - i) (Inv := fun i => i ≤ 12)
          (hentry := fun J hJ => hJ 0 (Nat.zero_le 12))
          (hbody := fun J i hi ih => by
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
                have hN : parseDerTime14WebPki (0x17 :: bsRest) = none := by
                  rw [parseDerTime14WebPki_eq_raw, hRaw17]; dsimp only
                  rw [isValidTime14_false_of_bad_utc_digit htEq13 hilt (Or.inl hLo)]; rfl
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
                have hN : parseDerTime14WebPki (0x17 :: bsRest) = none := by
                  rw [parseDerTime14WebPki_eq_raw, hRaw17]; dsimp only
                  rw [isValidTime14_false_of_bad_utc_digit htEq13 hilt (Or.inr hHi)]; rfl
                exact ⟨fun _ => hFailT m2 hm2Reg hN,
                  fun hf => absurd (hB.symm.trans hf) (by decide)⟩
              have hHiF : (57#32 : BitVec 32).ult (BitVec.setWidth 32 bi.toBitVec) = false := by
                simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                  UInt8.toNat_toBitVec, show (57#32 : BitVec 32).toNat = 0x39 from rfl,
                  decide_eq_false_iff_not]; exact hHi
              refine ⟨fun ht => absurd (hHiF.symm.trans ht) (by decide), fun _ => ?_⟩
              change J (BitVec.ofNat 64 i + 1#64, ()) m2
              rw [bv64_add_one_eq i (by omega)]
              exact ih (i + 1) (by omega) (by omega)
            · have hi12 : i = 12 := by omega
              subst hi12
              refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
              obtain ⟨out0, hout0L, hm2B⟩ := region_to_bytes_sep (p := out14Ptr) (n := 14)
                (by fperm hm2)
              refine wpRoInd_join_group (fun () mP =>
                  ∃ curOut : List UInt8, curOut.length = 14 ∧ curOut.take 2 = pfx ∧
                    (Eq (v'.At vPtr) ⋆ Eq (cT.At pT) ⋆ Eq (curOut.At out14Ptr) ⋆ R) mP ∧
                    WebPkiFrameBytesReadable ro mP R cT.data tBs) ?_ ?_
              · rintro _ ⟨⟩ mP ⟨curOut, hcurL, hcurPfx, hmP, hfbTP⟩
                refine wpRoInd_loop_group (fun remK (idx, ()) mL =>
                    ∃ (k : Nat) (buf : List UInt8),
                      k ≤ 12 ∧ remK = 12 - k ∧ idx = BitVec.ofNat 64 k ∧
                      buf.length = 14 ∧ buf.take (k + 2) = pfx ++ tBs.take k ∧
                      (Eq (v'.At vPtr) ⋆ Eq (cT.At pT) ⋆ Eq (buf.At out14Ptr) ⋆ R) mL ∧
                      WebPkiFrameBytesReadable ro mL R cT.data tBs) ?_ fun Jl hJl =>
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
                  change Jl (BitVec.ofNat 64 k + 1#64, ())
                    (storeMem mL i8 (out14Ptr + (BitVec.ofNat 64 k + 2#64))
                      (tBs[k]'(by omega)).toBitVec)
                  rw [hOff2, bv64_add_one_eq k (by omega)]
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
                  have hConsEq : (0x17 :: bsRest).length - rem.length = hdr17 + tBs.length := by
                    omega
                  have hv'Eq : v' =
                      ({ data := v.data + BitVec.ofNat 64 ((0x17 :: bsRest).length - rem.length),
                         len := BitVec.ofNat 64 rem.length } : CBS) := by
                    dsimp only [v']; congr 1; rw [hConsEq, BitVec.ofNat_add, BitVec.add_assoc]
                  exact hJVal () mL ⟨pfx ++ tBs.take 12, rem,
                    by dsimp only [pfx]; split <;> simp [htEq13],
                    by rw [← hBufEq, ← hv'Eq]
                       have r := cbs_At_to_region (p := pT) (by fperm hmL); fperm r, hRaw17⟩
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
        exact wpRoInd_time_gen24 hDer hv0 hpTNe hvDataNe hbsLen hm1S hfb1 hFailT
          fun mC t14 rem ht14L hmC hRaw => hJVal () mC ⟨t14, rem, ht14L, hmC, hRaw⟩
      · have hNe18 : (BitVec.setWidth 32 b0.toBitVec == 24#32) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; exact h18 ((bv8_zext32_eq_iff b0 0x18).mp heq)
        have hN : parseDerTime14WebPki (b0 :: bsRest) = none := by
          have hRaw : parseDerTime14Raw24 (b0 :: bsRest) = none := by
            unfold parseDerTime14Raw24
            split
            · rename_i heq; exact absurd (List.cons.inj heq).1 h17
            · rename_i heq; exact absurd (List.cons.inj heq).1 h18
            · rfl
          rw [parseDerTime14WebPki_eq_raw, hRaw]
        exact ⟨fun ht => absurd (hNe18.symm.trans ht) (by decide), fun _ =>
          hFailT m1 (by have r := cbs_At_to_region (p := vPtr) (by fperm hm1S); fperm r) hN⟩

#assert_std3 asym_check_der_time_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
