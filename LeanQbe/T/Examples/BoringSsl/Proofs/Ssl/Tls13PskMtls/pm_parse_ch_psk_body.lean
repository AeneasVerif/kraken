/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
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
# FrameCalc V2.9 WP Proof of `pm_parse_ch_psk_body`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

/-! ## 1. Fuel-Irrelevance & Length Lemmas for `decodePskIdentitiesAux` / `decodePskBindersAux` -/

private theorem decodePskIdentitiesAux_fuel_irrel :
    ∀ n bs f1 f2, bs.length = n → n ≤ f1 → n ≤ f2 →
      decodePskIdentitiesAux bs f1 = decodePskIdentitiesAux bs f2 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs f1 f2 hn hf1 hf2
    cases bs with
    | nil => cases f1 <;> cases f2 <;> rfl
    | cons lHi r0 =>
      rcases f1 with _ | f1'; · simp at hn; omega
      rcases f2 with _ | f2'; · simp at hn; omega
      cases r0 with
      | nil => rfl
      | cons lLo rest =>
        dsimp only [decodePskIdentitiesAux]
        split; · rfl
        split
        · have hrec := ih ((rest.drop (lHi.toNat * 256 + lLo.toNat)).drop 4).length
            (by simp at hn ⊢; omega) _ f1' f2' rfl
            (by simp at hn ⊢; omega) (by simp at hn ⊢; omega)
          rw [hrec]
        · rfl

private theorem decodePskBindersAux_fuel_irrel :
    ∀ n bs f1 f2, bs.length = n → n ≤ f1 → n ≤ f2 →
      decodePskBindersAux bs f1 = decodePskBindersAux bs f2 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs f1 f2 hn hf1 hf2
    cases bs with
    | nil => cases f1 <;> cases f2 <;> rfl
    | cons lenB rest =>
      rcases f1 with _ | f1'; · simp at hn; omega
      rcases f2 with _ | f2'; · simp at hn; omega
      dsimp only [decodePskBindersAux]
      split; · rfl
      have hrec := ih (rest.drop lenB.toNat).length
        (by simp at hn ⊢; omega) _ f1' f2' rfl
        (by simp at hn ⊢; omega) (by simp at hn ⊢; omega)
      rw [hrec]

private theorem decodePskBindersAux_flatMap_len :
    ∀ fuel bs bnds, decodePskBindersAux bs fuel = some bnds →
      (bnds.flatMap vecU8).length = bs.length
  | 0, bs, bnds, h => by
    unfold decodePskBindersAux at h
    cases bs with
    | nil => simp at h; subst h; rfl
    | cons _ _ => simp at h
  | fuel + 1, bs, bnds, h => by
    unfold decodePskBindersAux at h
    cases bs with
    | nil => simp at h; subst h; rfl
    | cons lenB rest =>
      dsimp only at h
      by_cases hbad : lenB.toNat < 32 ∨ lenB.toNat > rest.length
      · have hc : (decide (lenB.toNat < 32) || decide (lenB.toNat > rest.length)) = true := by
          rcases hbad with h1 | h1 <;> simp [h1]
        rw [hc] at h; simp at h
      · rcases not_or.mp hbad with ⟨hge32, hle⟩
        have hc : (decide (lenB.toNat < 32) || decide (lenB.toNat > rest.length)) = false := by
          simp [hge32, hle]
        rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hrec : decodePskBindersAux (rest.drop lenB.toNat) fuel with
        | none => rw [hrec] at h; simp at h
        | some tail =>
          rw [hrec] at h; simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have ih := decodePskBindersAux_flatMap_len fuel (rest.drop lenB.toNat) tail hrec
          simp only [List.flatMap_cons, List.length_append, vecU8, List.length_cons,
            List.length_nil, List.length_take_of_le (by omega : lenB.toNat ≤ rest.length), ih,
            List.length_drop]
          omega

private theorem decodePskIdentitiesAux_len_le :
    ∀ fuel bs ids, decodePskIdentitiesAux bs fuel = some ids → ids.length * 7 ≤ bs.length
  | 0, bs, ids, h => by
    unfold decodePskIdentitiesAux at h
    cases bs <;> simp at h; subst h; simp
  | fuel + 1, bs, ids, h => by
    unfold decodePskIdentitiesAux at h
    cases bs with
    | nil => simp at h; subst h; simp
    | cons lHi r0 =>
      cases r0 with
      | nil => simp at h
      | cons lLo rest =>
        dsimp only at h
        by_cases hbad : (lHi.toNat * 256 + lLo.toNat == 0 ||
            decide (lHi.toNat * 256 + lLo.toNat + 4 > rest.length)) = true
        · rw [hbad] at h; simp at h
        · have hf := Bool.eq_false_iff.mpr hbad
          rw [hf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hpos : 0 < lHi.toNat * 256 + lLo.toNat :=
            Nat.pos_of_ne_zero fun h0 => by simp [h0] at hf
          have hle : lHi.toNat * 256 + lLo.toNat + 4 ≤ rest.length :=
            Nat.le_of_not_lt fun hgt => by simp [hgt] at hf
          cases hd32 : decodeU32BE ((rest.drop (lHi.toNat * 256 + lLo.toNat)).take 4) with
          | none => rw [hd32] at h; simp at h
          | some age =>
            rw [hd32] at h; dsimp only at h
            cases hrec : decodePskIdentitiesAux ((rest.drop (lHi.toNat * 256 + lLo.toNat)).drop 4)
                fuel with
            | none => rw [hrec] at h; simp at h
            | some tail =>
              rw [hrec] at h; simp only [Option.map_some, Option.some.injEq] at h
              subst h
              have ih := decodePskIdentitiesAux_len_le fuel _ tail hrec
              simp only [List.length_drop, List.length_cons] at ih ⊢
              omega

private theorem info_replace_disj_ro {info info' : BSSL_PSK_CH_INFO} {infoPtr : BitVec 64}
    {m m' m_rem roMem : Mem 64} (hdisj : m.inter roMem = ∅)
    (hm : (Eq (info.At infoPtr) ⋆ Eq m_rem) m) (hm' : (Eq (info'.At infoPtr) ⋆ Eq m_rem) m') :
    m'.inter roMem = ∅ := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp hm'
  have hi1 : (info.At infoPtr).inter roMem = ∅ := Tls13Enc.mem_inter_empty_iff.mpr fun k hk =>
    Tls13Enc.mem_inter_empty_iff.mp hdisj k (hu1 ▸ mem_union_iff.mpr (Or.inl hk))
  have hi2 : (info'.At infoPtr).inter roMem = ∅ :=
    bytes_inter_ro_same_len hi1
      (by rw [BSSL_PSK_CH_INFO.toBytes_length, BSSL_PSK_CH_INFO.toBytes_length])
  exact Tls13Enc.mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu2] at hk
    rcases mem_union_iff.mp hk with hk1 | hk2
    · exact Tls13Enc.mem_inter_empty_iff.mp hi2 k hk1
    · exact Tls13Enc.mem_inter_empty_iff.mp hdisj k (hu1 ▸ mem_union_iff.mpr (Or.inr hk2))

private theorem br_from_info_frame {ro : RoState} {info info' : BSSL_PSK_CH_INFO}
    {infoPtr bodyPtr : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m m' m_rem : Mem 64}
    (hm_eq : (Eq (info.At infoPtr) ⋆ Eq m_rem) m) (hRm : R m_rem)
    (hm'_eq : (Eq (info'.At infoPtr) ⋆ Eq m_rem) m')
    (hfr : FrameBytesReadable ro m R bodyPtr bs) :
    BytesReadable ro m' bodyPtr bs := by
  rcases hfr with hram | ⟨hdi, R_ro, hroM⟩
  · left; obtain ⟨R', hR'⟩ := hram m_rem hRm
    have h1 := sep_mono_r (fun _ heq => heq ▸ hR') hm'_eq
    exact ⟨Eq (info'.At infoPtr) ⋆ R', by fperm h1⟩
  · exact Or.inr ⟨info_replace_disj_ro hdi hm_eq hm'_eq, R_ro, hroM⟩

set_option maxHeartbeats 500000 in
private theorem pm_parse_ch_psk_binders_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {bodyPtr bodyLen dataOff infoPtr bp0Bv bndsLenBv nIdsBv : BitVec 64}
    {bs : List UInt8} {info0 infoL : BSSL_PSK_CH_INFO} {ids : List PskIdentity}
    {R : Mem 64 → Prop} {m mL m_rem : Mem 64} {Q : Post [i32]} {X : XPost}
    {idsLen bndsLen : Nat}
    (hbsL : bs.length = bodyLen.toNat) (hmax : bs.length < 2 ^ 64)
    (hbndEq' : 4 + idsLen + bndsLen = bs.length)
    (hbp0To : bp0Bv.toNat = 4 + idsLen) (hidsLt : idsLen < 65536)
    (hbndZ : bndsLenBv.toNat = bndsLen) (hbndLt : bndsLen < 65536)
    (hnIdsEq : nIdsBv.toNat = ids.length) (hnIdsPosEnd : 0 < nIdsBv.toNat)
    (hnIdsLe65535 : nIdsBv.toNat ≤ 65535)
    (hflL : infoL.flags = info0.flags)
    (hm_eq0 : (Eq (info0.At infoPtr) ⋆ Eq m_rem) m) (hRm : R m_rem)
    (hmL : (Eq (infoL.At infoPtr) ⋆ Eq m_rem) mL)
    (hfrBs : FrameBytesReadable ro m R bodyPtr bs)
    (hdecUnf : PreSharedKeyClientHello.decode bs =
      match decodePskIdentitiesAux ((bs.drop 2).take idsLen) idsLen,
            decodePskBindersAux (bs.drop (4 + idsLen)) bndsLen with
      | some ids', some bnds =>
        if ids'.length == bnds.length && ids'.length > 0 then
          some ({ identities := ids', binders := bnds } : PreSharedKeyClientHello)
        else none
      | _, _ => none)
    (hidsDec : decodePskIdentitiesAux ((bs.drop 2).take idsLen) idsLen = some ids)
    (hMatch :
      match PreSharedKeyClientHello.decode bs with
      | some psk =>
        ∀ (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
          info'.num_psks = BitVec.ofNat 16 psk.identities.length →
          info'.binders_total_len = BitVec.ofNat 64 psk.bindersTotalLen →
          info'.flags = info0.flags → (Eq (info'.At infoPtr) ⋆ R) m' → Q (1#32, ()) m'
      | none =>
        ∀ (al : BitVec 32) (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
          al = 47#32 ∨ al = 50#32 → (Eq (info'.At infoPtr) ⋆ R) m' → Q (-al, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p_22 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                args := (Arg.var p_22.1, Arg.var bodyLen, ()) } fun p_23 =>
        .jnz (Arg.var p_23.1)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var bodyPtr, Arg.var p_22.1, ()) } fun p_24 =>
           .load i8 (Arg.var p_24.1) fun ld =>
           .let_ { sig := [i8], code := OpCode.zext 8 64, args := (Arg.var ld, ()) } fun p_25 =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p_22.1, Arg.imm 1#64, ()) } fun p_26 =>
           .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
             .let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
             .ret (Arg.var p.1, ())) Blocks.nil) fun Js_1 =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                   args := (Arg.var p_25.1, Arg.imm 32#64, ()) } fun p_27 =>
           .jnz (Arg.var p_27.1) (.jump Js_1.1 ())
             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_26.1, Arg.var p_25.1, ()) } fun p_28 =>
              .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var p_28.1, Arg.var bodyLen, ()) } fun p_29 =>
              .jnz (Arg.var p_29.1) (.jump Js_1.1 ())
                (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_26.1, Arg.var p_25.1, ()) } fun p =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_22.2.1, Arg.imm 1#64, ()) } fun p_30 =>
                  .jump Js.1 (Arg.var p.1, Arg.var p_30.1, ())) Blocks.nil) fun Js_3 =>
                 .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var p_22.2.1, Arg.imm 0#64, ()) } fun p_30 =>
                 .jnz (Arg.var p_30.1)
                   (.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var dataOff, Arg.var p_26.1, ()) } fun p_31 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var infoPtr, Arg.imm 32#64, ()) } fun p_32 =>
                    .store (t := i64) (Arg.var p_31.1) (Arg.var p_32.1)
                    (.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var infoPtr, Arg.imm 40#64, ()) } fun p =>
                     .store (t := i64) (Arg.var p_25.1) (Arg.var p.1)
                     (.jump Js_3.1 ())))
                   (.jump Js_3.1 ()))))
          (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            .let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 47#32, ()) } fun p =>
            .ret (Arg.var p.1, ())) Blocks.nil) fun Js_4 =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var nIdsBv, Arg.var p_22.2.1, ()) } fun p_24 =>
           .jnz (Arg.var p_24.1) (.jump Js_4.1 ())
             (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var nIdsBv, Arg.imm 65535#64, ()) } fun p_25 =>
              .jnz (Arg.var p_25.1) (.jump Js_4.1 ())
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.imm 2#64, Arg.var bndsLenBv, ()) } fun p_26 =>
                 .let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var infoPtr, Arg.imm 48#64, ()) } fun p_27 =>
                 .store (t := i64) (Arg.var p_26.1) (Arg.var p_27.1)
                 (.let_ { sig := [i64], code := OpCode.trunc 64 16,
                          args := (Arg.var nIdsBv, ()) } fun p_28 =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var infoPtr, Arg.imm 60#64, ()) } fun p =>
                  .store (t := i16) (Arg.var p_28.1) (Arg.var p.1)
                  (.ret (Arg.imm 1#32, ()))))))) Blocks.nil)
        (fun Js => .jump Js.1 (Arg.var bp0Bv, Arg.imm 0#64, ()))) mL := by
  let bndsBytes := bs.drop (4 + idsLen)
  have hbndsBytesL : bndsBytes.length = bndsLen := by rw [List.length_drop]; omega
  have hfail50 : PreSharedKeyClientHello.decode bs = none →
      ∀ (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
        (Eq (info'.At infoPtr) ⋆ Eq m_rem) m' → Q (-50#32, ()) m' := fun hn info' m' hm' => by
    rw [hn] at hMatch
    exact hMatch 50#32 info' m' (Or.inr rfl) (sep_eq_rem_elim hm' hRm)
  have hfail47 : PreSharedKeyClientHello.decode bs = none →
      ∀ (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
        (Eq (info'.At infoPtr) ⋆ Eq m_rem) m' → Q (-47#32, ()) m' := fun hn info' m' hm' => by
    rw [hn] at hMatch
    exact hMatch 47#32 info' m' (Or.inl rfl) (sep_eq_rem_elim hm' hRm)
  let Inv2 : Tup Val [i64, i64] → Mem 64 → Prop := fun (bpBv, nBndBv, ()) mB =>
    ∃ infoB : BSSL_PSK_CH_INFO,
      4 + idsLen ≤ bpBv.toNat ∧ bpBv.toNat ≤ bs.length ∧ nBndBv.toNat ≤ bpBv.toNat ∧
      infoB.flags = info0.flags ∧ (Eq (infoB.At infoPtr) ⋆ Eq m_rem) mB ∧
      match decodePskBindersAux bndsBytes bndsLen with
      | none =>
        decodePskBindersAux (bndsBytes.drop (bpBv.toNat - (4 + idsLen)))
          (bs.length - bpBv.toNat) = none
      | some bnds =>
        ∃ tail, decodePskBindersAux (bndsBytes.drop (bpBv.toNat - (4 + idsLen)))
            (bs.length - bpBv.toNat) = some tail ∧
          nBndBv.toNat + tail.length = bnds.length
  refine wpRoInd_loop_inv Inv2 (fun (bpBv, _, ()) _ => bs.length - bpBv.toNat)
    (fun J2 hJ2 => ?_) (fun J2 (bpBv, nBndBv, ()) mB hInv2 hIH2 => ?_)
  · sym => fsteps_nogrp; tactic =>
      refine ⟨infoL, by rw [hbp0To]; exact Nat.le_refl _, by rw [hbp0To]; omega,
        by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega, hflL, hmL, ?_⟩
      rw [hbp0To, Nat.sub_self, List.drop_zero,
        show bs.length - (4 + idsLen) = bndsLen by omega]
      cases decodePskBindersAux bndsBytes bndsLen <;> simp
  · rcases hInv2 with ⟨infoB, hbpGe, hbpLe, hnBndLe, hflB, hmB, hdec2⟩
    dsimp only [Blocks.get_here]
    have hbrB : BytesReadable ro mB bodyPtr bs := br_from_info_frame hm_eq0 hRm hmB hfrBs
    by_cases hbplt : bpBv.toNat < bs.length
    · have hfuel2 : bs.length - bpBv.toNat = (bs.length - bpBv.toNat - 1) + 1 := by omega
      have hldBl : loadVal (roLoadMem ro.mem mB) i8 (bodyPtr + bpBv) =
          some (bs.getD bpBv.toNat 0).toBitVec := by
        have hbpEq : bpBv = BitVec.ofNat 64 bpBv.toNat := by apply BitVec.eq_of_toNat_eq; simp
        conv => lhs; rw [hbpEq]
        exact load_byte_getD_of_bytesReadable hbrB (by omega) hmax
      let bl := (bs.getD bpBv.toNat 0).toNat
      have hblZ : (BitVec.setWidth 64 (bs.getD bpBv.toNat 0).toBitVec).toNat = bl := by
        rw [bv_zext_toNat (by decide : 8 ≤ 64)]; rfl
      have hblLt : bl < 256 := (bs.getD bpBv.toNat 0).toBitVec.isLt
      have hdropB : bndsBytes.drop (bpBv.toNat - (4 + idsLen)) =
          bs.getD bpBv.toNat 0 :: bndsBytes.drop (bpBv.toNat + 1 - (4 + idsLen)) := by
        dsimp only [bndsBytes]
        rw [List.drop_drop, List.drop_drop,
          show 4 + idsLen + (bpBv.toNat - (4 + idsLen)) = bpBv.toNat by omega,
          show 4 + idsLen + (bpBv.toNat + 1 - (4 + idsLen)) = bpBv.toNat + 1 by omega,
          List.drop_eq_getElem_cons (by omega)]
        simp [List.getD, List.getElem?_eq_getElem (by omega : bpBv.toNat < bs.length)]
      sym =>
        fsteps_nogrp
        all_goals (try (tactic => omega))
        ftactic =>
          refine FC.Head.head_wpRoInd_load rfl hldBl ?_
          by_cases hblBad : bl < 32 ∨ bpBv.toNat + 1 + bl > bs.length
          · have hnone2 : decodePskBindersAux bndsBytes bndsLen = none := by
              cases hd : decodePskBindersAux bndsBytes bndsLen with
              | none => rfl
              | some bnds =>
                rw [hd] at hdec2; rcases hdec2 with ⟨tail, htail, _⟩
                rw [hfuel2, hdropB] at htail
                unfold decodePskBindersAux at htail; dsimp only at htail
                have hc : (decide (bl < 32) ||
                    decide (bl > (bndsBytes.drop (bpBv.toNat + 1 - (4 + idsLen))).length)) =
                    true := by
                  rw [List.length_drop, hbndsBytesL]
                  rcases hblBad with h1 | h1 <;> simp [h1] <;> omega
                rw [hc] at htail; simp at htail
            have hn : PreSharedKeyClientHello.decode bs = none := by rw [hdecUnf, hidsDec, hnone2]
            have hblBvEq : (bs.getD bpBv.toNat 0).toBitVec.toNat = bl := rfl
            sym => fsteps_nogrp; all_goals tactic =>
              first
              | exact hfail50 hn infoB mB hmB
              | (exfalso; rcases hblBad with h1 | h1 <;>
                  simp only [hblZ, hblBvEq] at * <;> omega)
          · rcases not_or.mp hblBad with ⟨hblGe32, hblFit⟩
            have hstepInv2 : ∀ (infoNext : BSSL_PSK_CH_INFO) (mNext : Mem 64),
                infoNext.flags = info0.flags → (Eq (infoNext.At infoPtr) ⋆ Eq m_rem) mNext →
                let bpN := bpBv + 1#64 + BitVec.setWidth 64 (bs.getD bpBv.toNat 0).toBitVec
                let nN := nBndBv + 1#64
                J2 (bpN, nN, ()) mNext := by
              intro infoNext mNext hflN hmNext bpN nN
              have hbpNTo : bpN.toNat = bpBv.toNat + 1 + bl := by
                dsimp only [bpN]
                simp only [BitVec.toNat_add, hblZ,
                  show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
              have hnNTo : nN.toNat = nBndBv.toNat + 1 := by
                dsimp only [nN]
                simp only [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
              refine hIH2 (bpN, nN, ()) mNext (by dsimp only; rw [hbpNTo]; omega)
                ⟨infoNext, by omega, by omega, by omega, hflN, hmNext, ?_⟩
              have hdropStep : (bndsBytes.drop (bpBv.toNat + 1 - (4 + idsLen))).drop bl =
                  bndsBytes.drop (bpN.toNat - (4 + idsLen)) := by
                rw [List.drop_drop, hbpNTo]; congr 1; omega
              have hfuelEq := decodePskBindersAux_fuel_irrel
                (bndsBytes.drop (bpN.toNat - (4 + idsLen))).length
                (bndsBytes.drop (bpN.toNat - (4 + idsLen)))
                (bs.length - bpBv.toNat - 1) (bs.length - bpN.toNat) rfl
                (by rw [List.length_drop, hbndsBytesL, hbpNTo]; omega)
                (by rw [List.length_drop, hbndsBytesL, hbpNTo]; omega)
              cases hd : decodePskBindersAux bndsBytes bndsLen with
              | none =>
                rw [hd] at hdec2; rw [hfuel2, hdropB] at hdec2
                unfold decodePskBindersAux at hdec2; dsimp only at hdec2
                rw [show (decide (bl < 32) ||
                    decide (bl > (bndsBytes.drop (bpBv.toNat + 1 - (4 + idsLen))).length)) =
                    false by rw [List.length_drop, hbndsBytesL]; simp [hblGe32]; omega] at hdec2
                simp only [Bool.false_eq_true, ↓reduceIte] at hdec2
                rw [show (bs.getD bpBv.toNat 0).toNat = bl from rfl] at hdec2
                rw [hdropStep, hfuelEq] at hdec2
                cases hnextD : decodePskBindersAux (bndsBytes.drop (bpN.toNat - (4 + idsLen)))
                    (bs.length - bpN.toNat) with
                | none => rfl
                | some _ => rw [hnextD] at hdec2; simp at hdec2
              | some bnds =>
                rw [hd] at hdec2; rcases hdec2 with ⟨tail, htail, hlenT⟩
                rw [hfuel2, hdropB] at htail
                unfold decodePskBindersAux at htail; dsimp only at htail
                rw [show (decide (bl < 32) ||
                    decide (bl > (bndsBytes.drop (bpBv.toNat + 1 - (4 + idsLen))).length)) =
                    false by rw [List.length_drop, hbndsBytesL]; simp [hblGe32]; omega] at htail
                simp only [Bool.false_eq_true, ↓reduceIte] at htail
                rw [show (bs.getD bpBv.toNat 0).toNat = bl from rfl] at htail
                rw [hdropStep, hfuelEq] at htail
                cases hnextD : decodePskBindersAux (bndsBytes.drop (bpN.toNat - (4 + idsLen)))
                    (bs.length - bpN.toNat) with
                | none => rw [hnextD] at htail; simp at htail
                | some tail' =>
                  rw [hnextD] at htail; simp only [Option.map_some, Option.some.injEq] at htail
                  subst htail; exact ⟨tail', rfl, by simp [hnNTo] at *; omega⟩
            clear hIH2
            have hblBvEq : (bs.getD bpBv.toNat 0).toBitVec.toNat = bl := rfl
            by_cases hnb0 : nBndBv = 0#64
            · subst hnb0
              sym =>
                fsteps_nogrp
                all_goals tactic =>
                  first
                  | (rename_i mB2 hmB2
                     let info2 := (infoB.set_binder0_off (dataOff + (bpBv + 1#64))).set_binder0_len
                       (BitVec.setWidth 64 (bs.getD bpBv.toNat 0).toBitVec)
                     exact hstepInv2 info2 mB2 hflB (by dsimp only [info2]; fperm hmB2))
                  | (exfalso; simp only [hblZ, hblBvEq,
                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                      show (32#64 : BitVec 64).toNat = 32 from rfl] at *; omega)
            · sym =>
                fsteps_nogrp
                all_goals tactic =>
                  first
                  | exact absurd ‹_› hnb0
                  | exact hstepInv2 infoB mB hflB hmB
                  | (exfalso; simp only [hblZ, hblBvEq,
                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                      show (32#64 : BitVec 64).toNat = 32 from rfl] at *; omega)
    · have hbpEnd : bpBv.toNat = bs.length := by omega
      have hbndsSome : ∃ bnds, decodePskBindersAux bndsBytes bndsLen = some bnds ∧
          nBndBv.toNat = bnds.length := by
        cases hd : decodePskBindersAux bndsBytes bndsLen with
        | none =>
          rw [hd, hbpEnd, Nat.sub_self,
            show bndsBytes.drop (bs.length - (4 + idsLen)) = [] from
              List.drop_eq_nil_iff.mpr (by rw [hbndsBytesL]; omega)] at hdec2
          simp [decodePskBindersAux] at hdec2
        | some bnds =>
          rw [hd] at hdec2; rcases hdec2 with ⟨tail, htail, hlenT⟩
          rw [hbpEnd, Nat.sub_self,
            show bndsBytes.drop (bs.length - (4 + idsLen)) = [] from
              List.drop_eq_nil_iff.mpr (by rw [hbndsBytesL]; omega)] at htail
          simp only [decodePskBindersAux, List.isEmpty_nil, ↓reduceIte,
            Option.some.injEq] at htail
          subst htail; exact ⟨bnds, rfl, by simpa using hlenT⟩
      rcases hbndsSome with ⟨bnds, hbndsDec, hnBndEq⟩
      by_cases hcntNe : nIdsBv ≠ nBndBv
      · have hn : PreSharedKeyClientHello.decode bs = none := by
          rw [hdecUnf, hidsDec, hbndsDec]
          have hneN : ids.length ≠ bnds.length := fun heq =>
            hcntNe (BitVec.eq_of_toNat_eq (by omega))
          simp [hneN]
        sym => fsteps_nogrp; all_goals tactic =>
          first
          | exact hfail47 hn infoB mB hmB
          | exact absurd ‹_› hcntNe
          | omega
      · have hcntEq : nIdsBv = nBndBv := Classical.not_not.mp hcntNe
        have hdecSome : PreSharedKeyClientHello.decode bs =
            some ({ identities := ids, binders := bnds } : PreSharedKeyClientHello) := by
          rw [hdecUnf, hidsDec, hbndsDec]
          have heqN : ids.length = bnds.length := by rw [← hnIdsEq, ← hnBndEq, hcntEq]
          have hposB : 0 < bnds.length := by rw [← heqN, ← hnIdsEq]; exact hnIdsPosEnd
          simp [heqN, hposB]
        rw [hdecSome] at hMatch; dsimp only at hMatch
        have hbtot : PreSharedKeyClientHello.bindersTotalLen
            { identities := ids, binders := bnds } = 2 + bndsLen := by
          dsimp only [PreSharedKeyClientHello.bindersTotalLen]
          rw [decodePskBindersAux_flatMap_len bndsLen bndsBytes bnds hbndsDec, hbndsBytesL]
        have hnIdsNz : nIdsBv ≠ 0#64 := fun h => by
          have h1 := congrArg BitVec.toNat h; rw [BitVec.toNat_zero] at h1; omega
        sym =>
          fsteps_nogrp
          all_goals (try (tactic =>
            (exfalso; first
              | exact absurd ‹_› hnIdsNz
              | exact absurd hcntEq ‹_›
              | exact absurd hcntEq.symm ‹_›
              | omega)))
          ftactic =>
            rename_i mFin hmFin
            let infoFin := (infoB.set_binders_total_len (2#64 + bndsLenBv)).set_num_psks
              (BitVec.setWidth 16 nIdsBv)
            exact hMatch infoFin mFin
              (by dsimp only [infoFin, BSSL_PSK_CH_INFO.set_num_psks,
                    BSSL_PSK_CH_INFO.set_binders_total_len]
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hnIdsEq])
              (by dsimp only [infoFin, BSSL_PSK_CH_INFO.set_num_psks,
                    BSSL_PSK_CH_INFO.set_binders_total_len]
                  rw [hbtot]; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, hbndZ, BitVec.toNat_ofNat, BitVec.toNat_ofNat])
              hflB (sep_eq_rem_elim (by dsimp only [infoFin]; fperm hmFin) hRm)

private theorem pm_psk_body_decode_unfold {bs : List UInt8}
    (hge4 : 4 ≤ bs.length)
    (hidsNz : cwReadU16Nat bs 0 ≠ 0) (hidsFit : 2 + cwReadU16Nat bs 0 + 2 ≤ bs.length)
    (hbndNz : cwReadU16Nat bs (2 + cwReadU16Nat bs 0) ≠ 0)
    (hbndEq : 4 + cwReadU16Nat bs 0 + cwReadU16Nat bs (2 + cwReadU16Nat bs 0) = bs.length) :
    let idsLen := cwReadU16Nat bs 0
    let bndsLen := cwReadU16Nat bs (2 + idsLen)
    PreSharedKeyClientHello.decode bs =
      match decodePskIdentitiesAux ((bs.drop 2).take idsLen) idsLen,
            decodePskBindersAux (bs.drop (4 + idsLen)) bndsLen with
      | some ids, some bnds =>
        if ids.length == bnds.length && ids.length > 0 then
          some ({ identities := ids, binders := bnds } : PreSharedKeyClientHello)
        else none
      | _, _ => none := by
  intro idsLen bndsLen
  have hidsFit' : 2 + idsLen + 2 ≤ bs.length := hidsFit
  have hbndEq' : 4 + idsLen + bndsLen = bs.length := hbndEq
  have hbsCons0 : bs = bs.getD 0 0 :: bs.getD 1 0 :: bs.drop 2 := by
    conv =>
      lhs
      rw [← List.drop_zero (l := bs), List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega)]
    simp only [List.getD, List.getElem?_eq_getElem (by omega : 0 < bs.length),
      List.getElem?_eq_getElem (by omega : 1 < bs.length), Option.getD_some]
  have hidsCondF : (((bs.getD 0 0).toNat * 256 + (bs.getD 1 0).toNat == 0) ||
      decide ((bs.getD 0 0).toNat * 256 + (bs.getD 1 0).toNat + 2 > (bs.drop 2).length)) =
      false := by
    rw [List.length_drop]; dsimp only [cwReadU16Nat] at hidsNz hidsFit
    rw [show (0 + 1 : Nat) = 1 from rfl] at hidsNz hidsFit
    rw [beq_eq_false_iff_ne.mpr hidsNz, decide_eq_false (by omega)]; rfl
  have hbsDrop1 : (bs.drop 2).drop ((bs.getD 0 0).toNat * 256 + (bs.getD 1 0).toNat) =
      bs.getD (2 + idsLen) 0 :: bs.getD (2 + idsLen + 1) 0 :: bs.drop (4 + idsLen) := by
    have heqI : (bs.getD 0 0).toNat * 256 + (bs.getD 1 0).toNat = idsLen := rfl
    rw [heqI, List.drop_drop, List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega), show 2 + idsLen + 1 + 1 = 4 + idsLen by omega]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 2 + idsLen < bs.length),
      List.getElem?_eq_getElem (by omega : 2 + idsLen + 1 < bs.length)]
  have hidsBytesL : ((bs.drop 2).take idsLen).length = idsLen :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hbndsBytesL : (bs.drop (4 + idsLen)).length = bndsLen := by rw [List.length_drop]; omega
  unfold PreSharedKeyClientHello.decode
  conv => lhs; rw [hbsCons0]; dsimp only
  rw [hidsCondF]; simp only [Bool.false_eq_true, ↓reduceIte, hbsDrop1]
  have hbc : (bndsLen == 0 || ((bs.drop (4 + idsLen)).length != bndsLen)) = false := by
    rw [hbndsBytesL, beq_eq_false_iff_ne.mpr hbndNz]; simp
  change (if (bndsLen == 0 || ((bs.drop (4 + idsLen)).length != bndsLen)) = true
    then none else _) = _
  rw [hbc]; simp only [Bool.false_eq_true, ↓reduceIte]
  change (match decodePskIdentitiesAux ((bs.drop 2).take idsLen) ((bs.drop 2).take idsLen).length,
        decodePskBindersAux (bs.drop (4 + idsLen)) (bs.drop (4 + idsLen)).length with
    | some ids, some bnds =>
      if ids.length == bnds.length && ids.length > 0 then
        some ({ identities := ids, binders := bnds } : PreSharedKeyClientHello)
      else none
    | _, _ => none) = _
  rw [hidsBytesL, hbndsBytesL]

set_option maxHeartbeats 600000 in
/-- WP soundness proof for `pm_parse_ch_psk_body` against `pmParseChPskBodySpec ro`. -/
public theorem pm_parse_ch_psk_body_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    (hU32 : Γ.Has "pm_read_u32" (pmReadU32Spec ro)) :
    ∀ a m Q X, pmParseChPskBodySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ pm_parse_ch_psk_body_body a m Q X := by
  rintro ⟨bodyPtr, bodyLen, dataOff, infoPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [pmParseChPskBodySpec] at hPre
  unfold Func.wpRoInd pm_parse_ch_psk_body_body
  by_cases hbad0 : bodyPtr = 0#64 ∨ infoPtr = 0#64 ∨ bodyLen.toNat < 4
  · rw [ite_eq_left hbad0] at hPre
    rcases hbad0 with rfl | rfl | hlt4
    · sym => fsteps
    · by_cases h1 : bodyPtr = 0#64 <;> (try subst h1) <;> sym => fsteps
    · have hltB : BitVec.ult bodyLen 4#64 = true := by
        rw [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl]; exact decide_eq_true hlt4
      by_cases h1 : bodyPtr = 0#64 <;> (try subst h1) <;>
      by_cases h2 : infoPtr = 0#64 <;> (try subst h2) <;> sym => fsteps
  · rw [ite_eq_right hbad0] at hPre
    rcases not_or.mp hbad0 with ⟨hbodyNz, hr1⟩
    rcases not_or.mp hr1 with ⟨hinfoNz, hge4⟩
    rcases hPre with ⟨bs, info0, R, hbsL, hfrBs, hmInfo, hMatch⟩
    have hmax : bs.length < 2 ^ 64 := hbsL ▸ bodyLen.isLt
    obtain ⟨m_rem, hm_eq0, hRm⟩ := sep_eq_rem_intro hmInfo
    have hbr0 : BytesReadable ro m bodyPtr bs :=
      br_from_info_frame hm_eq0 hRm hm_eq0 hfrBs
    have hfail50 : PreSharedKeyClientHello.decode bs = none →
        ∀ (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
          (Eq (info'.At infoPtr) ⋆ Eq m_rem) m' → Q (-50#32, ()) m' := fun hn info' m' hm' => by
      rw [hn] at hMatch
      exact hMatch 50#32 info' m' (Or.inr rfl) (sep_eq_rem_elim hm' hRm)
    have hfail47 : PreSharedKeyClientHello.decode bs = none →
        ∀ (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
          (Eq (info'.At infoPtr) ⋆ Eq m_rem) m' → Q (-47#32, ()) m' := fun hn info' m' hm' => by
      rw [hn] at hMatch
      exact hMatch 47#32 info' m' (Or.inl rfl) (sep_eq_rem_elim hm' hRm)
    have hbsCons0 : bs = bs.getD 0 0 :: bs.getD 1 0 :: bs.drop 2 := by
      conv =>
        lhs
        rw [← List.drop_zero (l := bs), List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega)]
      simp only [List.getD, List.getElem?_eq_getElem (by omega : 0 < bs.length),
        List.getElem?_eq_getElem (by omega : 1 < bs.length), Option.getD_some]
    sym =>
      fsteps_nogrp
      all_goals (try (tactic =>
        first | exact absurd ‹_› hbodyNz | exact absurd ‹_› hinfoNz | omega))
      ftactic =>
        refine call_pm_read_u16 hU16 hbr0 (off := 0) (by omega) hmax
          (by dsimp only [Arg.val]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) ?_
        obtain ⟨hidsZ, hidsLt⟩ := bv64_zext16_pmU16_lt bs 0
        let idsLen := cwReadU16Nat bs 0
        by_cases hidsBad : idsLen = 0 ∨ 2 + idsLen + 2 > bs.length
        · have hn : PreSharedKeyClientHello.decode bs = none := by
            unfold PreSharedKeyClientHello.decode
            conv => lhs; rw [hbsCons0]; dsimp only
            have hc : (((bs.getD 0 0).toNat * 256 + (bs.getD 1 0).toNat == 0) ||
                decide ((bs.getD 0 0).toNat * 256 + (bs.getD 1 0).toNat + 2 >
                  (bs.drop 2).length)) = true := by
              rw [List.length_drop]
              dsimp only [idsLen, cwReadU16Nat] at hidsBad
              rw [show (0 + 1 : Nat) = 1 from rfl] at hidsBad
              rcases hidsBad with h0 | hgt
              · rw [h0]; rfl
              · simp only [Bool.or_eq_true, decide_eq_true_eq]; right; omega
            rw [hc]; rfl
          sym => fsteps_nogrp; all_goals tactic =>
            first
            | exact hfail50 hn info0 m hm_eq0
            | (exfalso; rcases hidsBad with h0 | hgt <;>
                simp only [hidsZ, BitVec.toNat_add,
                  show (2 : BitVec 64).toNat = 2 from rfl] at * <;> omega)
        · rcases not_or.mp hidsBad with ⟨hidsNz, hidsFit⟩
          have hidsCondF : (((bs.getD 0 0).toNat * 256 + (bs.getD 1 0).toNat == 0) ||
              decide ((bs.getD 0 0).toNat * 256 + (bs.getD 1 0).toNat + 2 >
                (bs.drop 2).length)) = false := by
            rw [List.length_drop]
            dsimp only [idsLen, cwReadU16Nat] at hidsNz hidsFit
            rw [show (0 + 1 : Nat) = 1 from rfl] at hidsNz hidsFit
            rw [beq_eq_false_iff_ne.mpr hidsNz, decide_eq_false (by omega)]; rfl
          have hboffEq : (2 : BitVec 64) + BitVec.setWidth 64
              (pmReadU16Bv (bs.getD 0 0) (bs.getD 1 0)) = BitVec.ofNat 64 (2 + idsLen) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, hidsZ, BitVec.toNat_ofNat,
              show (2 : BitVec 64).toNat = 2 from rfl]; omega
          sym =>
            fsteps_nogrp
            all_goals (try (tactic =>
              (exfalso; simp only [hidsZ,
                show (2 : BitVec 64).toNat = 2 from rfl] at *; omega)))
            ftactic =>
              refine call_pm_read_u16 hU16 hbr0 (off := 2 + idsLen) (by omega) hmax
                (by dsimp only [Arg.val]; rw [hboffEq]) ?_
              obtain ⟨hbndZ, hbndLt⟩ := bv64_zext16_pmU16_lt bs (2 + idsLen)
              let bndsLen := cwReadU16Nat bs (2 + idsLen)
              have hbsDrop1 : (bs.drop 2).drop ((bs.getD 0 0).toNat * 256 + (bs.getD 1 0).toNat) =
                  bs.getD (2 + idsLen) 0 :: bs.getD (2 + idsLen + 1) 0 :: bs.drop (4 + idsLen) := by
                have heqI : (bs.getD 0 0).toNat * 256 + (bs.getD 1 0).toNat = idsLen := rfl
                rw [heqI, List.drop_drop, List.drop_eq_getElem_cons (by omega),
                  List.drop_eq_getElem_cons (by omega),
                  show 2 + idsLen + 1 + 1 = 4 + idsLen by omega]
                simp [List.getD,
                  List.getElem?_eq_getElem (by omega : 2 + idsLen < bs.length),
                  List.getElem?_eq_getElem (by omega : 2 + idsLen + 1 < bs.length)]
              by_cases hbndBad : bndsLen = 0 ∨ 2 + idsLen + 2 + bndsLen ≠ bs.length
              · have hn : PreSharedKeyClientHello.decode bs = none := by
                  unfold PreSharedKeyClientHello.decode
                  conv => lhs; rw [hbsCons0]; dsimp only
                  rw [hidsCondF]
                  simp only [Bool.false_eq_true, ↓reduceIte, hbsDrop1]
                  have hc : (bndsLen == 0 ||
                      ((bs.drop (4 + idsLen)).length != bndsLen)) = true := by
                    rw [List.length_drop]
                    rcases hbndBad with h0 | hne
                    · rw [h0]; rfl
                    · simp only [Bool.or_eq_true, bne_iff_ne]; right; omega
                  change (if (bndsLen == 0 || ((bs.drop (4 + idsLen)).length != bndsLen)) = true
                    then none else _) = none
                  rw [hc]; rfl
                sym => fsteps_nogrp; all_goals tactic =>
                  first
                  | exact hfail50 hn info0 m hm_eq0
                  | (exfalso; rcases hbndBad with h0 | hne <;>
                      simp only [hboffEq, hbndZ, BitVec.toNat_add, BitVec.toNat_ofNat,
                        show (2 : BitVec 64).toNat = 2 from rfl] at * <;> omega)
              · rcases not_or.mp hbndBad with ⟨hbndNz, hbndEq⟩
                have hbndEq' : 4 + idsLen + bndsLen = bs.length := by omega
                let idsBytes := (bs.drop 2).take idsLen
                have hidsBytesL : idsBytes.length = idsLen :=
                  List.length_take_of_le (by rw [List.length_drop]; omega)
                have hdecUnf :=
                  pm_psk_body_decode_unfold (by omega) hidsNz (by omega) hbndNz hbndEq'
                -- Step past `binders_len` check into Loop 1 (`while (ip < iend)`)
                sym =>
                  fsteps_nogrp
                  all_goals (try (tactic =>
                    (exfalso; simp only [hboffEq, hbndZ,
                      show (2 : BitVec 64).toNat = 2 from rfl] at *; omega)))
                  ftactic =>
                    let Inv1 : Tup Val [i64, i64] → Mem 64 → Prop := fun (ipBv, nIdsBv, ()) mL =>
                      ∃ infoL : BSSL_PSK_CH_INFO,
                        2 ≤ ipBv.toNat ∧ ipBv.toNat ≤ 2 + idsLen ∧
                        nIdsBv.toNat ≤ ipBv.toNat ∧
                        (ipBv.toNat > 2 → 0 < nIdsBv.toNat) ∧
                        infoL.flags = info0.flags ∧
                        (Eq (infoL.At infoPtr) ⋆ Eq m_rem) mL ∧
                        match decodePskIdentitiesAux idsBytes idsLen with
                        | none =>
                          decodePskIdentitiesAux (idsBytes.drop (ipBv.toNat - 2))
                            (2 + idsLen - ipBv.toNat) = none
                        | some ids =>
                          ∃ tail,
                            decodePskIdentitiesAux (idsBytes.drop (ipBv.toNat - 2))
                              (2 + idsLen - ipBv.toNat) = some tail ∧
                            nIdsBv.toNat + tail.length = ids.length
                    refine wpRoInd_loop_inv Inv1 (fun (ipBv, _, ()) _ => 2 + idsLen - ipBv.toNat)
                      (fun J1 hJ1 => ?_) (fun J1 (ipBv, nIdsBv, ()) mL hInv1 hIH1 => ?_)
                    · sym => fsteps_nogrp; tactic =>
                        refine ⟨info0, by decide,
                          by rw [show (2 : BitVec 64).toNat = 2 from rfl]; omega,
                          by decide, fun h => by simp at h, rfl, hm_eq0, ?_⟩
                        simp only [show (2 : BitVec 64).toNat = 2 from rfl, Nat.sub_self,
                          List.drop_zero, show 2 + idsLen - 2 = idsLen by omega]
                        cases decodePskIdentitiesAux idsBytes idsLen <;> simp
                    · rcases hInv1 with ⟨infoL, hipGe2, hipLe, hnIdsLe, hnIdsPos, hflL, hmL, hdec1⟩
                      dsimp only [Blocks.get_here]
                      have hbrL : BytesReadable ro mL bodyPtr bs :=
                        br_from_info_frame hm_eq0 hRm hmL hfrBs
                      by_cases hiplt : ipBv.toNat < 2 + idsLen
                      · have hfuel1 : 2 + idsLen - ipBv.toNat =
                            (2 + idsLen - ipBv.toNat - 1) + 1 := by omega
                        by_cases hi2 : ipBv.toNat + 2 > 2 + idsLen
                        · have hnone1 : decodePskIdentitiesAux idsBytes idsLen = none := by
                            cases hd : decodePskIdentitiesAux idsBytes idsLen with
                            | none => rfl
                            | some ids =>
                              rw [hd] at hdec1; rcases hdec1 with ⟨tail, htail, _⟩
                              rw [hfuel1] at htail
                              have hdl : (idsBytes.drop (ipBv.toNat - 2)).length = 1 := by
                                rw [List.length_drop, hidsBytesL]; omega
                              cases hcons : idsBytes.drop (ipBv.toNat - 2) with
                              | nil => rw [hcons] at hdl; simp at hdl
                              | cons a r =>
                                rw [hcons] at hdl htail
                                cases r with
                                | nil => unfold decodePskIdentitiesAux at htail; cases htail
                                | cons _ _ => simp at hdl
                          have hn : PreSharedKeyClientHello.decode bs = none := by
                            rw [hdecUnf, hnone1]
                          sym => fsteps_nogrp; all_goals tactic =>
                            first
                            | exact hfail50 hn infoL mL hmL
                            | (exfalso; simp only [hboffEq, BitVec.toNat_add, BitVec.toNat_ofNat,
                                show (2 : BitVec 64).toNat = 2 from rfl] at *; omega)
                        · have hipBvEq : ipBv = BitVec.ofNat 64 ipBv.toNat := by
                            apply BitVec.eq_of_toNat_eq; simp
                          sym =>
                            fsteps_nogrp
                            all_goals (try (tactic =>
                              (exfalso; simp only [hboffEq,
                                show (2 : BitVec 64).toNat = 2 from rfl] at *; omega)))
                            ftactic =>
                              refine call_pm_read_u16 hU16 hbrL (off := ipBv.toNat) (by omega) hmax
                                (by dsimp only [Arg.val]; rw [← hipBvEq]) ?_
                              obtain ⟨hilZ, hilLt⟩ := bv64_zext16_pmU16_lt bs ipBv.toNat
                              let il := cwReadU16Nat bs ipBv.toNat
                              have hdropI : idsBytes.drop (ipBv.toNat - 2) =
                                  bs.getD ipBv.toNat 0 :: bs.getD (ipBv.toNat + 1) 0 ::
                                  (idsBytes.drop (ipBv.toNat)) := by
                                have hg : ∀ k, k < idsLen →
                                    idsBytes.getD k 0 = bs.getD (2 + k) 0 := by
                                  intro k hk; dsimp only [idsBytes]
                                  simp only [List.getD, List.getElem?_take_of_lt hk,
                                    List.getElem?_drop]
                                rw [List.drop_eq_getElem_cons (by rw [hidsBytesL]; omega),
                                  List.drop_eq_getElem_cons (by rw [hidsBytesL]; omega)]
                                have h0 := hg (ipBv.toNat - 2) (by omega)
                                have h1 := hg (ipBv.toNat - 2 + 1) (by omega)
                                simp only [List.getD,
                                  List.getElem?_eq_getElem (by rw [hidsBytesL]; omega :
                                    ipBv.toNat - 2 < idsBytes.length),
                                  List.getElem?_eq_getElem (by rw [hidsBytesL]; omega :
                                    ipBv.toNat - 2 + 1 < idsBytes.length),
                                  Option.getD_some] at h0 h1
                                rw [h0, h1, show 2 + (ipBv.toNat - 2) = ipBv.toNat by omega,
                                  show 2 + (ipBv.toNat - 2 + 1) = ipBv.toNat + 1 by omega,
                                  show ipBv.toNat - 2 + 1 + 1 = ipBv.toNat by omega]
                                rfl
                              by_cases hilBad : il = 0 ∨ ipBv.toNat + 2 + il + 4 > 2 + idsLen
                              · have hnone1 : decodePskIdentitiesAux idsBytes idsLen = none := by
                                  cases hd : decodePskIdentitiesAux idsBytes idsLen with
                                  | none => rfl
                                  | some ids =>
                                    rw [hd] at hdec1; rcases hdec1 with ⟨tail, htail, _⟩
                                    rw [hfuel1, hdropI] at htail
                                    unfold decodePskIdentitiesAux at htail; dsimp only at htail
                                    have hcond : (il == 0 ||
                                        decide (il + 4 > (idsBytes.drop ipBv.toNat).length)) =
                                        true := by
                                      rw [List.length_drop, hidsBytesL]
                                      rcases hilBad with h0 | hgt
                                      · rw [h0]; rfl
                                      · simp only [Bool.or_eq_true, decide_eq_true_eq]
                                        right; omega
                                    change (if (il == 0 ||
                                        decide (il + 4 > (idsBytes.drop ipBv.toNat).length)) =
                                        true then none else _) = some tail at htail
                                    rw [hcond] at htail; simp at htail
                                have hn : PreSharedKeyClientHello.decode bs = none := by
                                  rw [hdecUnf, hnone1]
                                sym => fsteps_nogrp; all_goals tactic =>
                                  first
                                  | exact hfail50 hn infoL mL hmL
                                  | (exfalso; rcases hilBad with h0 | hgt <;>
                                      simp only [hboffEq, hilZ, BitVec.toNat_add,
                                        BitVec.toNat_ofNat,
                                        show (2 : BitVec 64).toNat = 2 from rfl,
                                        show (4 : BitVec 64).toNat = 4 from rfl] at * <;> omega)
                              · rcases not_or.mp hilBad with ⟨hilNz, hilFit⟩
                                have hstepInv1 : ∀ (infoNext : BSSL_PSK_CH_INFO) (mNext : Mem 64),
                                    infoNext.flags = info0.flags →
                                    (Eq (infoNext.At infoPtr) ⋆ Eq m_rem) mNext →
                                    let ipN := ipBv + (2 : BitVec 64) + BitVec.setWidth 64
                                      (pmReadU16Bv (bs.getD ipBv.toNat 0)
                                        (bs.getD (ipBv.toNat + 1) 0)) + (4 : BitVec 64)
                                    let nN := nIdsBv + (1 : BitVec 64)
                                    J1 (ipN, nN, ()) mNext := by
                                  intro infoNext mNext hflN hmNext ipN nN
                                  have hipNTo : ipN.toNat = ipBv.toNat + 2 + il + 4 := by
                                    dsimp only [ipN]
                                    simp only [BitVec.toNat_add, hilZ,
                                      show (2 : BitVec 64).toNat = 2 from rfl,
                                      show (4 : BitVec 64).toNat = 4 from rfl]
                                    omega
                                  have hnNTo : nN.toNat = nIdsBv.toNat + 1 := by
                                    dsimp only [nN]
                                    simp only [BitVec.toNat_add,
                                      show (1 : BitVec 64).toNat = 1 from rfl]; omega
                                  refine hIH1 (ipN, nN, ()) mNext
                                    (by dsimp only; rw [hipNTo]; omega)
                                    ⟨infoNext, by omega, by omega, by omega,
                                      fun _ => by omega, hflN, hmNext, ?_⟩
                                  have hdropStep : ((idsBytes.drop ipBv.toNat).drop il).drop 4 =
                                      idsBytes.drop (ipN.toNat - 2) := by
                                    rw [List.drop_drop, List.drop_drop, hipNTo]; congr 1; omega
                                  have hdec32Some : ∃ age, decodeU32BE
                                      (((idsBytes.drop ipBv.toNat).drop il).take 4) = some age := by
                                    have hl4 :
                                        (((idsBytes.drop ipBv.toNat).drop il).take 4).length = 4 :=
                                      List.length_take_of_le (by rw [List.length_drop,
                                        List.length_drop, hidsBytesL]; omega)
                                    rcases hcs : ((idsBytes.drop ipBv.toNat).drop il).take 4 with
                                      _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
                                      (try (rw [hcs] at hl4; simp at hl4))
                                    exact ⟨_, rfl⟩
                                  rcases hdec32Some with ⟨ageV, hageV⟩
                                  have hfuelEq := decodePskIdentitiesAux_fuel_irrel
                                    (idsBytes.drop (ipN.toNat - 2)).length
                                    (idsBytes.drop (ipN.toNat - 2))
                                    (2 + idsLen - ipBv.toNat - 1) (2 + idsLen - ipN.toNat) rfl
                                    (by rw [List.length_drop, hidsBytesL, hipNTo]; omega)
                                    (by rw [List.length_drop, hidsBytesL, hipNTo]; omega)
                                  have hilCondF : (il == 0 ||
                                      decide (il + 4 > (idsBytes.drop ipBv.toNat).length)) =
                                      false := by
                                    rw [List.length_drop, hidsBytesL,
                                      beq_eq_false_iff_ne.mpr hilNz, decide_eq_false (by omega)]
                                    rfl
                                  cases hd : decodePskIdentitiesAux idsBytes idsLen with
                                  | none =>
                                    rw [hd] at hdec1
                                    rw [hfuel1, hdropI] at hdec1
                                    unfold decodePskIdentitiesAux at hdec1; dsimp only at hdec1
                                    change (if (il == 0 ||
                                        decide (il + 4 > (idsBytes.drop ipBv.toNat).length)) =
                                        true then none else _) = none at hdec1
                                    rw [hilCondF] at hdec1
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hdec1
                                    change (match decodeU32BE (((idsBytes.drop ipBv.toNat).drop
                                        il).take 4) with
                                      | some age => _ | none => none) = none at hdec1
                                    rw [hageV] at hdec1; dsimp only at hdec1
                                    rw [show (bs.getD ipBv.toNat 0).toNat * 256 +
                                        (bs.getD (ipBv.toNat + 1) 0).toNat = il from rfl] at hdec1
                                    rw [hdropStep, hfuelEq] at hdec1
                                    cases hnextD : decodePskIdentitiesAux
                                        (idsBytes.drop (ipN.toNat - 2))
                                        (2 + idsLen - ipN.toNat) with
                                    | none => rfl
                                    | some _ => rw [hnextD] at hdec1; simp at hdec1
                                  | some ids =>
                                    rw [hd] at hdec1; rcases hdec1 with ⟨tail, htail, hlenT⟩
                                    rw [hfuel1, hdropI] at htail
                                    unfold decodePskIdentitiesAux at htail; dsimp only at htail
                                    change (if (il == 0 ||
                                        decide (il + 4 > (idsBytes.drop ipBv.toNat).length)) =
                                        true then none else _) = some tail at htail
                                    rw [hilCondF] at htail
                                    simp only [Bool.false_eq_true, ↓reduceIte] at htail
                                    change (match decodeU32BE (((idsBytes.drop ipBv.toNat).drop
                                        il).take 4) with
                                      | some age => _ | none => none) = some tail at htail
                                    rw [hageV] at htail; dsimp only at htail
                                    rw [show (bs.getD ipBv.toNat 0).toNat * 256 +
                                        (bs.getD (ipBv.toNat + 1) 0).toNat = il from rfl] at htail
                                    rw [hdropStep, hfuelEq] at htail
                                    cases hnextD : decodePskIdentitiesAux
                                        (idsBytes.drop (ipN.toNat - 2))
                                        (2 + idsLen - ipN.toNat) with
                                    | none => rw [hnextD] at htail; simp at htail
                                    | some tail' =>
                                      rw [hnextD] at htail
                                      simp only [Option.map_some, Option.some.injEq] at htail
                                      subst htail
                                      exact ⟨tail', rfl, by simp [hnNTo] at *; omega⟩
                                clear hIH1
                                by_cases hn0 : nIdsBv = 0#64
                                · subst hn0
                                  have hageOff : bodyPtr + (ipBv + (2 : BitVec 64)) +
                                      BitVec.setWidth 64 (pmReadU16Bv (bs.getD ipBv.toNat 0)
                                        (bs.getD (ipBv.toNat + 1) 0)) =
                                      bodyPtr + BitVec.ofNat 64 (ipBv.toNat + 2 + il) := by
                                    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                                    simp only [BitVec.toNat_add, hilZ, BitVec.toNat_ofNat,
                                      show (2 : BitVec 64).toNat = 2 from rfl]; omega
                                  sym =>
                                    fsteps_nogrp
                                    all_goals (try (tactic =>
                                      first
                                      | (exfalso; apply hilNz; rw [← hilZ, ‹_›]; rfl)
                                      | (exfalso; simp only [hboffEq, hilZ, BitVec.toNat_ofNat,
                                          show (2 : BitVec 64).toNat = 2 from rfl,
                                          show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)))
                                    ftactic =>
                                      rename_i mL1 hmL1
                                      let info1 := (infoL.set_id0_off
                                        (dataOff + (ipBv + 2))).set_id0_len
                                        (BitVec.setWidth 64 (pmReadU16Bv (bs.getD ipBv.toNat 0)
                                          (bs.getD (ipBv.toNat + 1) 0)))
                                      have hmL1' : (Eq (info1.At infoPtr) ⋆ Eq m_rem) mL1 := by
                                        dsimp only [info1]; fperm hmL1
                                      have hbrL1 := br_from_info_frame hm_eq0 hRm hmL1' hfrBs
                                      clear hmL1
                                      refine call_pm_read_u32 hU32 hbrL1
                                        (off := ipBv.toNat + 2 + il)
                                        (by omega) hmax (by dsimp only [Arg.val]; exact hageOff) ?_
                                      sym => fsteps_nogrp; tactic =>
                                        rename_i mL2 hmL2
                                        let info2 := info1.set_obf_ticket_age
                                          (pmReadU32Bv (bs.getD (ipBv.toNat + 2 + il) 0)
                                            (bs.getD (ipBv.toNat + 2 + il + 1) 0)
                                            (bs.getD (ipBv.toNat + 2 + il + 2) 0)
                                            (bs.getD (ipBv.toNat + 2 + il + 3) 0))
                                        exact hstepInv1 info2 mL2 hflL
                                          (by dsimp only [info2, info1]; fperm hmL2)
                                · sym =>
                                    fsteps_nogrp
                                    all_goals tactic =>
                                      first
                                      | exact absurd ‹_› hn0
                                      | exact hstepInv1 infoL mL hflL hmL
                                      | (exfalso; apply hilNz; rw [← hilZ, ‹_›]; rfl)
                                      | (exfalso; simp only [hboffEq, hilZ, BitVec.toNat_add,
                                          BitVec.toNat_ofNat,
                                          show (2 : BitVec 64).toNat = 2 from rfl,
                                          show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)
                      · -- Loop 1 done (`ipBv.toNat = 2 + idsLen`)
                        have hipEnd : ipBv.toNat = 2 + idsLen := by omega
                        have hnIdsPosEnd : 0 < nIdsBv.toNat := hnIdsPos (by omega)
                        have hidsSome : ∃ ids, decodePskIdentitiesAux idsBytes idsLen = some ids ∧
                            nIdsBv.toNat = ids.length := by
                          cases hd : decodePskIdentitiesAux idsBytes idsLen with
                          | none =>
                            rw [hd, hipEnd, Nat.sub_self,
                              show idsBytes.drop (2 + idsLen - 2) = [] from
                                List.drop_eq_nil_iff.mpr (by rw [hidsBytesL]; omega)] at hdec1
                            simp [decodePskIdentitiesAux] at hdec1
                          | some ids =>
                            rw [hd] at hdec1; rcases hdec1 with ⟨tail, htail, hlenT⟩
                            rw [hipEnd, Nat.sub_self,
                              show idsBytes.drop (2 + idsLen - 2) = [] from
                                List.drop_eq_nil_iff.mpr (by rw [hidsBytesL]; omega)] at htail
                            simp only [decodePskIdentitiesAux, List.isEmpty_nil, ↓reduceIte,
                              Option.some.injEq] at htail
                            subst htail; exact ⟨ids, rfl, by simpa using hlenT⟩
                        rcases hidsSome with ⟨ids, hidsDec, hnIdsEq⟩
                        have hnIdsLe65535 : nIdsBv.toNat ≤ 65535 := by
                          have h1 := decodePskIdentitiesAux_len_le idsLen idsBytes ids hidsDec
                          rw [hidsBytesL] at h1; omega
                        -- Step into Loop 2 (`while (bp < bend)`)
                        sym =>
                          fsteps_nogrp
                          all_goals (try (tactic =>
                            (exfalso; simp only [hboffEq] at *; omega)))
                          ftactic =>
                            have hbp0 : (BitVec.ofNat 64 (2 + idsLen) + (2 : BitVec 64)).toNat =
                                4 + idsLen := by
                              simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                                show (2 : BitVec 64).toNat = 2 from rfl]; omega
                            exact pm_parse_ch_psk_binders_loop_wp hbsL hmax hbndEq'
                              (by rw [hboffEq, hbp0]) hidsLt hbndZ hbndLt hnIdsEq hnIdsPosEnd
                              hnIdsLe65535 hflL hm_eq0 hRm hmL hfrBs hdecUnf hidsDec hMatch

#assert_std3 pm_parse_ch_psk_body_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
