/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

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
# FrameCalc V2.9 WP Proof of `bssl_tls13_parse_cert_request`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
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

private theorem array_i16_snoc {p : BitVec 64} {xs : List (BitVec 16)} {v : BitVec 16}
    (hmax : (xs.length + 1) * 2 < 2 ^ 64) :
    array (t := i16) p (xs ++ [v]) =
      (array (t := i16) p xs ⋆ cell (t := i16) (p + BitVec.ofNat 64 (xs.length * 2)) v) := by
  induction xs generalizing p with
  | nil =>
    simp only [List.nil_append, array, List.length_nil,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons hd tl ih =>
    simp only [List.cons_append, array, List.length_cons] at hmax ⊢
    have hrec := ih (p := p + BitVec.ofNat 64 i16.bytes) (by omega)
    have ha : p + BitVec.ofNat 64 i16.bytes + BitVec.ofNat 64 (tl.length * 2) =
        p + BitVec.ofNat 64 ((tl.length + 1) * 2) := by
      rw [BitVec.add_assoc]; congr 1
      change 2#64 + BitVec.ofNat 64 (tl.length * 2) = BitVec.ofNat 64 ((tl.length + 1) * 2)
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hrec, ha]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem array_i16_to_region {p : BitVec 64} {xs : List (BitVec 16)}
    {F : Mem 64 → Prop} {m : Mem 64} (hmax : xs.length * 2 < 2 ^ 64)
    (hm : (array (t := i16) p xs ⋆ F) m) :
    (region p (xs.length * 2) ⋆ F) m := by
  induction xs generalizing p F m with
  | nil =>
    simp only [array, List.length_nil, Nat.zero_mul, region_zero_eq_emp] at hm ⊢; exact hm
  | cons hd tl ih =>
    simp only [array, List.length_cons] at hmax hm ⊢
    have h1 : (cell (t := i16) p hd ⋆ (array (t := i16) (p + 2#64) tl ⋆ F)) m := by fperm hm
    have h2 : (region p 2 ⋆ (array (t := i16) (p + 2#64) tl ⋆ F)) m :=
      sep_mono (fun _ hc => by
        dsimp only [cell, bytes, toBits] at hc
        have h16 : (BitVec.setWidth (8 * i16.bytes) hd).toInt = hd.toInt := by
          change (BitVec.setWidth 16 hd).toInt = hd.toInt; rw [BitVec.setWidth_eq]
        rw [h16] at hc
        exact ⟨Int.toBytes 2 hd.toInt, Int.toBytes_length 2 _, hc.symm⟩) h1
    have h3 := ih (p := p + 2#64) (F := region p 2 ⋆ F) (by omega) (by fperm h2)
    have hsp : region p ((tl.length + 1) * 2) =
        (region p 2 ⋆ region (p + 2#64) (tl.length * 2)) :=
      RegionBytes.region_split_eq (by omega) (by omega)
    rw [hsp]; fperm h3

private theorem cr_br_from_inv {ro : RoState} {outAlgsPtr outNumPtr msgPtr : BitVec 64}
    {maxAlgs : BitVec 64} {written : List (BitVec 16)} {msgBs : List UInt8}
    {R : Mem 64 → Prop} {m0 mL m_rem : Mem 64}
    (hmaxAlgs : maxAlgs.toNat * 2 < 2 ^ 64) (hwLe : written.length ≤ maxAlgs.toNat)
    (hm0_eq : (region outAlgsPtr (maxAlgs.toNat * 2) ⋆ cell64 outNumPtr 0#64 ⋆ Eq m_rem) m0)
    (hRm : R m_rem) (hfr : FrameBytesReadable ro m0 R msgPtr msgBs)
    (hmL : (array (t := i16) outAlgsPtr written ⋆
      region (outAlgsPtr + BitVec.ofNat 64 (written.length * 2))
        ((maxAlgs.toNat - written.length) * 2) ⋆
      cell64 outNumPtr 0#64 ⋆ Eq m_rem) mL) :
    BytesReadable ro mL msgPtr msgBs := by
  rcases hfr with hram | ⟨hdi, R_ro, hroM⟩
  · left
    obtain ⟨R', hR'⟩ := hram m_rem hRm
    have h1 : (Eq m_rem ⋆ (array (t := i16) outAlgsPtr written ⋆
        region (outAlgsPtr + BitVec.ofNat 64 (written.length * 2))
          ((maxAlgs.toNat - written.length) * 2) ⋆ cell64 outNumPtr 0#64)) mL := by fperm hmL
    have h2 := sep_mono (fun _ heq => heq ▸ hR') h1
    exact ⟨_, by fperm h2⟩
  · right; refine ⟨?_, R_ro, hroM⟩
    have hro_arr := region_inter_ro_of_mem_disj hdi
      (by fperm hm0_eq : (region outAlgsPtr (maxAlgs.toNat * 2) ⋆ _) m0)
    have hro_num := region_inter_ro_of_mem_disj hdi
      (cell64_eq_region_8 (by fperm hm0_eq : (cell64 outNumPtr 0#64 ⋆ _) m0))
    rcases sep_iff.mp (by fperm hm0_eq :
        (Eq m_rem ⋆ (region outAlgsPtr (maxAlgs.toNat * 2) ⋆ cell64 outNumPtr 0#64)) m0) with
      ⟨_, _, hu0, _, rfl, _⟩
    have hro_rem : m_rem.inter ro.mem = ∅ :=
      Tls13Enc.mem_inter_empty_iff.mpr fun k hk =>
        Tls13Enc.mem_inter_empty_iff.mp hdi k (hu0 ▸ mem_union_iff.mpr (Or.inl hk))
    have hmL_reg : (region outAlgsPtr (maxAlgs.toNat * 2) ⋆ region outNumPtr 8 ⋆ Eq m_rem) mL := by
      have h1 := array_i16_to_region (by omega)
        (by fperm hmL : (array (t := i16) outAlgsPtr written ⋆ _) mL)
      have h2 := cell64_eq_region_8 (by fperm h1 : (cell64 outNumPtr 0#64 ⋆ _) mL)
      have hsp : region outAlgsPtr (maxAlgs.toNat * 2) =
          (region outAlgsPtr (written.length * 2) ⋆
            region (outAlgsPtr + BitVec.ofNat 64 (written.length * 2))
              ((maxAlgs.toNat - written.length) * 2)) :=
        RegionBytes.region_split_eq (by omega) (by omega)
      rw [hsp]; fperm h2
    rcases sep_iff.mp (by fperm hmL_reg :
        (region outAlgsPtr (maxAlgs.toNat * 2) ⋆ (region outNumPtr 8 ⋆ Eq m_rem)) mL) with
      ⟨ma, mb, rfl, _, hA, hB⟩
    rcases sep_iff.mp hB with ⟨mb1, _, rfl, _, hB1, rfl⟩
    refine Tls13Enc.mem_inter_empty_iff.mpr fun k hk => ?_
    rcases mem_union_iff.mp hk with h1 | h2
    · exact Tls13Enc.mem_inter_empty_iff.mp (hro_arr ma hA) k h1
    · rcases mem_union_iff.mp h2 with h2a | h2b
      · exact Tls13Enc.mem_inter_empty_iff.mp (hro_num mb1 hB1) k h2a
      · exact Tls13Enc.mem_inter_empty_iff.mp hro_rem k h2b

/-! ## 2. Inner Loop Helpers (Signature Algorithms & Certificate Authorities) -/

set_option maxHeartbeats 400000 in
private theorem parse_cr_sig_algs_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    {msgPtr outAlgsPtr maxAlgs outNumPtr edPtr slBv copBv : BitVec 64}
    {seenOne : BitVec 8} {msgBs : List UInt8} {written : List (BitVec 16)}
    {R : Mem 64 → Prop} {m0 m_rem mL : Mem 64} {Q : Post [i32]} {X : XPost}
    {Jc : Cont [i8, i64]} {posOff extsLen : Nat}
    (hmaxAlgs2 : maxAlgs.toNat * 2 < 2 ^ 64) (hmax : msgBs.length < 2 ^ 64)
    (hml : 7 + extsLen = msgBs.length)
    (hedEq : edPtr = msgPtr + 7#64 + BitVec.ofNat 64 (posOff + 4))
    (hslFit : posOff + 6 + slBv.toNat ≤ extsLen) (hslEv : slBv.toNat % 2 = 0)
    (hwrL : written.length = copBv.toNat) (hcopLe : copBv.toNat ≤ maxAlgs.toNat)
    (hm0_eq : (region outAlgsPtr (maxAlgs.toNat * 2) ⋆ cell64 outNumPtr 0#64 ⋆ Eq m_rem) m0)
    (hRm : R m_rem) (hfrMsg : FrameBytesReadable ro m0 R msgPtr msgBs)
    (hmL : (array (t := i16) outAlgsPtr written ⋆
      region (outAlgsPtr + BitVec.ofNat 64 (copBv.toNat * 2))
        ((maxAlgs.toNat - copBv.toNat) * 2) ⋆
      cell64 outNumPtr 0#64 ⋆ Eq m_rem) mL)
    (hJc : ∀ (c' : BitVec 64) (wr' : List (BitVec 16)) (m' : Mem 64),
      wr'.length = c'.toNat → c'.toNat ≤ maxAlgs.toNat →
      (array (t := i16) outAlgsPtr wr' ⋆
        region (outAlgsPtr + BitVec.ofNat 64 (c'.toNat * 2))
          ((maxAlgs.toNat - c'.toNat) * 2) ⋆
        cell64 outNumPtr 0#64 ⋆ Eq m_rem) m' →
      Jc (seenOne, c', ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64, i64]]) (fun Js_2 => Blocks.cons (fun p_55 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                args := (Arg.var p_55.2.1, Arg.var slBv, ()) } fun p_56 =>
        .jnz (Arg.var p_56.1)
          (.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p_55.2.1, Arg.imm 2#64, ()) } fun p_57 =>
             .jump Js_2.1 (Arg.var p.1, Arg.var p_57.1, ())) Blocks.nil) fun Js =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                   args := (Arg.var p_55.1, Arg.var maxAlgs, ()) } fun p_57 =>
           .jnz (Arg.var p_57.1)
             (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_55.1, Arg.imm 2#64, ()) } fun p_58 =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var outAlgsPtr, Arg.var p_58.1, ()) } fun p =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var edPtr, Arg.imm 2#64, ()) } fun p_59 =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_59.1, Arg.var p_55.2.1, ()) } fun p_60 =>
              .call "pm_read_u16" (as := [i64]) (bs := [i16]) (Arg.var p_60.1, ()) fun p_61 =>
              .store (t := i16) (Arg.var p_61.1) (Arg.var p.1)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p_55.1, Arg.imm 1#64, ()) } fun p =>
               .jump Js.1 (Arg.var p.1, ())))
             (.jump Js.1 (Arg.var p_55.1, ())))
          (.jump Jc (Arg.var seenOne, Arg.var p_55.1, ()))) Blocks.nil)
        (fun Js => .jump Js.1 (Arg.var copBv, Arg.imm 0#64, ()))) mL := by
  let sl := slBv.toNat
  let InvS : Tup Val [i64, i64] → Mem 64 → Prop := fun (cBv, iBv, ()) mI =>
    iBv.toNat ≤ sl ∧ iBv.toNat % 2 = 0 ∧
    ∃ wrI : List (BitVec 16), wrI.length = cBv.toNat ∧ cBv.toNat ≤ maxAlgs.toNat ∧
      (array (t := i16) outAlgsPtr wrI ⋆
        region (outAlgsPtr + BitVec.ofNat 64 (cBv.toNat * 2))
          ((maxAlgs.toNat - cBv.toNat) * 2) ⋆
        cell64 outNumPtr 0#64 ⋆ Eq m_rem) mI
  refine wpRoInd_loop_inv InvS (fun (_, iBv, ()) _ => sl - iBv.toNat)
    (fun _Js hJs => ?_) (fun Js (cBv, iBv, ()) mI hInvS hIHS => ?_)
  · sym => fsteps_nogrp; tactic =>
      exact ⟨Nat.zero_le _, by simp, written, hwrL, hcopLe, hmL⟩
  · rcases hInvS with ⟨hiLe, hiEv, wrI, hwrIL, hcILe, hmI⟩
    dsimp only [Blocks.get_here]
    by_cases hilt : iBv.toNat < sl
    · have hiInc : (iBv + 2#64).toNat = iBv.toNat + 2 := by
        simp only [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
      by_cases hcopLt : cBv.toNat < maxAlgs.toNat
      · have hbrI := cr_br_from_inv hmaxAlgs2 (hwrIL ▸ hcILe) hm0_eq hRm hfrMsg (hwrIL ▸ hmI)
        have hbrExtsI : BytesReadable ro mI (msgPtr + 7#64) (msgBs.drop 7) := by
          have hsub := bytesReadable_subslice hbrI (off := 7) (n := extsLen) (by omega) hmax
          rwa [List.take_of_length_le (by rw [List.length_drop]; omega)] at hsub
        have hextsBsL : (msgBs.drop 7).length = extsLen := by rw [List.length_drop]; omega
        have haAlg : edPtr + 2#64 + iBv =
            msgPtr + 7#64 + BitVec.ofNat 64 (posOff + 6 + iBv.toNat) := by
          rw [hedEq, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
        have hspStep :
            region (outAlgsPtr + BitVec.ofNat 64 (cBv.toNat * 2))
              ((maxAlgs.toNat - cBv.toNat) * 2) =
            (region (outAlgsPtr + BitVec.ofNat 64 (cBv.toNat * 2)) 2 ⋆
             region (outAlgsPtr + BitVec.ofNat 64 ((cBv.toNat + 1) * 2))
               ((maxAlgs.toNat - (cBv.toNat + 1)) * 2)) := by
          have s := RegionBytes.region_split_eq
            (a := outAlgsPtr + BitVec.ofNat 64 (cBv.toNat * 2))
            (n1 := 2) (n2 := (maxAlgs.toNat - (cBv.toNat + 1)) * 2)
            (n := (maxAlgs.toNat - cBv.toNat) * 2) (by omega) (by omega)
          have ha : outAlgsPtr + BitVec.ofNat 64 (cBv.toNat * 2) + 2#64 =
              outAlgsPtr + BitVec.ofNat 64 ((cBv.toNat + 1) * 2) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
          rw [s, ha]
        rw [hspStep] at hmI
        obtain ⟨oldA, hmI_c⟩ := region_to_cell_bits (w := 16) rfl rfl
          (by fperm hmI : (region (outAlgsPtr + BitVec.ofNat 64 (cBv.toNat * 2)) 2 ⋆ _) mI)
        clear hmI
        have hc2 : cBv * 2#64 = BitVec.ofNat 64 (cBv.toNat * 2) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (2#64 : BitVec 64).toNat = 2 from rfl]
        rw [← hc2] at hmI_c
        sym =>
          fsteps_nogrp
          all_goals (try (tactic => omega))
          ftactic =>
            refine call_pm_read_u16 hU16 hbrExtsI (off := posOff + 6 + iBv.toNat)
              (by omega) (by omega) (by dsimp only [Arg.val]; exact haAlg) ?_
            have hcInc : (cBv + 1#64).toNat = cBv.toNat + 1 := by
              simp only [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
            sym =>
              fsteps_nogrp
              · tactic => rw [hiInc]; omega
              · tactic =>
                  rename_i mI' hmI'
                  let v := pmReadU16Bv ((msgBs.drop 7).getD (posOff + 6 + iBv.toNat) 0)
                    ((msgBs.drop 7).getD (posOff + 6 + iBv.toNat + 1) 0)
                  refine ⟨by rw [hiInc]; omega, by rw [hiInc]; omega, wrI ++ [v],
                    by simp [hwrIL, hcInc], by rw [hcInc]; omega, ?_⟩
                  rw [hcInc, array_i16_snoc (by omega), hwrIL, ← hc2]
                  fperm hmI'
      · sym =>
          fsteps_nogrp
          all_goals tactic =>
            first
            | (rw [hiInc]; omega)
            | exact ⟨by rw [hiInc]; omega, by rw [hiInc]; omega, wrI, hwrIL, hcILe, hmI⟩
            | omega
    · sym =>
        fsteps_nogrp
        all_goals tactic =>
          first
          | exact hJc cBv wrI mI hwrIL hcILe hmI
          | omega

set_option maxHeartbeats 400000 in
private theorem parse_cr_ca_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    {msgPtr edPtr cendBv : BitVec 64} {msgBs : List UInt8}
    {mL : Mem 64} {Q : Post [i32]} {X : XPost} {Jc : Cont []} {posOff extsLen : Nat}
    (hmax : msgBs.length < 2 ^ 64) (hml : 7 + extsLen = msgBs.length)
    (hedEq : edPtr = msgPtr + 7#64 + BitVec.ofNat 64 (posOff + 4))
    (hcendGe2 : 2 ≤ cendBv.toNat) (hcendLt : cendBv.toNat ≤ 65537)
    (hcendFit : posOff + 4 + cendBv.toNat ≤ extsLen)
    (hbrExts : BytesReadable ro mL (msgPtr + 7#64) (msgBs.drop 7))
    (hret50 : Q (-50#32, ()) mL) (hJc : Jc () mL) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p_49 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                args := (Arg.var p_49.1, Arg.var cendBv, ()) } fun p_50 =>
        .jnz (Arg.var p_50.1)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p_49.1, Arg.imm 2#64, ()) } fun p_51 =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                   args := (Arg.var p_51.1, Arg.var cendBv, ()) } fun p_52 =>
           .jnz (Arg.var p_52.1)
             (.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
              .ret (Arg.var p.1, ()))
             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var edPtr, Arg.var p_49.1, ()) } fun p_53 =>
              .call "pm_read_u16" (as := [i64]) (bs := [i16]) (Arg.var p_53.1, ()) fun p_54 =>
      .let_ { sig := [i16], code := OpCode.zext 16 64, args := (Arg.var p_54.1, ()) } fun p_55 =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_49.1, Arg.imm 2#64, ()) } fun p_56 =>
              .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                .let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
                .ret (Arg.var p.1, ())) Blocks.nil) fun Js =>
              .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var p_55.1, Arg.imm 0#64, ()) } fun p_57 =>
              .jnz (Arg.var p_57.1) (.jump Js.1 ())
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_56.1, Arg.var p_55.1, ()) } fun p_58 =>
                 .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                         args := (Arg.var p_58.1, Arg.var cendBv, ()) } fun p =>
                 .jnz (Arg.var p.1) (.jump Js.1 ())
                   (.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_56.1, Arg.var p_55.1, ()) } fun p =>
                    .jump Js_2.1 (Arg.var p.1, ())))))
          (.jump Jc ())) Blocks.nil)
        (fun Js => .jump Js.1 (Arg.imm 2#64, ()))) mL := by
  let cend := cendBv.toNat
  have hextsBsL : (msgBs.drop 7).length = extsLen := by rw [List.length_drop]; omega
  let InvC : Tup Val [i64] → Mem 64 → Prop := fun (cpBv, ()) mC => mC = mL ∧ cpBv.toNat ≤ cend
  refine wpRoInd_loop_inv InvC (fun (cpBv, ()) _ => cend - cpBv.toNat)
    (fun Jca hJca => ?_) (fun Jca (cpBv, ()) mC hInvC hIHC => ?_)
  · sym => fsteps_nogrp; tactic =>
      exact ⟨rfl, by rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega⟩
  · rcases hInvC with ⟨rfl, hcpLe⟩
    dsimp only [Blocks.get_here]
    by_cases hcplt : cpBv.toNat < cend
    · by_cases hcp2 : cpBv.toNat + 2 > cend
      · sym => fsteps_nogrp; all_goals tactic =>
          first
          | exact hret50
          | (exfalso; simp only [show (2#64 : BitVec 64).toNat = 2 from rfl] at hc
             try rw [Nat.mod_eq_of_lt (by omega : cpBv.toNat + 2 < 2 ^ 64)] at hc
             omega)
      · have haCp : edPtr + cpBv = msgPtr + 7#64 + BitVec.ofNat 64 (posOff + 4 + cpBv.toNat) := by
          rw [hedEq, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        sym =>
          fsteps_nogrp
          all_goals (try (tactic =>
            (exfalso; simp only [show (2#64 : BitVec 64).toNat = 2 from rfl] at hc
             try rw [Nat.mod_eq_of_lt (by omega : cpBv.toNat + 2 < 2 ^ 64)] at hc
             omega)))
          ftactic =>
            refine call_pm_read_u16 hU16 hbrExts (off := posOff + 4 + cpBv.toNat)
              (by omega) (by omega) (by dsimp only [Arg.val]; exact haCp) ?_
            obtain ⟨hdnlZ, hdnlLt⟩ := bv64_zext16_pmU16_lt (msgBs.drop 7) (posOff + 4 + cpBv.toNat)
            let dnl := cwReadU16Nat (msgBs.drop 7) (posOff + 4 + cpBv.toNat)
            have hdnlN : (pmReadU16Bv ((msgBs.drop 7).getD (posOff + 4 + cpBv.toNat) 0)
                ((msgBs.drop 7).getD (posOff + 4 + cpBv.toNat + 1) 0)).toNat = dnl :=
              pmReadU16Bv_toNat _ _
            have hcpN : (cpBv + 2#64 + BitVec.setWidth 64
                (pmReadU16Bv ((msgBs.drop 7).getD (posOff + 4 + cpBv.toNat) 0)
                  ((msgBs.drop 7).getD (posOff + 4 + cpBv.toNat + 1) 0))).toNat =
                cpBv.toNat + 2 + dnl := by
              simp only [BitVec.toNat_add, hdnlZ,
                show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
            by_cases hdnlBad : dnl = 0 ∨ cpBv.toNat + 2 + dnl > cend
            · sym => fsteps_nogrp; all_goals tactic =>
                first
                | exact hret50
                | (exfalso; rcases hdnlBad with h1 | h1
                   · rename_i hnz
                     apply hnz; apply BitVec.eq_of_toNat_eq
                     rw [hdnlZ, BitVec.toNat_zero]; exact h1
                   · simp only [hdnlN] at hc
                     have hlt2 : cpBv.toNat + 2 < 2 ^ 64 := by omega
                     rw [Nat.mod_eq_of_lt hlt2,
                       Nat.mod_eq_of_lt (by omega : cpBv.toNat + 2 + dnl < 2 ^ 64)] at hc
                     omega)
            · rcases not_or.mp hdnlBad with ⟨hdnlNz, _⟩
              sym =>
                fsteps_nogrp
                all_goals tactic =>
                  first
                  | (rw [hcpN]; omega)
                  | exact ⟨rfl, by rw [hcpN]; omega⟩
                  | (exfalso; apply hdnlNz; rw [← hdnlZ, hc]; rfl)
                  | (exfalso; simp only [hdnlN] at hc
                     have hlt2 : cpBv.toNat + 2 < 2 ^ 64 := by omega
                     rw [Nat.mod_eq_of_lt hlt2,
                       Nat.mod_eq_of_lt (by omega : cpBv.toNat + 2 + dnl < 2 ^ 64)] at hc
                     omega)
    · sym =>
        fsteps_nogrp
        all_goals tactic =>
          first
          | exact hJc
          | omega

/-! ## 3. Extension Dispatch Helper (`0x000d` / `0x002f` / other) -/

set_option maxHeartbeats 500000 in
private theorem parse_cr_ext_dispatch_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    {msgPtr outAlgsPtr maxAlgs outNumPtr edPtr elBv copBv : BitVec 64}
    {etBv : BitVec 16} {seenBv : BitVec 8} {msgBs : List UInt8} {written : List (BitVec 16)}
    {R : Mem 64 → Prop} {m0 m_rem mL : Mem 64} {Q : Post [i32]} {X : XPost}
    {Jc : Cont [i8, i64]} {posOff extsLen : Nat}
    (hmaxAlgs2 : maxAlgs.toNat * 2 < 2 ^ 64) (hmax : msgBs.length < 2 ^ 64)
    (hml : 7 + extsLen = msgBs.length)
    (hedEq : edPtr = msgPtr + 7#64 + BitVec.ofNat 64 (posOff + 4))
    (helFit : posOff + 4 + elBv.toNat ≤ extsLen) (helLt : elBv.toNat < 65536)
    (hwrL : written.length = copBv.toNat) (hcopLe : copBv.toNat ≤ maxAlgs.toNat)
    (hm0_eq : (region outAlgsPtr (maxAlgs.toNat * 2) ⋆ cell64 outNumPtr 0#64 ⋆ Eq m_rem) m0)
    (hRm : R m_rem) (hfrMsg : FrameBytesReadable ro m0 R msgPtr msgBs)
    (hbrExts : BytesReadable ro mL (msgPtr + 7#64) (msgBs.drop 7))
    (hmL : (array (t := i16) outAlgsPtr written ⋆
      region (outAlgsPtr + BitVec.ofNat 64 (copBv.toNat * 2))
        ((maxAlgs.toNat - copBv.toNat) * 2) ⋆
      cell64 outNumPtr 0#64 ⋆ Eq m_rem) mL)
    (hret50 : Q (-50#32, ()) mL)
    (hJc : ∀ (s' : BitVec 8) (c' : BitVec 64) (wr' : List (BitVec 16)) (m' : Mem 64),
      wr'.length = c'.toNat → c'.toNat ≤ maxAlgs.toNat →
      (array (t := i16) outAlgsPtr wr' ⋆
        region (outAlgsPtr + BitVec.ofNat 64 (c'.toNat * 2))
          ((maxAlgs.toNat - c'.toNat) * 2) ⋆
        cell64 outNumPtr 0#64 ⋆ Eq m_rem) m' →
      Jc (s', c', ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i16], code := OpCode.zext 16 32, args := (Arg.var etBv, ()) } fun p_44 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
               args := (Arg.var p_44.1, Arg.imm 13#32, ()) } fun p_45 =>
       .jnz (Arg.var p_45.1)
         (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                  args := (Arg.var elBv, Arg.imm 4#64, ()) } fun p_46 =>
          .jnz (Arg.var p_46.1)
            (.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
             .ret (Arg.var p.1, ()))
            (.call "pm_read_u16" (as := [i64]) (bs := [i16]) (Arg.var edPtr, ()) fun p_47 =>
      .let_ { sig := [i16], code := OpCode.zext 16 64, args := (Arg.var p_47.1, ()) } fun p_48 =>
             .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               .let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
               .ret (Arg.var p.1, ())) Blocks.nil) fun Js_1 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.imm 2#64, Arg.var p_48.1, ()) } fun p_49 =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                     args := (Arg.var p_49.1, Arg.var elBv, ()) } fun p_50 =>
             .jnz (Arg.var p_50.1) (.jump Js_1.1 ())
               (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                        args := (Arg.var p_48.1, Arg.imm 2#64, ()) } fun p_51 =>
                .jnz (Arg.var p_51.1) (.jump Js_1.1 ())
                  (.let_ { sig := [i64, i64], code := OpCode.and i64,
                           args := (Arg.var p_48.1, Arg.imm 1#64, ()) } fun p_52 =>
                   .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                           args := (Arg.var p_52.1, Arg.imm 0#64, ()) } fun p_53 =>
                   .jnz (Arg.var p_53.1) (.jump Js_1.1 ())
                     (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                              args := (Arg.imm 1#32, ()) } fun p_54 =>
                      .group (sig := [[i64, i64]]) (fun Js_2 => Blocks.cons (fun p_55 =>
                        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                                args := (Arg.var p_55.2.1, Arg.var p_48.1, ()) } fun p_56 =>
                        .jnz (Arg.var p_56.1)
                          (.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
                             .let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var p_55.2.1, Arg.imm 2#64, ()) } fun p_57 =>
                             .jump Js_2.1 (Arg.var p.1, Arg.var p_57.1, ())) Blocks.nil) fun Js =>
                           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                                   args := (Arg.var p_55.1, Arg.var maxAlgs, ()) } fun p_57 =>
                           .jnz (Arg.var p_57.1)
                             (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var p_55.1, Arg.imm 2#64, ()) } fun p_58 =>
                              .let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var outAlgsPtr, Arg.var p_58.1, ()) } fun p =>
                              .let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var edPtr, Arg.imm 2#64, ()) } fun p_59 =>
                              .let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p_59.1, Arg.var p_55.2.1, ()) } fun p_60 =>
      .call "pm_read_u16" (as := [i64]) (bs := [i16]) (Arg.var p_60.1, ()) fun p_61 =>
                              .store (t := i16) (Arg.var p_61.1) (Arg.var p.1)
                              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var p_55.1, Arg.imm 1#64, ()) } fun p =>
                               .jump Js.1 (Arg.var p.1, ())))
                             (.jump Js.1 (Arg.var p_55.1, ())))
                          (.jump Jc (Arg.var p_54.1, Arg.var p_55.1, ()))) Blocks.nil)
                        (fun Js => .jump Js.1 (Arg.var copBv, Arg.imm 0#64, ())))))))
         (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            .jump Jc (Arg.var seenBv, Arg.var copBv, ())) Blocks.nil) fun Js_outer =>
          .let_ { sig := [i16], code := OpCode.zext 16 32, args := (Arg.var etBv, ()) } fun p =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var p.1, Arg.imm 47#32, ()) } fun p =>
          .jnz (Arg.var p.1)
            (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                     args := (Arg.var elBv, Arg.imm 4#64, ()) } fun p =>
             .jnz (Arg.var p.1)
               (.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
                .ret (Arg.var p.1, ()))
               (.call "pm_read_u16" (as := [i64]) (bs := [i16]) (Arg.var edPtr, ()) fun p =>
      .let_ { sig := [i16], code := OpCode.zext 16 64, args := (Arg.var p.1, ()) } fun p =>
                .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      .let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
                  .ret (Arg.var p.1, ())) Blocks.nil) fun Js_1 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.imm 2#64, Arg.var p.1, ()) } fun p_46 =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                        args := (Arg.var p_46.1, Arg.var elBv, ()) } fun p_47 =>
                .jnz (Arg.var p_47.1) (.jump Js_1.1 ())
                  (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                           args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p_48 =>
                   .jnz (Arg.var p_48.1) (.jump Js_1.1 ())
                     (.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.imm 2#64, Arg.var p.1, ()) } fun p_cend =>
                      .group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p_49 =>
                        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                                args := (Arg.var p_49.1, Arg.var p_cend.1, ()) } fun p_50 =>
                        .jnz (Arg.var p_50.1)
                          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var p_49.1, Arg.imm 2#64, ()) } fun p_51 =>
                           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                   args := (Arg.var p_51.1, Arg.var p_cend.1, ()) } fun p_52 =>
                           .jnz (Arg.var p_52.1)
      (.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
                              .ret (Arg.var p.1, ()))
                             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var edPtr, Arg.var p_49.1, ()) } fun p_53 =>
      .call "pm_read_u16" (as := [i64]) (bs := [i16]) (Arg.var p_53.1, ()) fun p_54 =>
      .let_ { sig := [i16], code := OpCode.zext 16 64, args := (Arg.var p_54.1, ()) } fun p_55 =>
                              .let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p_49.1, Arg.imm 2#64, ()) } fun p_56 =>
                              .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      .let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
                                .ret (Arg.var p.1, ())) Blocks.nil) fun Js =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                      args := (Arg.var p_55.1, Arg.imm 0#64, ()) } fun p_57 =>
                              .jnz (Arg.var p_57.1) (.jump Js.1 ())
                                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var p_56.1, Arg.var p_55.1, ()) } fun p_58 =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                         args := (Arg.var p_58.1, Arg.var p_cend.1, ()) } fun p =>
                                 .jnz (Arg.var p.1) (.jump Js.1 ())
                                   (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var p_56.1, Arg.var p_55.1, ()) } fun p =>
                                    .jump Js_2.1 (Arg.var p.1, ())))))
                          (.jump Js_outer.1 ())) Blocks.nil)
                        (fun Js => .jump Js.1 (Arg.imm 2#64, ()))))))
            (.jump Js_outer.1 ()))) mL := by
  have hextsBsL : (msgBs.drop 7).length = extsLen := by rw [List.length_drop]; omega
  let el := elBv.toNat
  by_cases h0d : etBv = 0x000d#16
  · subst h0d
    by_cases hel4 : el < 4
    · sym => fsteps_nogrp; all_goals tactic =>
        first
        | exact hret50
        | (exfalso; simp only [show (4#64 : BitVec 64).toNat = 4 from rfl] at hc; omega)
    · sym =>
        fsteps_nogrp
        all_goals (try (tactic =>
          (exfalso; simp only [show (4#64 : BitVec 64).toNat = 4 from rfl] at hc; omega)))
        ftactic =>
          refine call_pm_read_u16 hU16 hbrExts (off := posOff + 4) (by omega) (by omega)
            (by dsimp only [Arg.val]; exact hedEq) ?_
          obtain ⟨hslZ, hslLt⟩ := bv64_zext16_pmU16_lt (msgBs.drop 7) (posOff + 4)
          let sl := cwReadU16Nat (msgBs.drop 7) (posOff + 4)
          have hslN : (pmReadU16Bv ((msgBs.drop 7).getD (posOff + 4) 0)
              ((msgBs.drop 7).getD (posOff + 4 + 1) 0)).toNat = sl := pmReadU16Bv_toNat _ _
          by_cases hslBad : 2 + sl ≠ el ∨ sl < 2 ∨ sl % 2 ≠ 0
          · sym => fsteps_nogrp; all_goals tactic =>
              first
              | exact hret50
              | (exfalso; rcases hslBad with h1 | h1 | h1
                 · apply h1
                   have h2 := congrArg BitVec.toNat (Classical.not_not.mp
                     (‹¬¬(2#64 + BitVec.setWidth 64 (pmReadU16Bv
                       ((msgBs.drop 7).getD (posOff + 4) 0)
                       ((msgBs.drop 7).getD (posOff + 4 + 1) 0)) = elBv)›))
                   simp only [BitVec.toNat_add, hslZ,
                     show (2#64 : BitVec 64).toNat = 2 from rfl] at h2
                   omega
                 · simp only [hslZ, hslN] at *; omega
                 · have hmod : (BitVec.setWidth 64 (pmReadU16Bv ((msgBs.drop 7).getD (posOff + 4) 0)
                       ((msgBs.drop 7).getD (posOff + 4 + 1) 0)) &&& 1#64).toNat = sl % 2 := by
                     rw [BitVec.toNat_and, hslZ, show (1#64 : BitVec 64).toNat = 1 from rfl,
                       Nat.and_one_is_mod]
                   have hne : (BitVec.setWidth 64 (pmReadU16Bv ((msgBs.drop 7).getD (posOff + 4) 0)
                       ((msgBs.drop 7).getD (posOff + 4 + 1) 0)) &&& 1#64) ≠ 0#64 :=
                     fun hz => h1 (by rw [← hmod, hz]; rfl)
                   exact hne (Classical.not_not.mp ‹_›))
          · rcases not_or.mp hslBad with ⟨hslEq, hr⟩
            rcases not_or.mp hr with ⟨hslGe2, hslEven⟩
            have hslEq' : 2 + sl = el := Classical.not_not.mp hslEq
            have hslEven' : sl % 2 = 0 := Classical.not_not.mp hslEven
            sym =>
              fsteps_nogrp
              all_goals (try (tactic =>
                first
                | (exfalso; apply hc; apply BitVec.eq_of_toNat_eq
                   simp only [BitVec.toNat_add, hslZ,
                     show (2#64 : BitVec 64).toNat = 2 from rfl]; omega)
                | (exfalso; simp only [hslZ, hslN,
                    show (2#64 : BitVec 64).toNat = 2 from rfl] at hc; omega)
                | (exfalso; apply hc; apply BitVec.eq_of_toNat_eq
                   rw [BitVec.toNat_and, hslZ, show (1#64 : BitVec 64).toNat = 1 from rfl,
                     Nat.and_one_is_mod, BitVec.toNat_zero]; exact hslEven')))
              ftactic =>
                exact parse_cr_sig_algs_loop_wp hU16 (posOff := posOff) (extsLen := extsLen)
                  hmaxAlgs2 hmax hml hedEq (by rw [hslZ]; omega) (by rw [hslZ]; exact hslEven')
                  hwrL hcopLe hm0_eq hRm hfrMsg hmL
                  (fun c' wr' m' h1 h2 h3 => hJc (BitVec.setWidth 8 1#32) c' wr' m' h1 h2 h3)
  · by_cases h2f : etBv = 0x002f#16
    · subst h2f
      by_cases hel4 : el < 4
      · sym => fsteps_nogrp; all_goals tactic =>
          first
          | exact hret50
          | (exfalso; simp only [show (4#64 : BitVec 64).toNat = 4 from rfl] at hc; omega)
      · sym =>
          fsteps_nogrp
          all_goals (try (tactic =>
            (exfalso; simp only [show (4#64 : BitVec 64).toNat = 4 from rfl] at hc; omega)))
          ftactic =>
            refine call_pm_read_u16 hU16 hbrExts (off := posOff + 4) (by omega) (by omega)
              (by dsimp only [Arg.val]; exact hedEq) ?_
            obtain ⟨hcalZ, hcalLt⟩ := bv64_zext16_pmU16_lt (msgBs.drop 7) (posOff + 4)
            let cal := cwReadU16Nat (msgBs.drop 7) (posOff + 4)
            by_cases hcalBad : 2 + cal ≠ el ∨ cal = 0
            · sym => fsteps_nogrp; all_goals tactic =>
                first
                | exact hret50
                | (exfalso; rcases hcalBad with h1 | h1
                   · apply h1
                     have h2 := congrArg BitVec.toNat (Classical.not_not.mp
                       (‹¬¬(2#64 + BitVec.setWidth 64 (pmReadU16Bv
                         ((msgBs.drop 7).getD (posOff + 4) 0)
                         ((msgBs.drop 7).getD (posOff + 4 + 1) 0)) = elBv)›))
                     simp only [BitVec.toNat_add, hcalZ,
                       show (2#64 : BitVec 64).toNat = 2 from rfl] at h2
                     omega
                   · apply hc; apply BitVec.eq_of_toNat_eq
                     rw [hcalZ, BitVec.toNat_zero]; exact h1)
            · rcases not_or.mp hcalBad with ⟨hcalEq, hcalNz⟩
              have hcalEq' : 2 + cal = el := Classical.not_not.mp hcalEq
              sym =>
                fsteps_nogrp
                all_goals (try (tactic =>
                  first
                  | (exfalso; apply hc; apply BitVec.eq_of_toNat_eq
                     rw [BitVec.toNat_add, hcalZ, show (2#64 : BitVec 64).toNat = 2 from rfl]
                     omega)
                  | (exfalso; apply hcalNz; rw [← hcalZ, hc]; rfl)))
                ftactic =>
                  have hcendTo : (2#64 + BitVec.setWidth 64 (pmReadU16Bv
                      ((msgBs.drop 7).getD (posOff + 4) 0)
                      ((msgBs.drop 7).getD (posOff + 4 + 1) 0))).toNat = 2 + cal := by
                    rw [BitVec.toNat_add, hcalZ, show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
                  exact parse_cr_ca_loop_wp hU16 (posOff := posOff) (extsLen := extsLen)
                    hmax hml hedEq (by rw [hcendTo]; omega) (by rw [hcendTo]; omega)
                    (by rw [hcendTo]; omega) hbrExts hret50
                    (by sym => fsteps; tactic => exact hJc seenBv copBv written mL hwrL hcopLe hmL)
    · sym =>
        fsteps_nogrp
        all_goals tactic =>
          first
          | exact hJc seenBv copBv written mL hwrL hcopLe hmL
          | (exfalso; apply h0d; bv_omega)
          | (exfalso; apply h2f; bv_omega)

/-! ## 4. Main WP Theorem -/

-- preflight: allow-maxhb: RFC 8446 CertificateRequest extension-validation loop WP proof
set_option maxHeartbeats 800000 in
/-- WP soundness proof for `bssl_tls13_parse_cert_request`. -/
public theorem bssl_tls13_parse_cert_request_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    (hU24 : Γ.Has "pm_read_u24" (pmReadU24Spec ro))
    (hPrior : Γ.Has "pm_has_prior_ext" (pmHasPriorExtSpec ro)) :
    ∀ a m Q X, bsslTls13ParseCertRequestSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_parse_cert_request_body a m Q X := by
  rintro ⟨msgPtr, msgLen, outAlgsPtr, maxAlgs, outNumPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13ParseCertRequestSpec, withZeroOutLen] at hPre
  unfold Func.wpRoInd bssl_tls13_parse_cert_request_body
  by_cases hon : outNumPtr = 0#64
  · rw [ite_eq_left hon] at hPre; subst hon
    rw [ite_eq_left (Or.inr (Or.inl rfl))] at hPre
    by_cases h1 : msgPtr = 0#64 <;> (try subst h1) <;> sym => fsteps
  · rw [ite_eq_right hon] at hPre
    rcases hPre with ⟨R_n, hm_n, hKn⟩
    obtain ⟨oldN, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl hm_n
    clear hm_n
    sym =>
      fstep; fstep; fstep; fstep; fstep; ftactic =>
        rename_i m0_st hm0_st
        apply hJ
        have hPost := hKn m0_st hm0_st
        by_cases hbad0 : msgPtr = 0#64 ∨ outNumPtr = 0#64 ∨ (maxAlgs ≠ 0#64 ∧ outAlgsPtr = 0#64)
        · rw [ite_eq_left hbad0] at hPost
          rcases hbad0 with rfl | h0 | ⟨hmaxNz, rfl⟩
          · sym => fsteps
          · exact absurd h0 hon
          · have hpos : 0 < maxAlgs.toNat :=
              Nat.pos_of_ne_zero fun h => hmaxNz (BitVec.eq_of_toNat_eq (by simpa using h))
            have hult : BitVec.ult 0#64 maxAlgs = true := by
              rw [BitVec.ult]; exact decide_eq_true hpos
            by_cases h1 : msgPtr = 0#64 <;> (try subst h1) <;> sym => fsteps
        · rw [ite_eq_right hbad0] at hPost
          rcases not_or.mp hbad0 with ⟨hmsgNz, hr1⟩
          rcases not_or.mp hr1 with ⟨_, hmaxOk⟩
          by_cases hlt4 : msgLen.toNat < 4
          · rw [ite_eq_left hlt4] at hPost
            have hltB : BitVec.ult msgLen 4#64 = true := by
              rw [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl]
              exact decide_eq_true hlt4
            by_cases hmax0 : maxAlgs = 0#64
            · subst hmax0; sym => fsteps
            · have houtNz : outAlgsPtr ≠ 0#64 := fun h => hmaxOk ⟨hmax0, h⟩
              have hpos : 0 < maxAlgs.toNat :=
                Nat.pos_of_ne_zero fun h => hmax0 (BitVec.eq_of_toNat_eq (by simpa using h))
              have hult : BitVec.ult 0#64 maxAlgs = true := by
                rw [BitVec.ult]; exact decide_eq_true hpos
              sym => fsteps
          · rw [ite_eq_right hlt4] at hPost
            rcases hPost with ⟨msgBs, R, hml, hmaxAlgs2, hfrMsg, hm0R, hQ⟩
            have hmax : msgBs.length < 2 ^ 64 := hml ▸ msgLen.isLt
            obtain ⟨m_rem, hm0_eq_raw, hRm⟩ := sep_eq_rem_intro
              (by fperm hm0R : ((region outAlgsPtr (maxAlgs.toNat * 2) ⋆
                cell64 outNumPtr 0#64) ⋆ R) m0_st)
            have hm0_eq : (region outAlgsPtr (maxAlgs.toNat * 2) ⋆ cell64 outNumPtr 0#64 ⋆
                Eq m_rem) m0_st := by fperm hm0_eq_raw
            have hbr0 : BytesReadable ro m0_st msgPtr msgBs :=
              bytesReadable_of_frame (by fperm hm0R : ((region outAlgsPtr (maxAlgs.toNat * 2) ⋆
                cell64 outNumPtr 0#64) ⋆ R) m0_st) hfrMsg
            have hretErr0 : ∀ (rc : BitVec 32), (rc = -10#32 ∨ rc = -47#32 ∨ rc = -50#32) →
                Q (rc, ()) m0_st := fun rc hrc => by
              have hne1 : rc ≠ 1#32 := by rcases hrc with rfl | rfl | rfl <;> decide
              refine hQ rc 0#64 [] m0_st (Or.inr hrc) rfl (Nat.zero_le _) ?_
              rw [ite_eq_right hne1]
              simp only [array, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul,
                Nat.sub_zero, BitVec.add_zero]
              fperm hm0R
            have hretErrL : ∀ (rc : BitVec 32) (copiedBv : BitVec 64) (written : List (BitVec 16))
                (mL : Mem 64),
                (rc = -10#32 ∨ rc = -47#32 ∨ rc = -50#32) →
                written.length = copiedBv.toNat → copiedBv.toNat ≤ maxAlgs.toNat →
                (array (t := i16) outAlgsPtr written ⋆
                  region (outAlgsPtr + BitVec.ofNat 64 (copiedBv.toNat * 2))
                    ((maxAlgs.toNat - copiedBv.toNat) * 2) ⋆
                  cell64 outNumPtr 0#64 ⋆ Eq m_rem) mL →
                Q (rc, ()) mL := fun rc cBv wr mL hrc hwl hle hmL => by
              have hne1 : rc ≠ 1#32 := by rcases hrc with rfl | rfl | rfl <;> decide
              have hmL' := sep_eq_rem_elim (by fperm hmL : (_ ⋆ Eq m_rem) mL) hRm
              refine hQ rc cBv wr mL (Or.inr hrc) hwl hle ?_
              rw [ite_eq_right hne1]; fperm hmL'
            have hld0 : loadVal (roLoadMem ro.mem m0_st) i8
                (msgPtr + BitVec.signExtend 64 (0 : Val i32)) =
                some (msgBs.getD 0 0).toBitVec := by
              rw [add_sext0]
              simpa using load_byte_getD_of_bytesReadable hbr0 (off := 0) (by omega) hmax
            have hguard : ∀ (x : BitVec 64), (x = 0#64 → False) → True := fun _ _ => trivial
            -- Step null guards and join `if (maxAlgs > 0 && outAlgsPtr == 0)`
            sym =>
              fstep; fstep; fstep
              all_goals (try (tactic => exact absurd ‹_› hmsgNz))
              fstep; fstep
              all_goals (try (tactic => exact absurd ‹_› hon))
              ftactic =>
                refine FC.Head.wpRoInd_join_group (fun (_ : Tup Val []) m_in => m_in = m0_st)
                  ?_ (fun _J1 _hJ1 => by
                    by_cases hmax0 : maxAlgs = 0#64
                    · subst hmax0; sym => fsteps; tactic => rfl
                    · have houtNz : outAlgsPtr ≠ 0#64 := fun h => hmaxOk ⟨hmax0, h⟩
                      have hpos : 0 < maxAlgs.toNat :=
                        Nat.pos_of_ne_zero fun h => hmax0 (BitVec.eq_of_toNat_eq (by simpa using h))
                      sym => fsteps; all_goals tactic =>
                        first
                        | rfl
                        | exact absurd ‹_› houtNz
                        | (exfalso; simp only [show (0 : BitVec 64).toNat = 0 from rfl] at *
                           omega))
                rintro _ ⟨⟩ m_in hm_in; subst m_in
                sym =>
                  fsteps_nogrp
                  all_goals (try (tactic =>
                    (exfalso; simp only [show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)))
                  ftactic =>
                    refine FC.Head.head_wpRoInd_load rfl hld0 ?_
                    by_cases hmt13 : msgBs.getD 0 0 ≠ 13
                    · have hmtBv : (msgBs.getD 0 0).toBitVec ≠ 13#8 := fun h =>
                        hmt13 (UInt8.eq_of_toBitVec_eq h)
                      sym => fsteps_nogrp; all_goals tactic =>
                        first
                        | exact hretErr0 (-10#32) (Or.inl rfl)
                        | (exfalso; apply hmtBv; bv_omega)
                    have hmtEq : (msgBs.getD 0 0).toBitVec = 13#8 := by
                      rw [Classical.not_not.mp hmt13]; rfl
                    sym =>
                      fsteps_nogrp
                      all_goals (try (tactic => (exfalso; rw [hmtEq] at *; bv_omega)))
                      ftactic =>
                        refine call_pm_read_u24 hU24 hbr0 (off := 1) (by omega) hmax
                          (by dsimp only [Arg.val]; rfl) ?_
                        obtain ⟨hblenZ, hblenLt⟩ := bv64_zext32_pmU24_lt msgBs 1
                        let blen := cwReadU24Nat msgBs 1
                        by_cases hblBad : 4 + blen ≠ msgLen.toNat ∨ blen < 3
                        · sym => fsteps_nogrp; all_goals tactic =>
                            first
                            | exact hretErr0 (-50#32) (Or.inr (Or.inr rfl))
                            | (exfalso; rcases hblBad with h | h <;>
                                simp only [hblenZ, BitVec.toNat_add,
                                  show (4 : BitVec 64).toNat = 4 from rfl,
                                  show (3 : BitVec 64).toNat = 3 from rfl] at * <;> omega)
                        rcases not_or.mp hblBad with ⟨hblEq, hblGe3⟩
                        have hblEq' : 4 + blen = msgLen.toNat := Classical.not_not.mp hblEq
                        have hld4 : loadVal (roLoadMem ro.mem m0_st) i8
                            (msgPtr + BitVec.signExtend 64 (4 : Val i32)) =
                            some (msgBs.getD 4 0).toBitVec := by
                          rw [show BitVec.signExtend 64 (4 : Val i32) = 4#64 by decide]
                          simpa using load_byte_getD_of_bytesReadable hbr0 (off := 4)
                            (by omega) hmax
                        sym =>
                          fsteps_nogrp
                          all_goals (try (tactic =>
                            (exfalso; simp only [hblenZ,
                              show (4 : BitVec 64).toNat = 4 from rfl,
                              show (3 : BitVec 64).toNat = 3 from rfl] at *; omega)))
                          ftactic =>
                            refine FC.Head.head_wpRoInd_load rfl hld4 ?_
                            by_cases hctx0 : msgBs.getD 4 0 ≠ 0
                            · have hctxBv : (msgBs.getD 4 0).toBitVec ≠ 0#8 := fun h =>
                                hctx0 (UInt8.eq_of_toBitVec_eq h)
                              sym => fsteps_nogrp; all_goals tactic =>
                                first
                                | exact hretErr0 (-50#32) (Or.inr (Or.inr rfl))
                                | (exfalso; apply hctxBv; bv_omega)
                            have hctxEq : (msgBs.getD 4 0).toBitVec = 0#8 := by
                              rw [Classical.not_not.mp hctx0]; rfl
                            sym =>
                              fsteps_nogrp
                              all_goals (try (tactic => (exfalso; rw [hctxEq] at *; bv_omega)))
                              ftactic =>
                                refine call_pm_read_u16 hU16 hbr0 (off := 5) (by omega) hmax
                                  (by dsimp only [Arg.val]; rfl) ?_
                                obtain ⟨hextsZ, hextsLt⟩ := bv64_zext16_pmU16_lt msgBs 5
                                let extsLen := cwReadU16Nat msgBs 5
                                by_cases hextsBad : 3 + extsLen ≠ blen
                                · sym => fsteps_nogrp; all_goals tactic =>
                                    first
                                    | exact hretErr0 (-50#32) (Or.inr (Or.inr rfl))
                                    | (exfalso; simp only [hblenZ, hextsZ, BitVec.toNat_add,
                                        show (3 : BitVec 64).toNat = 3 from rfl] at *; omega)
                                have hextsEq : 3 + extsLen = blen := Classical.not_not.mp hextsBad
                                -- Step into outer `while (pos < exts_len)` loop
                                sym =>
                                  fstep; fstep; fstep; fstep
                                  all_goals (try (tactic =>
                                    (exfalso; simp only [hblenZ, hextsZ,
                                      show (3 : BitVec 64).toNat = 3 from rfl] at *; omega)))
                                  ftactic =>
                                    let Inv : Tup Val [i64, i8, i64] → Mem 64 → Prop :=
                                      fun (posBv, _seenBv, copBv, ()) mL =>
                                        posBv.toNat ≤ extsLen ∧
                                        ∃ written : List (BitVec 16),
                                          written.length = copBv.toNat ∧
                                          copBv.toNat ≤ maxAlgs.toNat ∧
                                          (array (t := i16) outAlgsPtr written ⋆
                                            region (outAlgsPtr + BitVec.ofNat 64
                                              (copBv.toNat * 2))
                                              ((maxAlgs.toNat - copBv.toNat) * 2) ⋆
                                            cell64 outNumPtr 0#64 ⋆ Eq m_rem) mL
                                    refine wpRoInd_loop_inv Inv
                                      (fun (posBv, _, _, ()) _ => extsLen - posBv.toNat)
                                      (fun J hJ => ?_)
                                      (fun J (posBv, seenBv, copBv, ()) mL hInv hIH => ?_)
                                    · sym => fsteps_nogrp; tactic =>
                                        refine ⟨Nat.zero_le _, [], rfl, Nat.zero_le _, ?_⟩
                                        simp only [array, show (0 : BitVec 64).toNat = 0 from rfl,
                                          Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
                                        fperm hm0_eq
                                    · rcases hInv with ⟨hposLe, written, hwrL, hcopLe, hmL⟩
                                      dsimp only [Blocks.get_here]
                                      have hbrL : BytesReadable ro mL msgPtr msgBs :=
                                        cr_br_from_inv hmaxAlgs2 (hwrL ▸ hcopLe) hm0_eq hRm
                                          hfrMsg (hwrL ▸ hmL)
                                      have hbrExts : BytesReadable ro mL (msgPtr + 7#64)
                                          (msgBs.drop 7) := by
                                        have hsub := bytesReadable_subslice hbrL (off := 7)
                                          (n := extsLen) (by omega) hmax
                                        rwa [List.take_of_length_le
                                          (by rw [List.length_drop, hml]; omega)] at hsub
                                      have hextsBsL : (msgBs.drop 7).length = extsLen := by
                                        rw [List.length_drop, hml]; omega
                                      by_cases hplt : posBv.toNat < extsLen
                                      · by_cases h4 : posBv.toNat + 4 > extsLen
                                        · sym => fsteps_nogrp; all_goals tactic =>
                                            first
                                            | exact hretErrL (-50#32) copBv written mL
                                                (Or.inr (Or.inr rfl)) hwrL hcopLe hmL
                                            | (exfalso; simp only [hextsZ, BitVec.toNat_add,
                                                show (4 : BitVec 64).toNat = 4 from rfl] at *;
                                                omega)
                                        have hpBvEq : posBv = BitVec.ofNat 64 posBv.toNat := by
                                          apply BitVec.eq_of_toNat_eq; simp
                                        sym =>
                                          fsteps_nogrp
                                          all_goals (try (tactic =>
                                            (exfalso; simp only [hextsZ,
                                              show (4 : BitVec 64).toNat = 4 from rfl] at *;
                                              omega)))
                                          ftactic =>
                                            refine call_pm_read_u16 hU16 hbrExts
                                              (off := posBv.toNat) (by omega) (by omega)
                                              (by dsimp only [Arg.val]; rw [← hpBvEq]; rfl) ?_
                                            have hp2Bv : msgPtr + 7#64 + posBv + (2 : BitVec 64) =
                                                msgPtr + 7#64 + BitVec.ofNat 64
                                                  (posBv.toNat + 2) := by
                                              rw [BitVec.add_assoc]; congr 1
                                            sym => fsteps_nogrp; ftactic =>
                                              refine call_pm_read_u16 hU16 hbrExts
                                                (off := posBv.toNat + 2) (by omega) (by omega)
                                                (by dsimp only [Arg.val]; exact hp2Bv) ?_
                                              obtain ⟨helZ, helLt⟩ :=
                                                bv64_zext16_pmU16_lt (msgBs.drop 7)
                                                  (posBv.toNat + 2)
                                              let el := cwReadU16Nat (msgBs.drop 7)
                                                (posBv.toNat + 2)
                                              by_cases hoob : posBv.toNat + 4 + el > extsLen
                                              · sym => fsteps_nogrp; all_goals tactic =>
                                                  first
                                                  | exact hretErrL (-50#32) copBv written mL
                                                      (Or.inr (Or.inr rfl)) hwrL hcopLe hmL
                                                  | (exfalso; simp only [hextsZ, helZ,
                                                      BitVec.toNat_add,
                                                      show (4 : BitVec 64).toNat = 4 from rfl]
                                                      at *; omega)
                                              sym =>
                                                fsteps_nogrp
                                                all_goals (try (tactic =>
                                                  (exfalso; simp only [hextsZ, helZ,
                                                    show (4 : BitVec 64).toNat = 4 from rfl]
                                                    at *; omega)))
                                                ftactic =>
                                                  refine FC.Head.head_wpRoInd_call rfl
                                                    (hPrior _ _ _ _ ?_)
                                                  dsimp only [pmHasPriorExtSpec, vals, Arg.val]
                                                  refine ⟨(msgBs.drop 7).take posBv.toNat,
                                                    List.length_take_of_le (by omega),
                                                    by omega,
                                                    bytesReadable_take posBv.toNat
                                                      (by omega) hbrExts, ?_⟩
                                                  by_cases hdup : hasPriorExtPure
                                                      ((msgBs.drop 7).take posBv.toNat)
                                                      posBv.toNat
                                                      (pmReadU16Bv ((msgBs.drop 7).getD
                                                        posBv.toNat 0) ((msgBs.drop 7).getD
                                                        (posBv.toNat + 1) 0)).toNat = true
                                                  · rw [hdup]; simp only [↓reduceIte]
                                                    sym => fsteps_nogrp; all_goals tactic =>
                                                      first
                                                      | exact hretErrL (-47#32) copBv
                                                          written mL (Or.inr (Or.inl rfl))
                                                          hwrL hcopLe hmL
                                                      | omega
                                                  rw [Bool.eq_false_iff.mpr hdup]
                                                  simp only [Bool.false_eq_true, ↓reduceIte]
                                                  -- Join after ext dispatch (`0x000d` / `0x002f`)
                                                  let posNext := posBv + (4 : BitVec 64) +
                                                    BitVec.setWidth 64 (pmReadU16Bv
                                                      ((msgBs.drop 7).getD (posBv.toNat + 2) 0)
                                                      ((msgBs.drop 7).getD
                                                        (posBv.toNat + 2 + 1) 0))
                                                  have hposNextTo : posNext.toNat =
                                                      posBv.toNat + 4 + el := by
                                                    dsimp only [posNext]
                                                    simp only [BitVec.toNat_add, helZ,
                                                      show (4 : BitVec 64).toNat = 4 from rfl]
                                                    omega
                                                  sym =>
                                                    fstep; fstep; fstep; fstep
                                                    ftactic =>
                                                      refine FC.Head.wpRoInd_join_group
                                                        (fun (xs : Tup Val [i8, i64]) m_in =>
                                                          ∃ wr' : List (BitVec 16),
                                                            wr'.length = xs.2.1.toNat ∧
                                                            xs.2.1.toNat ≤ maxAlgs.toNat ∧
                                                            (array (t := i16) outAlgsPtr wr' ⋆
                                                              region (outAlgsPtr +
                                                                BitVec.ofNat 64
                                                                  (xs.2.1.toNat * 2))
                                                                ((maxAlgs.toNat -
                                                                  xs.2.1.toNat) * 2) ⋆
                                                              cell64 outNumPtr 0#64 ⋆
                                                              Eq m_rem) m_in) ?_ ?_
                                                      · rintro _ ⟨s', c', ⟨⟩⟩ m_in
                                                          ⟨wr', hwrL', hcLe', hm_in⟩
                                                        have hJstep := hIH (posNext, s', c', ())
                                                          m_in
                                                          (by dsimp only; rw [hposNextTo]; omega)
                                                          ⟨(by rw [hposNextTo]; omega),
                                                            wr', hwrL', hcLe', hm_in⟩
                                                        clear hIH
                                                        sym => fsteps_nogrp
                                                      · intro Jc hJc
                                                        have hedOff : msgPtr + 7#64 +
                                                            posBv + (4 : BitVec 64) =
                                                            msgPtr + 7#64 +
                                                            BitVec.ofNat 64 (posBv.toNat + 4) := by
                                                          rw [BitVec.add_assoc]; congr 1
                                                        exact parse_cr_ext_dispatch_wp
                                                          hU16 (posOff := posBv.toNat)
                                                          (extsLen := extsLen)
                                                          hmaxAlgs2 hmax (by omega)
                                                          hedOff (by rw [helZ]; omega)
                                                          (by rw [helZ]; exact helLt)
                                                          hwrL hcopLe hm0_eq hRm hfrMsg
                                                          hbrExts hmL
                                                          (hretErrL (-50#32) copBv
                                                            written mL (Or.inr (Or.inr rfl))
                                                            hwrL hcopLe hmL)
                                                          (fun s' c' wr' m' h1 h2 h3 =>
                                                            hJc (s', c', ()) m' ⟨wr', h1, h2, h3⟩)
                                      · -- Outer loop done (`posBv.toNat = extsLen`)
                                        by_cases hseen0 : seenBv = 0#8
                                        · subst hseen0
                                          sym => fsteps_nogrp; all_goals tactic =>
                                            first
                                            | exact hretErrL (-50#32) copBv written mL
                                                (Or.inr (Or.inr rfl)) hwrL hcopLe hmL
                                            | (exfalso; simp only [hextsZ] at *; omega)
                                        · have hmL_full := sep_eq_rem_elim
                                            (by fperm hmL : (_ ⋆ Eq m_rem) mL) hRm
                                          clear hmL
                                          sym =>
                                            fsteps_nogrp
                                            all_goals tactic =>
                                              first
                                              | (rename_i mFin hmFin
                                                 refine hQ 1#32 copBv written mFin (Or.inl rfl)
                                                   hwrL hcopLe ?_
                                                 simp only [↓reduceIte]; fperm hmFin)
                                              | (exfalso; first
                                                | (exfalso; apply hseen0; bv_omega)
                                                | (simp only [hextsZ] at *; omega))

#assert_std3 bssl_tls13_parse_cert_request_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
