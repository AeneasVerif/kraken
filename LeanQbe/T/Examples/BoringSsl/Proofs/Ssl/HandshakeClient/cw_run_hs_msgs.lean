/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.WireHelpers
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.C0StepRules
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
# FrameCalc V2.9 Proof for `cw_run_hs_msgs` (`Proofs.Ssl.HandshakeClient.cw_run_hs_msgs`)

Proves `public theorem cw_run_hs_msgs_wp` against `Spec.Ssl.HandshakeClient.cwRunHsMsgsSpec ro`,
composing directly with `bsslTls13ClientStepSpec ro` (via `ClientDoHsOk ro Ψ`),
`bsslTls13SetWriteStateSpec ro` (via `MethodSetWriteOk ro Ψ`), and `bsslTls13FailEmitSpec ro`
for BOTH buffered reassembly mode (`hs_buf ≠ 0 ∧ hs_buf_cap > 0`) and direct mode, with ZERO
unconstrained bytes and exact RFC 8446 §5.1 flight-boundary enforcement (`-10`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "ro_nogrp" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group)); fstep))

/-! ## 1. Pure Arithmetic, Compaction, Monotonicity, & Sub-Call Helpers -/

private theorem bv32_zext64_4add_eq {v : BitVec 32} (hlt : 4 + v.toNat < 2 ^ 64) :
    4#64 + v.setWidth 64 = BitVec.ofNat 64 (4 + v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    bv_zext_toNat (by decide : 32 ≤ 64), Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
    Nat.mod_eq_of_lt hlt]

private theorem bv32_zext64_vpos_add4_eq {vPos : BitVec 64} {v : BitVec 32}
    (hlt : vPos.toNat + 4 + v.toNat < 2 ^ 64) :
    vPos + 4#64 + v.setWidth 64 = BitVec.ofNat 64 (vPos.toNat + 4 + v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    bv_zext_toNat (by decide : 32 ≤ 64), Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : vPos.toNat + 4 < 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem list_drop_set_of_lt {bs : List UInt8} {i rem : Nat} {b : UInt8} (h : i < rem) :
    (bs.set i b).drop rem = bs.drop rem := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2; simp only [List.getElem_drop, List.getElem_set]
  rw [ite_eq_right (by omega)]

private theorem wpRoInd_cw_read_u24_slice {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {basePtr : BitVec 64} {bs : List UInt8} {pos : Nat} {m : Mem 64}
    {a_p : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hRead24 : Γ.Has "cw_read_u24" (cwReadU24Spec ro))
    (hRd : BytesReadable ro m basePtr bs)
    (hFit : pos + 4 ≤ bs.length) (hMax : bs.length < 2 ^ 64)
    (ha : Arg.val a_p = basePtr + BitVec.ofNat 64 (pos + 1))
    (hk : ∀ v : BitVec 32,
      v.toNat = (decodeU24BE ((bs.drop (pos + 1)).take 3)).getD 0 →
      v.toNat < 16777216 → wpRoInd ro Γ Ψ Q X (k (v, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call "cw_read_u24" (as := [i64]) (bs := [i32]) (a_p, ()) k) m := by
  have hSlRd := bytesReadable_slice ro m basePtr bs (pos + 1) 3 (by omega) hMax hRd
  let b0 := ((bs.drop (pos + 1)).take 3).getD 0 0
  let b1 := ((bs.drop (pos + 1)).take 3).getD 1 0
  let b2 := ((bs.drop (pos + 1)).take 3).getD 2 0
  have hTakeEq : (bs.drop (pos + 1)).take 3 = [b0, b1, b2] := by
    have hL : ((bs.drop (pos + 1)).take 3).length = 3 :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    rcases h : (bs.drop (pos + 1)).take 3 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;>
      try (simp [h] at hL)
    simp [b0, b1, b2, h]
  rw [hTakeEq] at hSlRd
  refine FC.Head.head_wpRoInd_call (vs := (basePtr + BitVec.ofNat 64 (pos + 1), ()))
    (by simp [vals, ha]) (hRead24 _ m _ X ⟨b0, b1, b2, hSlRd, ?_⟩)
  refine hk (cwReadU24Bv b0 b1 b2) ?_ ?_
  · rw [hTakeEq, cwReadU24Bv_toNat]
  · rw [cwReadU24Bv_toNat]; dsimp only [decodeU24BE, Option.getD]
    have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; omega

private theorem wpRoInd_ap_fail_emit {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {hsPtr outPtr outLenPtr : BitVec 64} {alN : Int}
    {hs : SSL_HANDSHAKE} {R : Mem 64 → Prop} {m : Mem 64}
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hFe : SpecBind (bsslTls13FailEmitSpec ro)
      (hsPtr, BitVec.ofInt 32 alN, outPtr, outLenPtr,
        if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8, ()) m Q X) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i32]])
        (fun _ => .cons (fun p =>
          .let_ (op1 (.trunc 32 8) (Arg.var p.1)) fun p1 =>
            .call "bssl_tls13_fail_emit" (as := [i64, i32, i64, i64, i8]) (bs := [i32])
              (Arg.var hsPtr, Arg.imm alN, Arg.var outPtr, Arg.var outLenPtr, Arg.var p1.1,
                PUnit.unit) fun r => .ret (Arg.var r.1, PUnit.unit)) .nil)
        fun Js =>
          .let_ (op2 (.add i64) (Arg.var hsPtr) (Arg.imm 920)) fun p1 =>
            .load i64 (Arg.var p1.1) fun ld =>
              .let_ (op2 (.cmp .eq i64 .bool (by decide)) (Arg.var ld) (Arg.imm 0)) fun p2 =>
                .jnz (Arg.var p2.1) (.jump Js.1 (Arg.imm 1, PUnit.unit))
                  (.jump Js.1 (Arg.imm 0, PUnit.unit))) m := by
  refine wpRoInd_join (ts := [i32])
    (fun (vAp, ()) m_ => vAp = (if hs.write_aead.ctx.aead = 0#64 then 1#32 else 0#32) ∧ m_ = m)
    (fun _ _ => by
      by_cases hwa : hs.write_aead.ctx.aead = 0#64 <;>
        (sym => fsteps; tactic => exact ⟨by simp [hwa], rfl⟩)) ?_
  rintro ⟨_, ⟨⟩⟩ m' ⟨rfl, rfl⟩
  have hApEq : (if hs.write_aead.ctx.aead = 0#64 then 1#32 else 0#32).setWidth 8 =
      if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8 := by split <;> rfl
  sym => fsteps; ftactic =>
  refine FC.Head.head_wpRoInd_call
    (vs := (hsPtr, BitVec.ofInt 32 alN, outPtr, outLenPtr,
      if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8, ()))
    (by simp [vals, Arg.val, hApEq]; rfl)
    (hFailEmit _ m' _ X (hFe _ (fun _ _ _ => by sym => fsteps)))

private theorem wpRoInd_flight_reject {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {hsPtr outPtr outLenPtr : BitVec 64} {prevSt : BitVec 32}
    {m : Mem 64}
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hSetWr : MethodSetWriteOk ro Ψ)
    (hRej : cwRunHsFlightRejectSpec ro hsPtr outPtr outLenPtr prevSt m Q X) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[]])
        (fun _ => .cons (fun _ =>
          .group (sig := [[i32]])
            (fun _ => .cons (fun p =>
              .let_ (op1 (.trunc 32 8) (Arg.var p.1)) fun p1 =>
                .call "bssl_tls13_fail_emit" (as := [i64, i32, i64, i64, i8]) (bs := [i32])
                  (Arg.var hsPtr, Arg.imm 10, Arg.var outPtr, Arg.var outLenPtr, Arg.var p1.1,
                    PUnit.unit) fun r => .ret (Arg.var r.1, PUnit.unit)) .nil)
            fun Js =>
              .let_ (op2 (.add i64) (Arg.var hsPtr) (Arg.imm 920)) fun p1 =>
                .load i64 (Arg.var p1.1) fun ld =>
                  .let_ (op2 (.cmp .eq i64 .bool (by decide)) (Arg.var ld) (Arg.imm 0)) fun p2 =>
                    .jnz (Arg.var p2.1) (.jump Js.1 (Arg.imm 1, PUnit.unit))
                      (.jump Js.1 (Arg.imm 0, PUnit.unit))) .nil)
        fun Js =>
          .let_ (op2 (.cmp .eq i32 .bool (by decide)) (Arg.var prevSt) (Arg.imm 7)) fun p =>
            .jnz (Arg.var p.1)
              (.let_ (op2 (.add i64) (Arg.var hsPtr) (Arg.imm 32)) fun p1 =>
                .load i64 (Arg.var p1.1) fun ld1 =>
                  .let_ (op2 (.add i64) (Arg.var ld1) (Arg.imm 24)) fun p2 =>
                    .load i64 (Arg.var p2.1) fun fn =>
                      .let_ (op2 (.add i64) (Arg.var hsPtr) (Arg.imm 1608)) fun p3 =>
                        .let_ (op1 (.sext 32 64) (Arg.imm 0)) fun p3b =>
                          .let_ (op2 (.add i64) (Arg.var p3.1) (Arg.var p3b.1)) fun p3c =>
                            .let_ (op2 (.add i64) (Arg.var hsPtr) (Arg.imm 14)) fun p4 =>
                              .load i8 (Arg.var p4.1) fun ld2 =>
                                .let_ (op1 (.zext 8 64) (Arg.var ld2)) fun p5 =>
                                  .callInd (Arg.var fn) (as := [i64, i64, i64]) (bs := [i32])
                                    (Arg.var hsPtr, Arg.var p3c.1, Arg.var p5.1, PUnit.unit)
                                    fun _ => .jump Js.1 PUnit.unit)
              (.jump Js.1 PUnit.unit)) m := by
  dsimp only [cwRunHsFlightRejectSpec] at hRej
  refine wpRoInd_join (ts := [])
    (fun () mA => ∃ (hsA : SSL_HANDSHAKE) (RA : Mem 64 → Prop), (Eq (hsA.At hsPtr) ⋆ RA) mA ∧
      SpecBind (bsslTls13FailEmitSpec ro)
        (hsPtr, 10#32, outPtr, outLenPtr,
          if hsA.write_aead.ctx.aead = 0#64 then 1#8 else 0#8, ()) mA Q X) ?_ ?_
  · intro J hJ
    by_cases h7 : prevSt = 7#32
    · rw [ite_eq_left h7] at hRej
      rcases hRej with ⟨hs, R, hDisj, ⟨meth, R_ro, _, hMethMem⟩, hm, hSw⟩
      subst h7
      sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_callInd rfl
        (vs := (hsPtr, hsPtr + 1608#64, hs.hash_len.setWidth 64, ()))
        (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
        (hSetWr hs.method meth R_ro hMethMem _ m _ X ?_)
      exact hSw _ (fun _ m1 h1 => by sym => fsteps; tactic => exact h1)
    · rw [ite_eq_right h7] at hRej
      sym => fsteps; tactic => exact hRej
  · rintro ⟨⟩ mA ⟨hsA, RA, hmA, hFe⟩
    exact wpRoInd_ap_fail_emit (alN := 10) hFailEmit hmA hFe

/-! ## 2. Buffered Compaction Exit & Buffered Loop Proofs -/

private theorem cw_run_hs_buf_exit_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {hsPtr outLenPtr vPos vFin : BitVec 64} {mEx : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEx : cwRunHsBufExitSpec hsPtr outLenPtr vPos.toNat vFin mEx Q) :
    wpRoInd ro Γ Ψ Q X
      (.let_ (op2 (.add i64) (Arg.var hsPtr) (Arg.imm 2704)) fun p1 =>
        .load i64 (Arg.var p1.1) fun ld =>
          .let_ (op2 (.sub i64) (Arg.var ld) (Arg.var vPos)) fun p2 =>
            .group (sig := [[]]) (fun _ => .cons (fun _ =>
              .let_ (op2 (.add i64) (Arg.var hsPtr) (Arg.imm 2704)) fun p4 =>
                .store (t := i64) (Arg.var p2.1) (Arg.var p4.1)
                  (.group (sig := [[i32]]) (fun _ => .cons (fun p5 =>
                    .let_ (op2 (.add i64) (Arg.var hsPtr) (Arg.imm 2453)) fun p6 =>
                      .let_ (op1 (.trunc 32 8) (Arg.var p5.1)) fun p7 =>
                        .store (t := i8) (Arg.var p7.1) (Arg.var p6.1)
                          (.store (t := i64) (Arg.var vFin) (Arg.var outLenPtr)
                            (.ret (Arg.imm 1, PUnit.unit)))) .nil)
                    fun Js =>
                      .let_ (op2 (.cmp .ugt i64 .bool (by decide)) (Arg.var p2.1) (Arg.imm 0))
                        fun p =>
                        .jnz (Arg.var p.1) (.jump Js.1 (Arg.imm 1, PUnit.unit))
                          (.jump Js.1 (Arg.imm 0, PUnit.unit))))
              .nil)
            fun Js =>
              .let_ (op2 (.cmp .ugt i64 .bool (by decide)) (Arg.var p2.1) (Arg.imm 0)) fun p3 =>
                .jnz (Arg.var p3.1)
                  (.let_ (op2 (.cmp .ugt i64 .bool (by decide)) (Arg.var vPos) (Arg.imm 0))
                    fun p4 =>
                    .jnz (Arg.var p4.1)
                      (.group (sig := [[i64]])
                        (fun Js1 => .cons (fun p5 =>
                          .let_ (op2 (.cmp .ult i64 .bool (by decide)) (Arg.var p5.1)
                            (Arg.var p2.1)) fun p6 =>
                            .jnz (Arg.var p6.1)
                              (.let_ (op2 (.add i64) (Arg.var hsPtr) (Arg.imm 2696)) fun p7 =>
                                .load i64 (Arg.var p7.1) fun ld1 =>
                                  .let_ (op2 (.add i64) (Arg.var ld1) (Arg.var p5.1)) fun p8 =>
                                    .let_ (op2 (.add i64) (Arg.var hsPtr) (Arg.imm 2696)) fun p9 =>
                                      .load i64 (Arg.var p9.1) fun ld2 =>
                                        .let_ (op2 (.add i64) (Arg.var vPos) (Arg.var p5.1))
                                          fun p10 =>
                                          .let_ (op2 (.add i64) (Arg.var ld2) (Arg.var p10.1))
                                            fun p11 =>
                                            .load i8 (Arg.var p11.1) fun ld3 =>
                                              .store (t := i8) (Arg.var ld3) (Arg.var p8.1)
                                                (.let_ (op2 (.add i64) (Arg.var p5.1) (Arg.imm 1))
                                                  fun p12 => .jump Js1.1 (Arg.var p12.1,
                                                    PUnit.unit)))
                              (.jump Js.1 PUnit.unit)) .nil)
                        fun Js1 => .jump Js1.1 (Arg.imm 0, PUnit.unit))
                      (.jump Js.1 PUnit.unit))
                  (.jump Js.1 PUnit.unit)) mEx := by
  rcases hEx with ⟨hs, bufBs, R, hBufNN, hCapNN, hBufL, hLenLe, hPosLe, hCapMax, hm, hQ⟩
  let pos := vPos.toNat
  let rem := hs.hs_buf_len.toNat - pos
  let bufBs' := if 0 < rem ∧ 0 < pos then (bufBs.drop pos).take rem ++ bufBs.drop rem else bufBs
  have hSubEq : hs.hs_buf_len - vPos = BitVec.ofNat 64 rem := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hPosLe), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [])
    (fun () mC => (Eq (hs.At hsPtr) ⋆ Eq (bufBs'.At hs.hs_buf) ⋆ region outLenPtr 8 ⋆ R) mC) ?_ ?_
  · intro Jc hJc
    by_cases hRemPos : 0 < rem
    · have hRemBvPos : 0#64 < hs.hs_buf_len - vPos := by
        rw [hSubEq]; exact bv64_ofNat_pos hRemPos (by omega)
      by_cases hPosPos : 0 < pos
      · have hPosBvPos : 0#64 < vPos := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; exact hPosPos
        sym => ro_nogrp; ftactic =>
        refine wpRoInd_loop_inv_idx (ts := [i64]) (fun k (vI, ()) mI =>
          ∃ i : Nat, i ≤ rem ∧ k = rem - i ∧ vI = BitVec.ofNat 64 i ∧
            ∃ bCur : List UInt8, bCur.length = hs.hs_buf_cap.toNat ∧
              bCur.take i = (bufBs.drop pos).take i ∧
              bCur.drop (pos + i) = bufBs.drop (pos + i) ∧
              bCur.drop rem = bufBs.drop rem ∧
              (Eq (hs.At hsPtr) ⋆ Eq (bCur.At hs.hs_buf) ⋆ region outLenPtr 8 ⋆ R) mI) ?_ ?_
        · intro J2 hJ2; sym => fsteps; tactic =>
            exact hJ2 rem (0#64, ()) mEx
              ⟨0, Nat.zero_le _, by simp, rfl, bufBs, hBufL, by simp, by simp, rfl, hm⟩
        · rintro J2 k ⟨vI, ⟨⟩⟩ mI ⟨i, hiLe, hkEq, rfl, bCur, hbL, hbPre, hbSuf, hbRem, hmI⟩ ih2
          by_cases hiLt : i < rem
          · have hILtBv : BitVec.ofNat 64 i < hs.hs_buf_len - vPos := by
              rw [hSubEq, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hiLt
            have hPosINat : (vPos + BitVec.ofNat 64 i).toNat = pos + i := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            have hStep := compact_step_list (bs0 := bufBs) (bs := bCur) (pos := pos) (rem := rem)
              (i := i) (by rw [hbL, hBufL]) (by omega) hiLt hbPre hbSuf
            sym => fsteps; tactic =>
              rename_i ld mI2 pk hPk hPkL hmI2
              let bNext := bCur.set i (bCur.getD (pos + i) 0)
              have hPkEq : pk = bNext := by
                rw [hPk]; dsimp only [ld, bNext]
                rw [hPosINat]
                have hDrop1 : (bCur.drop (pos + i)).take 1 = [bCur.getD (pos + i) 0] := by
                  have hlt : pos + i < bCur.length := by omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
                    List.drop_eq_getElem_cons hlt]; rfl
                have hB_eq : UInt8.ofNat (bCur.getD (pos + i) 0).toBitVec.toNat =
                    bCur.getD (pos + i) 0 := by simp
                have hLdB : BitVec.ofInt 8 (Int.ofBytes ((bCur.drop (pos + i)).take 1)) =
                    (bCur.getD (pos + i) 0).toBitVec := by
                  rw [hDrop1, ← hB_eq, ← toBytes_1_bv8, BitVec.ofInt_ofBytes_toBytes 8 1 rfl, hB_eq]
                rw [hLdB, toBytes_1_bv8, hB_eq]
                have hiLtB : i < bCur.length := by omega
                apply List.ext_getElem (by simp [List.length_take, List.length_drop]; omega)
                intro j hj1 hj2
                simp only [List.getElem_set]
                by_cases hji : j < i
                · rw [List.getElem_append_left (by simp [List.length_take]; omega),
                    List.getElem_append_left (by simp [List.length_take]; omega),
                    List.getElem_take, ite_eq_right (by omega)]
                · by_cases hje : j = i
                  · subst hje
                    rw [List.getElem_append_left (by simp [List.length_take]; omega),
                      List.getElem_append_right (by simp [List.length_take]; omega)]
                    simp [List.length_take_of_le (by omega : j ≤ bCur.length)]
                  · rw [List.getElem_append_right (by simp [List.length_take]; omega),
                      List.getElem_drop, ite_eq_right (by omega)]
                    congr 1; simp [List.length_take]; omega
              rw [hPkEq] at hmI2
              have hI1 : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) :=
                bv64_ofNat_add_eq (a := i) (b := 1) (by omega)
              rw [hI1]
              exact ih2 (rem - (i + 1)) (BitVec.ofNat 64 (i + 1), ()) mI2 (by omega)
                ⟨i + 1, by omega, rfl, rfl, bNext, hStep.1.trans hBufL, hStep.2.2.1,
                  hStep.2.2.2 hPosPos, (list_drop_set_of_lt hiLt).trans hbRem, by fperm hmI2⟩
          · have hiEq : i = rem := by omega
            subst hiEq
            have hNotLt : ¬ (BitVec.ofNat 64 rem < hs.hs_buf_len - vPos) := by
              rw [hSubEq, BitVec.lt_def]; omega
            have hBFin : bCur = bufBs' := by
              dsimp only [bufBs']; rw [ite_eq_left ⟨hRemPos, hPosPos⟩, ← hbPre, ← hbRem,
                List.take_append_drop]
            sym => fsteps; tactic => rw [← hBFin]; exact hmI
      · have hPos0 : vPos = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
        have hEqB : bufBs' = bufBs := ite_eq_right (fun h => hPosPos h.2)
        sym => fsteps; tactic => rw [hEqB]; exact hm
    · have hRem0 : rem = 0 := by omega
      have hSub0 : hs.hs_buf_len - vPos = 0#64 := by rw [hSubEq, hRem0]
      have hEqB : bufBs' = bufBs := ite_eq_right (fun h => hRemPos h.1)
      sym => fsteps; tactic => rw [hEqB]; exact hm
  · rintro ⟨⟩ mC hmC
    have hUnpEq : (if 0 < rem then 1#32 else 0#32).setWidth 8 =
        if 0 < rem then 1#8 else 0#8 := by split <;> rfl
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i32])
      (fun (vUnp, ()) mU => vUnp = (if 0 < rem then 1#32 else 0#32) ∧
        (Eq ((hs.set_hs_buf_len (BitVec.ofNat 64 rem)).At hsPtr) ⋆
          Eq (bufBs'.At hs.hs_buf) ⋆ region outLenPtr 8 ⋆ R) mU)
      (fun _ _ => by
        by_cases hRemPos : 0 < rem
        · have : 0#64 < hs.hs_buf_len - vPos := by
            rw [hSubEq]; exact bv64_ofNat_pos hRemPos (by omega)
          sym => fsteps; tactic =>
            refine ⟨by simp [hRemPos], ?_⟩; rw [hSubEq] at *; framecalc
        · have : hs.hs_buf_len - vPos = 0#64 := by rw [hSubEq, show rem = 0 by omega]
          sym => fsteps; tactic =>
            refine ⟨by simp [hRemPos], ?_⟩; rw [hSubEq] at *; framecalc) ?_
    rintro ⟨_, ⟨⟩⟩ mU ⟨rfl, hmU⟩
    sym => fsteps; tactic => rw [hUnpEq] at *; framecalc

/-! ## 3. Buffered & Direct Mode Sub-Proofs -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem cw_run_hs_msgs_buf_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hRead24 : Γ.Has "cw_read_u24" (cwReadU24Spec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hIsFb : Γ.Has "cw_is_flight_boundary" cwIsFlightBoundarySpec)
    (hDoHs : ClientDoHsOk ro Ψ) (hSetWr : MethodSetWriteOk ro Ψ)
    {hsPtr hsBytesPtr hsLen outPtr outLenPtr : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {hs : SSL_HANDSHAKE} {hsBufBs hsBs : List UInt8}
    {R : Mem 64 → Prop} {fuel : Nat}
    (hBufNN : hs.hs_buf ≠ 0#64) (hCapNN : hs.hs_buf_cap ≠ 0#64)
    (hLenLe : hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat)
    (hCapMax : hs.hs_buf_cap.toNat + 16777220 < 2 ^ 64)
    (hNotOvf : ¬ (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < hsLen.toNat))
    (hBufL : hsBufBs.length = hs.hs_buf_cap.toNat) (hHsL : hsBs.length = hsLen.toNat)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (hsBufBs.At hs.hs_buf) ⋆ R) m)
    (hRd : hsLen ≠ 0#64 → BytesReadableDisj ro R m hsBytesPtr hsBs)
    (hLoop : ∀ m1,
      (Eq ((if hsLen = 0#64 then hs else hs.set_hs_buf_len (hs.hs_buf_len + hsLen)).At hsPtr) ⋆
        Eq ((if hsLen = 0#64 then hsBufBs
             else hsBufBs.take hs.hs_buf_len.toNat ++ hsBs ++
               hsBufBs.drop (hs.hs_buf_len.toNat + hsLen.toNat)).At hs.hs_buf) ⋆ R) m1 →
      cwRunHsBufLoopSpec ro fuel hsPtr outPtr outLenPtr 0 0#64 m1 Q X) :
    Func.wpRoInd ro Γ Ψ cw_run_hs_msgs_body
      (hsPtr, hsBytesPtr, hsLen, outPtr, outLenPtr, ()) m Q X := by
  have hCapPos : 0#64 < hs.hs_buf_cap := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat]
    have : hs.hs_buf_cap.toNat ≠ 0 := fun h => hCapNN (BitVec.eq_of_toNat_eq h); omega
  have hNotOvfBv : ¬ (hs.hs_buf_cap - hs.hs_buf_len < hsLen) := by
    rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hLenLe)]; omega
  unfold Func.wpRoInd cw_run_hs_msgs_body
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [])
    (fun () m1 => cwRunHsBufLoopSpec ro fuel hsPtr outPtr outLenPtr 0 0#64 m1 Q X)
    (fun J hJ => by
      by_cases hL0 : hsLen = 0#64
      · subst hL0; sym => fsteps; tactic => exact hLoop m (by simpa using hm)
      · have hLPos : 0#64 < hsLen := by
          rw [BitVec.lt_def, BitVec.toNat_ofNat]
          have : hsLen.toNat ≠ 0 := fun h => hL0 (BitVec.eq_of_toNat_eq h); omega
        sym => fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64]) (bs := [])
          (vs := (hs.hs_buf + hs.hs_buf_len, hsBytesPtr, hsLen, ())) ?_ ?_
        · simp [vals, Arg.val]
        have hFoc := sep_slice_focus hs.hs_buf hsBufBs hs.hs_buf_cap.toNat hs.hs_buf_len.toNat
          hsLen.toNat (Eq (hs.At hsPtr) ⋆ R) m hBufL (by omega) (by omega) (by fperm hm)
        have hOffEq : BitVec.ofNat 64 hs.hs_buf_len.toNat = hs.hs_buf_len := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hOffEq] at hFoc
        have hReg : (region (hs.hs_buf + hs.hs_buf_len) hsLen.toNat ⋆
            (Eq ((hsBufBs.drop (hs.hs_buf_len.toNat + hsLen.toNat)).At
              (hs.hs_buf + hs.hs_buf_len + BitVec.ofNat 64 hsLen.toNat)) ⋆
              Eq ((hsBufBs.take hs.hs_buf_len.toNat).At hs.hs_buf) ⋆
              Eq (hs.At hsPtr) ⋆ R)) m :=
          sep_mono (P := Eq (((hsBufBs.drop hs.hs_buf_len.toNat).take hsLen.toNat).At
              (hs.hs_buf + hs.hs_buf_len)))
            (P' := region (hs.hs_buf + hs.hs_buf_len) hsLen.toNat)
            (fun _ hx => ⟨_, List.length_take_of_le (by rw [List.length_drop]; omega), hx.symm⟩)
            (by fperm hFoc)
        have hSrcRd := bytesReadableDisj_frame_l ro
          (Eq ((hsBufBs.drop (hs.hs_buf_len.toNat + hsLen.toNat)).At
            (hs.hs_buf + hs.hs_buf_len + BitVec.ofNat 64 hsLen.toNat)) ⋆
            Eq ((hsBufBs.take hs.hs_buf_len.toNat).At hs.hs_buf) ⋆ Eq (hs.At hsPtr)) R m
          hsBytesPtr hsBs (hRd hL0)
        refine hMemcpy _ m _ X (Or.inr (Or.inr ⟨hsBs, _, hHsL, hReg,
          bytesReadableDisj_to_memcpy ro _ m hsBytesPtr hsBs hSrcRd, fun mM hmM => ?_⟩))
        have hmMUnf := slice_unfocus hs.hs_buf hsBufBs hsBs hs.hs_buf_cap.toNat
          hs.hs_buf_len.toNat hsLen.toNat (Eq (hs.At hsPtr) ⋆ R) mM hBufL hHsL (by omega)
          (by omega) (by rw [hOffEq]; fperm hmM)
        clear hmM
        sym => fsteps; tactic =>
          refine hLoop _ ?_; rw [ite_eq_right hL0, ite_eq_right hL0]; framecalc) ?_
  rintro ⟨⟩ m1 hm1; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64, i64])
    (fun (vPos, vFin, ()) mEx => cwRunHsBufExitSpec hsPtr outLenPtr vPos.toNat vFin mEx Q) ?_
    (fun ⟨vPos, vFin, ⟨⟩⟩ mEx hEx => cw_run_hs_buf_exit_wp hEx)
  intro JEx hJEx
  refine wpRoInd_loop_inv_idx (ts := [i64, i64]) (fun n (vPos, vFin, ()) ml =>
    cwRunHsBufLoopSpec ro n hsPtr outPtr outLenPtr vPos.toNat vFin ml Q X)
    (fun J hJ => by sym => fsteps; tactic => exact hJ fuel (0#64, 0#64, ()) m1 hm1) ?_
  rintro J n ⟨vPos, vFin, ⟨⟩⟩ ml hSt ih
  cases n with
  | zero =>
    rcases hSt with ⟨hsC, R0, hmC, hLt4, hPos4Max, hEx⟩
    have hGt4 : hsC.hs_buf_len < vPos + 4#64 := by
      rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mod_eq_of_lt hPos4Max]; exact hLt4
    sym => fsteps; tactic => exact hEx
  | succ fuel' =>
    rcases hSt with ⟨hsC, bufC, RC, _, _, hBufCL, hLenLeC, hPosLeC, hCapMaxC, hmC, hBody⟩
    have hPos4Nat : (vPos + 4#64).toNat = vPos.toNat + 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    by_cases hLt4 : hsC.hs_buf_len.toNat < vPos.toNat + 4
    · rw [ite_eq_left hLt4] at hBody
      have hGt4 : hsC.hs_buf_len < vPos + 4#64 := by rw [BitVec.lt_def, hPos4Nat]; exact hLt4
      sym => fsteps; tactic => exact hBody
    · rw [ite_eq_right hLt4] at hBody
      have hLe4 : vPos + 4#64 ≤ hsC.hs_buf_len := by rw [BitVec.le_def, hPos4Nat]; omega
      sym => ro_nogrp; ftactic =>
      refine wpRoInd_cw_read_u24_slice (basePtr := hsC.hs_buf) (bs := bufC) (pos := vPos.toNat)
        hRead24 (Or.inl ⟨_, by fperm hmC⟩) (by omega) (by omega)
        (by simp only [Arg.val, BitVec.add_assoc]
            rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
              show vPos = BitVec.ofNat 64 vPos.toNat from by apply BitVec.eq_of_toNat_eq; simp,
              bv64_ofNat_add_eq (a := vPos.toNat) (b := 1) (by omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : vPos.toNat < 2 ^ 64)])
        fun vMl hMlNat hMlLt => ?_
      have h4MlBv := bv32_zext64_4add_eq (v := vMl) (by omega)
      have hPos4MlBv := bv32_zext64_vpos_add4_eq (vPos := vPos) (v := vMl) (by omega)
      rw [← hMlNat] at hBody
      by_cases hOverCap : hsC.hs_buf_cap.toNat < 4 + vMl.toNat
      · rw [ite_eq_left hOverCap] at hBody
        have hGtCap : hsC.hs_buf_cap < 4#64 + vMl.setWidth 64 := by
          rw [h4MlBv, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact hOverCap
        sym => ro_nogrp; ftactic =>
        rename_i mZ hmZ
        have hmZ' : (Eq ((hsC.set_hs_buf_len 0#64).At hsPtr) ⋆ Eq (bufC.At hsC.hs_buf) ⋆
            region outLenPtr 8 ⋆ RC) mZ := by framecalc
        exact wpRoInd_ap_fail_emit (alN := 47) hFailEmit (hs := hsC.set_hs_buf_len 0#64)
          (by fperm hmZ') (hBody mZ hmZ')
      · rw [ite_eq_right hOverCap] at hBody
        have hNotOverCap : ¬ (hsC.hs_buf_cap < 4#64 + vMl.setWidth 64) := by
          rw [h4MlBv, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hOverLen : hsC.hs_buf_len.toNat < vPos.toNat + 4 + vMl.toNat
        · rw [ite_eq_left hOverLen] at hBody
          have hGtLen : hsC.hs_buf_len < vPos + 4#64 + vMl.setWidth 64 := by
            rw [hPos4MlBv, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact hOverLen
          sym => fsteps; tactic => exact hBody
        · rw [ite_eq_right hOverLen] at hBody
          have hNotOverLen : ¬ (hsC.hs_buf_len < vPos + 4#64 + vMl.setWidth 64) := by
            rw [hPos4MlBv, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          rcases hBody with ⟨hDisjC, ⟨meth, R_ro, _, hMethMem⟩, hStep⟩
          sym => fsteps; ftactic =>
          rename_i m0 hm0 _
          have hm0' : (Eq (hsC.At hsPtr) ⋆ Eq (bufC.At hsC.hs_buf) ⋆
              cell64 outLenPtr 0#64 ⋆ RC) m0 := by framecalc
          have hPosEq : BitVec.ofNat 64 vPos.toNat = vPos := by apply BitVec.eq_of_toNat_eq; simp
          refine FC.Head.head_wpRoInd_callInd rfl
            (vs := (hsPtr, hsC.hs_buf + vPos, BitVec.ofNat 64 (4 + vMl.toNat),
              outPtr, outLenPtr, ()))
            (by simp [vals, Arg.val, h4MlBv])
            (hDoHs hsC.method meth R_ro hMethMem _ m0 _ X ?_)
          have hSt := hStep m0 hm0'; rw [hPosEq] at hSt; refine hSt _ ?_
          rintro ⟨rc, ⟨⟩⟩ m1 ⟨hs1, R1, hm1, hAfter⟩
          by_cases hRc1 : rc = 1#32
          · subst hRc1; rw [ite_eq_right (by decide)] at hAfter
            rcases hAfter with ⟨stepOutLen, R1', hm1', hFbBody⟩
            clear hm1
            sym => ro_nogrp; ftactic =>
            refine wpRoInd_join (ts := [i64])
              (fun (vF, ()) m_ => vF = (if stepOutLen ≠ 0#64 then stepOutLen else vFin) ∧ m1 = m_)
              (fun _ _ => by
                by_cases h0 : stepOutLen = 0#64
                · subst h0; sym => fsteps; tactic => exact ⟨by simp, rfl⟩
                · have : 0#64 < stepOutLen := by
                    rw [BitVec.lt_def, BitVec.toNat_ofNat]
                    have : stepOutLen.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h); omega
                  sym => fsteps; tactic => exact ⟨by simp [h0], rfl⟩) ?_
            rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            sym => fsteps; ftactic =>
            refine FC.Head.head_wpRoInd_call (as := [i32, i32]) (bs := [i8])
              (vs := (hsC.state, hs1.state, ())) ?_ ?_
            · simp [vals, Arg.val]
            refine hIsFb _ m1 _ X ?_
            dsimp only [cwIsFlightBoundarySpec]
            by_cases hFbAndLt : isFlightBoundary hsC.state hs1.state = true ∧
                vPos.toNat + 4 + vMl.toNat < hs1.hs_buf_len.toNat
            · rw [ite_eq_left hFbAndLt] at hFbBody
              have hFbBv : (if isFlightBoundary hsC.state hs1.state then 1#8 else 0#8) = 1#8 :=
                ite_eq_left hFbAndLt.1
              have hLtBv : vPos + 4#64 + vMl.setWidth 64 < hs1.hs_buf_len := by
                rw [hPos4MlBv, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                exact hFbAndLt.2
              sym => ro_nogrp; ftactic =>
              rename_i m2 hm2
              have hm2' : (Eq (((hs1.set_hs_buf_len 0#64).set_hs_has_unprocessed 1#8).At hsPtr) ⋆
                  cell64 outLenPtr stepOutLen ⋆ R1') m2 := by framecalc
              exact wpRoInd_flight_reject hFailEmit hSetWr (hFbBody m2 hm2')
            · rw [ite_eq_right hFbAndLt] at hFbBody
              have hNextNat : (BitVec.ofNat 64 (vPos.toNat + 4 + vMl.toNat)).toNat =
                  vPos.toNat + 4 + vMl.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              by_cases hFb : isFlightBoundary hsC.state hs1.state = true
              · have hFbBv : (if isFlightBoundary hsC.state hs1.state then 1#8 else 0#8) = 1#8 :=
                  ite_eq_left hFb
                have hNotLt : ¬ (vPos + 4#64 + vMl.setWidth 64 < hs1.hs_buf_len) := by
                  rw [hPos4MlBv, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have : ¬ (vPos.toNat + 4 + vMl.toNat < hs1.hs_buf_len.toNat) :=
                    fun h => hFbAndLt ⟨hFb, h⟩
                  omega
                sym => fsteps; tactic =>
                  rw [show vPos + 4 + vMl.setWidth 64 =
                    BitVec.ofNat 64 (vPos.toNat + 4 + vMl.toNat) from hPos4MlBv]
                  exact ih fuel' (BitVec.ofNat 64 (vPos.toNat + 4 + vMl.toNat), _, ()) m1
                    (Nat.lt_succ_self _) (by dsimp only; rw [hNextNat]; exact hFbBody)
              · have hFb0 : (if isFlightBoundary hsC.state hs1.state then 1#8 else 0#8) = 0#8 :=
                  ite_eq_right hFb
                sym => fsteps; tactic =>
                  rw [show vPos + 4 + vMl.setWidth 64 =
                    BitVec.ofNat 64 (vPos.toNat + 4 + vMl.toNat) from hPos4MlBv]
                  exact ih fuel' (BitVec.ofNat 64 (vPos.toNat + 4 + vMl.toNat), _, ()) m1
                    (Nat.lt_succ_self _) (by dsimp only; rw [hNextNat]; exact hFbBody)
          · rw [ite_eq_left hRc1] at hAfter
            sym => fsteps; tactic => framecalc

set_option maxRecDepth 4096 in
private theorem cw_run_hs_msgs_dir_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hRead24 : Γ.Has "cw_read_u24" (cwReadU24Spec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hIsFb : Γ.Has "cw_is_flight_boundary" cwIsFlightBoundarySpec)
    (hDoHs : ClientDoHsOk ro Ψ) (hSetWr : MethodSetWriteOk ro Ψ)
    {hsPtr hsBytesPtr hsLen outPtr outLenPtr : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {hs : SSL_HANDSHAKE} {R0 : Mem 64 → Prop}
    {hsBs : List UInt8} {fuel : Nat}
    (hBufOff : ¬ (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64))
    (hm0 : (Eq (hs.At hsPtr) ⋆ R0) m) (hHsL : hsBs.length = hsLen.toNat)
    (hLoop : cwRunHsDirLoopSpec ro fuel hsPtr hsBytesPtr hsBs outPtr outLenPtr 0 0#64 m Q X) :
    Func.wpRoInd ro Γ Ψ cw_run_hs_msgs_body
      (hsPtr, hsBytesPtr, hsLen, outPtr, outLenPtr, ()) m Q X := by
  unfold Func.wpRoInd cw_run_hs_msgs_body
  refine wpRoInd_join (ts := []) (fun () m_ => m_ = m)
    (fun _ _ => by
      by_cases hb0 : hs.hs_buf = 0#64
      · sym => fsteps; tactic => rfl
      · have hc0 : hs.hs_buf_cap = 0#64 := Classical.byContradiction fun h => hBufOff ⟨hb0, h⟩
        sym => fsteps; tactic => rfl) ?_
  rintro ⟨⟩ m' rfl; sym => ro_nogrp; ftactic =>
  refine wpRoInd_loop_inv_idx (ts := [i64, i64]) (fun n (vPos, vFin, ()) ml =>
    cwRunHsDirLoopSpec ro n hsPtr hsBytesPtr hsBs outPtr outLenPtr vPos.toNat vFin ml Q X)
    (fun J hJ => by sym => fsteps; tactic => exact hJ fuel (0#64, 0#64, ()) m' hLoop) ?_
  rintro J n ⟨vPos, vFin, ⟨⟩⟩ ml hSt ih
  cases n with
  | zero =>
    rcases hSt with ⟨hGe, _, R, hmR, hQ⟩
    have hNotLt : ¬ (vPos < hsLen) := by rw [BitVec.lt_def]; omega
    sym => fsteps; tactic => framecalc
  | succ fuel' =>
    rcases hSt with ⟨hLenMax, hPosLe, hBody⟩
    by_cases hGe : hsBs.length ≤ vPos.toNat
    · rw [ite_eq_left hGe] at hBody
      rcases hBody with ⟨R, hmR, hQ⟩
      have hNotLt : ¬ (vPos < hsLen) := by rw [BitVec.lt_def]; omega
      sym => fsteps; tactic => framecalc
    · rw [ite_eq_right hGe] at hBody
      have hLt : vPos < hsLen := by rw [BitVec.lt_def]; omega
      rcases hBody with ⟨hsC, RC, hmC, hBody⟩
      have hPos4Nat : (vPos + 4#64).toNat = vPos.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      by_cases hLt4 : hsBs.length < vPos.toNat + 4
      · rw [ite_eq_left hLt4] at hBody
        have hGt4 : hsLen < vPos + 4#64 := by rw [BitVec.lt_def, hPos4Nat]; omega
        sym => ro_nogrp; ftactic =>
        exact wpRoInd_ap_fail_emit (alN := 50) hFailEmit (hs := hsC) (by fperm hmC) hBody
      · rw [ite_eq_right hLt4] at hBody
        have hLe4 : ¬ (hsLen < vPos + 4#64) := by rw [BitVec.lt_def, hPos4Nat]; omega
        rcases hBody with ⟨hRd, hBody⟩
        sym => ro_nogrp; ftactic =>
        refine wpRoInd_cw_read_u24_slice (basePtr := hsBytesPtr) (bs := hsBs) (pos := vPos.toNat)
          hRead24 hRd (by omega) (by omega)
          (by simp only [Arg.val, BitVec.add_assoc]
              rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                show vPos = BitVec.ofNat 64 vPos.toNat from by apply BitVec.eq_of_toNat_eq; simp,
                bv64_ofNat_add_eq (a := vPos.toNat) (b := 1) (by omega),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : vPos.toNat < 2 ^ 64)])
          fun vMl hMlNat hMlLt => ?_
        have h4MlBv := bv32_zext64_4add_eq (v := vMl) (by omega)
        have hPos4MlBv := bv32_zext64_vpos_add4_eq (vPos := vPos) (v := vMl) (by omega)
        rw [← hMlNat] at hBody
        by_cases hOverLen : hsBs.length < vPos.toNat + 4 + vMl.toNat
        · rw [ite_eq_left hOverLen] at hBody
          have hGtLen : hsLen < vPos + 4#64 + vMl.setWidth 64 := by
            rw [hPos4MlBv, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          sym => ro_nogrp; ftactic =>
          exact wpRoInd_ap_fail_emit (alN := 50) hFailEmit (hs := hsC) (by fperm hmC) hBody
        · rw [ite_eq_right hOverLen] at hBody
          have hNotOverLen : ¬ (hsLen < vPos + 4#64 + vMl.setWidth 64) := by
            rw [hPos4MlBv, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          rcases hBody with ⟨hDisjC, ⟨meth, R_ro, _, hMethMem⟩, hStep⟩
          sym => fsteps; ftactic =>
          rename_i m0 hm0 _
          have hm0' : (Eq (hsC.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ RC) m0 := by framecalc
          have hPosEq : BitVec.ofNat 64 vPos.toNat = vPos := by apply BitVec.eq_of_toNat_eq; simp
          refine FC.Head.head_wpRoInd_callInd rfl
            (vs := (hsPtr, hsBytesPtr + vPos, BitVec.ofNat 64 (4 + vMl.toNat),
              outPtr, outLenPtr, ()))
            (by simp [vals, Arg.val, h4MlBv])
            (hDoHs hsC.method meth R_ro hMethMem _ m0 _ X ?_)
          have hSt := hStep m0 hm0'; rw [hPosEq] at hSt; refine hSt _ ?_
          rintro ⟨rc, ⟨⟩⟩ m1 hAfter
          dsimp only at hAfter
          by_cases hRc1 : rc = 1#32
          · subst hRc1; rw [ite_eq_right (by decide)] at hAfter
            rcases hAfter with ⟨hs1, stepOutLen, R1, hm1, hFbBody⟩
            sym => ro_nogrp; ftactic =>
            refine wpRoInd_join (ts := [i64])
              (fun (vF, ()) m_ => vF = (if stepOutLen ≠ 0#64 then stepOutLen else vFin) ∧ m1 = m_)
              (fun _ _ => by
                by_cases h0 : stepOutLen = 0#64
                · subst h0; sym => fsteps; tactic => exact ⟨by simp, rfl⟩
                · have : 0#64 < stepOutLen := by
                    rw [BitVec.lt_def, BitVec.toNat_ofNat]
                    have : stepOutLen.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h); omega
                  sym => fsteps; tactic => exact ⟨by simp [h0], rfl⟩) ?_
            rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            sym => fsteps; ftactic =>
            refine FC.Head.head_wpRoInd_call (as := [i32, i32]) (bs := [i8])
              (vs := (hsC.state, hs1.state, ())) ?_ ?_
            · simp [vals, Arg.val]
            refine hIsFb _ m1 _ X ?_
            dsimp only [cwIsFlightBoundarySpec]
            by_cases hFbAndLt : isFlightBoundary hsC.state hs1.state = true ∧
                vPos.toNat + 4 + vMl.toNat < hsBs.length
            · rw [ite_eq_left hFbAndLt] at hFbBody
              have hFbBv : (if isFlightBoundary hsC.state hs1.state then 1#8 else 0#8) = 1#8 :=
                ite_eq_left hFbAndLt.1
              have hLtBv : vPos + 4#64 + vMl.setWidth 64 < hsLen := by
                rw [hPos4MlBv, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                omega
              sym => ro_nogrp; ftactic =>
              rename_i m2 hm2
              have hm2' : (Eq ((hs1.set_hs_has_unprocessed 1#8).At hsPtr) ⋆
                  cell64 outLenPtr stepOutLen ⋆ R1) m2 := by framecalc
              exact wpRoInd_flight_reject hFailEmit hSetWr (hFbBody m2 hm2')
            · rw [ite_eq_right hFbAndLt] at hFbBody
              have hNextNat : (BitVec.ofNat 64 (vPos.toNat + 4 + vMl.toNat)).toNat =
                  vPos.toNat + 4 + vMl.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              by_cases hFb : isFlightBoundary hsC.state hs1.state = true
              · have hFbBv : (if isFlightBoundary hsC.state hs1.state then 1#8 else 0#8) = 1#8 :=
                  ite_eq_left hFb
                have hNotLt : ¬ (vPos + 4#64 + vMl.setWidth 64 < hsLen) := by
                  rw [hPos4MlBv, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have : ¬ (vPos.toNat + 4 + vMl.toNat < hsBs.length) := fun h => hFbAndLt ⟨hFb, h⟩
                  omega
                sym => fsteps; tactic =>
                  rw [show vPos + 4 + vMl.setWidth 64 =
                    BitVec.ofNat 64 (vPos.toNat + 4 + vMl.toNat) from hPos4MlBv]
                  exact ih fuel' (BitVec.ofNat 64 (vPos.toNat + 4 + vMl.toNat), _, ()) m1
                    (Nat.lt_succ_self _) (by dsimp only; rw [hNextNat]; exact hFbBody)
              · have hFb0 : (if isFlightBoundary hsC.state hs1.state then 1#8 else 0#8) = 0#8 :=
                  ite_eq_right hFb
                sym => fsteps; tactic =>
                  rw [show vPos + 4 + vMl.setWidth 64 =
                    BitVec.ofNat 64 (vPos.toNat + 4 + vMl.toNat) from hPos4MlBv]
                  exact ih fuel' (BitVec.ofNat 64 (vPos.toNat + 4 + vMl.toNat), _, ()) m1
                    (Nat.lt_succ_self _) (by dsimp only; rw [hNextNat]; exact hFbBody)
          · rw [ite_eq_left hRc1] at hAfter
            sym => fsteps

/-! ## 4. Main Exported Theorem `cw_run_hs_msgs_wp` -/

set_option maxRecDepth 4096 in
/-- Canonical compositional WP proof for `cw_run_hs_msgs` against `cwRunHsMsgsSpec ro`. -/
public theorem cw_run_hs_msgs_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hRead24 : Γ.Has "cw_read_u24" (cwReadU24Spec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hIsFb : Γ.Has "cw_is_flight_boundary" cwIsFlightBoundarySpec)
    (hDoHs : ClientDoHsOk ro Ψ) (hSetWr : MethodSetWriteOk ro Ψ) :
    ∀ a m Q X, cwRunHsMsgsSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ cw_run_hs_msgs_body a m Q X := by
  rintro ⟨hsPtr, hsBytesPtr, hsLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨hs, R0, hm0, hSpec⟩
  by_cases hBuf : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64
  · rw [ite_eq_left hBuf] at hSpec
    rcases hSpec with ⟨hLenLe, hCapMax, hSpec⟩
    by_cases hOvf : hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < hsLen.toNat
    · rw [ite_eq_left hOvf] at hSpec
      have hBufNN := hBuf.1
      have hCapPos : 0#64 < hs.hs_buf_cap := by
        rw [BitVec.lt_def, BitVec.toNat_ofNat]
        have : hs.hs_buf_cap.toNat ≠ 0 := fun h => hBuf.2 (BitVec.eq_of_toNat_eq h); omega
      have hOvfBv : hs.hs_buf_cap - hs.hs_buf_len < hsLen := by
        rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hLenLe)]; exact hOvf
      unfold Func.wpRoInd cw_run_hs_msgs_body
      refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
      intro _ _; sym => ro_nogrp; ftactic =>
      exact wpRoInd_ap_fail_emit (alN := 47) hFailEmit hm0 hSpec
    · rw [ite_eq_right hOvf] at hSpec
      rcases hSpec with ⟨hsBufBs, hsBs, R, hBufL, hHsL, hm, hRd, fuel, hLoop⟩
      exact cw_run_hs_msgs_buf_wp hMemcpy hRead24 hFailEmit hIsFb hDoHs hSetWr
        hBuf.1 hBuf.2 hLenLe hCapMax hOvf hBufL hHsL hm hRd hLoop
  · rw [ite_eq_right hBuf] at hSpec
    rcases hSpec with ⟨hsBs, fuel, hHsL, hLoop⟩
    exact cw_run_hs_msgs_dir_wp hRead24 hFailEmit hIsFb hDoHs hSetWr hBuf hm0 hHsL hLoop

#assert_std3 cw_run_hs_msgs_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
