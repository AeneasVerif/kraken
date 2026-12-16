/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519.Basic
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
# FrameCalc WP Proof for `asym_sha512_3part`

Proves `asym_sha512_3part_wp` against `asymSha5123PartSpec ro` (3-part streaming SHA-512 with
unconditional 4-buffer stack scrub).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha512.Ctx
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

local macro "step_addr" : tactic => `(tactic| (
  repeat (first
    | refine wp_sext0 ?_
    | refine wp_sext1 ?_
    | refine wp_sext2 ?_
    | refine wp_sext31 ?_
    | refine wp_sext32 ?_
    | refine wp_mul_0_8 ?_
    | refine wp_mul_0_16 ?_
    | refine wp_mul_1_16 ?_
    | refine wp_mul_2_16 ?_
    | refine wp_let_add_0 rfl ?_
    | refine wp_let_add_var ?_
    | refine wp_let_add_imm ?_)))

private theorem sha512_3part_update_call {Γ : Env} {X : XPost}
    {kPtr wPtr ctxPtr : BitVec 64} {c : Sha512CtxState} {acc bs : List UInt8}
    {dPtr : BitVec 64} {A : Mem 64 → Prop} {m0 m : Mem 64}
    (hUpd : Γ.Has "SHA512_Update" sha512CtxUpdate208Spec)
    (hInv : Sha512AccInv c acc) (hlen64 : bs.length < 2 ^ 64)
    (hlt96 : acc.length + bs.length < 2 ^ 96)
    (hm : ((Sha512Ctx208Mem c ctxPtr ⋆ array64 kPtr k512Words ⋆ region wPtr 128 ⋆ A) ⋆ Eq m0) m)
    (hmem : bs.length > 0 → MemBytesReadable m0 dPtr bs) :
    Γ "SHA512_Update" [i64, i64, i64, i64, i64] [i32]
      (ctxPtr, dPtr, BitVec.ofNat 64 bs.length, kPtr, wPtr, ()) m
      (fun r m' => r.1 = 1#32 ∧
        ((Sha512Ctx208Mem (c.update bs) ctxPtr ⋆ array64 kPtr k512Words ⋆ region wPtr 128 ⋆ A) ⋆
          Eq m0) m') X := by
  have hnumLt : c.num.toNat < 128 := by rw [hInv.num_eq, hInv.p_eq, sha512Tail_length]; omega
  refine hUpd _ m _ X ?_; dsimp only [sha512CtxUpdate208Spec]
  by_cases h0 : bs.length = 0
  · have hnil : bs = [] := List.eq_nil_of_length_eq_zero h0; subst hnil
    refine ⟨c, array64 kPtr k512Words ⋆ region wPtr 128 ⋆ A ⋆ Eq m0, ?_⟩
    rw [ite_eq_right (by omega)]; refine ⟨hInv.num_eq, ?_⟩
    simp only [List.length_nil, ↓reduceIte]
    exact ⟨by fperm hm, trivial, by simpa [Sha512CtxState.update] using hm⟩
  · have hpos : bs.length > 0 := Nat.pos_of_ne_zero h0
    have hne : BitVec.ofNat 64 bs.length ≠ 0#64 := fun heq => h0 (by
      have h1 := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at h1)
    have hlt' : c.totalBytes + (BitVec.ofNat 64 bs.length).toNat < 2 ^ 96 := by
      rw [hInv.tot_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; exact hlt96
    obtain ⟨m_rb, hsplit, hrejoin⟩ := sep_eq_memBytesReadable_split hm (hmem hpos)
    refine ⟨c, A ⋆ Eq m_rb, ?_⟩; rw [ite_eq_right (by omega)]; refine ⟨hInv.num_eq, ?_⟩
    rw [ite_eq_right hne, ite_eq_left hlt']
    exact ⟨bs, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64], by fperm hsplit,
      fun m' hm' => ⟨rfl, hrejoin _ m' (by fperm hm')⟩⟩

private theorem sha512_3part_zero4 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pOut pK pW pCtx : BitVec 64} {rc : BitVec 32} {H' : Mem 64 → Prop} {mC : Mem 64}
    {dOut : Cont [i32]}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hmC : (region pOut 64 ⋆ region pK 640 ⋆ region pW 128 ⋆ region pCtx 208 ⋆ H') mC)
    (hRet : ∀ mZ, (bytes pOut (List.replicate 64 0) ⋆ bytes pK (List.replicate 640 0) ⋆
      bytes pW (List.replicate 128 0) ⋆ bytes pCtx (List.replicate 208 0) ⋆ H') mZ →
      dOut (rc, ()) mZ) :
    wp Γ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun q1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pOut, Arg.var q1.fst, ()) } fun q2 =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var q2.fst, Arg.imm 64#64, ()) fun _ =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun q3 =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var q3.fst, Arg.imm 8#64, ()) } fun q4 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pK, Arg.var q4.fst, ()) } fun q5 =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var q5.fst, Arg.imm 640#64, ()) fun _ =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun q6 =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var q6.fst, Arg.imm 8#64, ()) } fun q7 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pW, Arg.var q7.fst, ()) } fun q8 =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var q8.fst, Arg.imm 128#64, ()) fun _ =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun q9 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pCtx, Arg.var q9.fst, ()) } fun q10 =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var q10.fst, Arg.imm 208#64, ()) fun _ =>
       .jump dOut (Arg.var rc, ())) mC := by
  step_addr; refine wp_call_memzero pOut hZero rfl (by decide) (by fperm hmC) fun _ h1 => ?_
  step_addr; refine wp_call_memzero pK hZero rfl (by decide) (by fperm h1) fun _ h2 => ?_
  step_addr; refine wp_call_memzero pW hZero rfl (by decide) (by fperm h2) fun _ h3 => ?_
  step_addr; refine wp_call_memzero pCtx hZero rfl (by decide) (by fperm h3) fun mZ hZ =>
    hRet mZ (by fperm hZ)

/-- Canonical FrameCalc V2.9 WP proof for `asym_sha512_3part`. -/
public theorem asym_sha512_3part_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hInit : Γ.Has "SHA512_Init" sha512CtxInitSpec)
    (hUpd : Γ.Has "SHA512_Update" sha512CtxUpdate208Spec)
    (hFin : Γ.Has "SHA512_Final" sha512CtxFinal208Spec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, asymSha5123PartSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_sha512_3part_body a m Q X := by
  rintro ⟨outPtr, vecsPtr, ⟨⟩⟩ m Q X ⟨d0, d1, d2, b0, b1, b2, R, hl0, hl1, hl2, hmOut, hVecs,
    hb0, hb1, hb2, hQ⟩
  refine Base.wp_to_wpRoInd ?_; dsimp only [Func.wp, asym_sha512_3part_body]
  have hlt0 : ([] : List UInt8).length + b0.length < 2 ^ 96 := by simp; omega
  have hlt1 : b0.length + b1.length < 2 ^ 96 := by omega
  have hlt2 : (b0 ++ b1).length + b2.length < 2 ^ 96 := by simp; omega
  let c0 := Sha512CtxState.init512; let c1 := c0.update b0
  let c2 := c1.update b1; let c3 := c2.update b2
  have hi0 : Sha512AccInv c0 [] := sha512AccInv_init
  have hi1 : Sha512AccInv c1 b0 := by simpa [c1] using sha512AccInv_update hi0 hl0 hlt0
  have hi2 : Sha512AccInv c2 (b0 ++ b1) := sha512AccInv_update hi1 hl1 hlt1
  have hi3 : Sha512AccInv c3 (b0 ++ b1 ++ b2) := sha512AccInv_update hi2 hl2 hlt2
  have hfinEq : c3.final = sha512 (b0 ++ b1 ++ b2) := sha512AccInv_final hi3
  refine wp_sa_region (rfl : Eq m m) ⟨by decide, ⟨2, rfl⟩, by decide⟩ fun pK _ hmK0 dK hdK => ?_
  refine wp_zero_bytes_loop_reg (by decide) hmK0 fun _ hmK => ?_
  refine wp_sa_z8 128 15 hmK fun pW _ hW dW hdW => wp_sa_z1 208 25 hW fun pCtx _ hCtx dCtx hdCtx =>
    wp_sa_z1 64 7 hCtx fun pOut mS hmS dOut hdOut => ?_
  step_addr
  refine wp_call_has hInitK (fun () m2 => (array64 pK k512Words ⋆ region pW 128 ⋆
      region pCtx 208 ⋆ region pOut 64 ⋆ Eq m) m2)
    (by dsimp only [sha512InitKSpec, vals, Arg.val]
        exact ⟨region pW 128 ⋆ region pCtx 208 ⋆ region pOut 64 ⋆ Eq m,
          by fperm hmS, fun _ h => by fperm h⟩)
    fun () m2 hm2 => ?_
  step_addr
  refine wp_call_has hInit (fun r m3 => r.1 = 1#32 ∧ (Sha512Ctx208Mem c0 pCtx ⋆
      array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m) m3)
    (by dsimp only [sha512CtxInitSpec, vals, Arg.val]
        exact ⟨array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m, by fperm hm2,
          fun _ h => ⟨rfl, by fperm h⟩⟩) fun ⟨rc0, ⟨⟩⟩ m3 ⟨hrc0, hm3⟩ => ?_
  subst hrc0
  refine wp_join_group (fun (rc, ()) mJ => rc = 1#32 ∧ (Sha512Ctx208Mem c3 pCtx ⋆
      array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m) mJ)
    (fun _ ⟨rc, ⟨⟩⟩ mJ ⟨hrc, hmJ⟩ => by
      subst hrc
      refine wp_join_group (fun (rcF, ()) mC => rcF = 1#32 ∧ (region pOut 64 ⋆ region pK 640 ⋆
          region pW 128 ⋆ region pCtx 208 ⋆ (bytes outPtr (sha512 (b0 ++ b1 ++ b2)) ⋆ R)) mC)
        (fun _ ⟨rcF, ⟨⟩⟩ mC ⟨hrcF, hmC⟩ => by
          subst hrcF
          refine sha512_3part_zero4 hZero hmC fun mZ hmZ => ?_
          have r1 := bytes_to_region_sep (p := pOut)
            (@List.length_replicate UInt8 64 0) (by fperm hmZ)
          refine hdOut (1#32, ()) mZ _ (by fperm r1) fun _ h1 => ?_
          have r2 := bytes_to_region_sep (p := pCtx)
            (@List.length_replicate UInt8 208 0) (by fperm h1)
          refine hdCtx (1#32, ()) _ _ (by fperm r2) fun _ h2 => ?_
          have r3 := bytes_to_region_sep (p := pW)
            (@List.length_replicate UInt8 128 0) (by fperm h2)
          refine hdW (1#32, ()) _ _ (by fperm r3) fun _ h3 => ?_
          have r4 := bytes_to_region_sep (p := pK)
            (@List.length_replicate UInt8 640 0) (by fperm h3)
          exact hdK (1#32, ()) _ _ (by unfold bytes at r4; fperm r4) hQ)
        fun C _ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              have hnumLt3 : c3.num.toNat < 128 := by
                rw [hi3.num_eq, hi3.p_eq, sha512Tail_length]; omega
              have hmd64 : c3.mdLen.toNat = 64 := by rw [hi3.md_eq]; rfl
              refine wp_call_has hFin (fun r mF => r.1 = 1#32 ∧ (bytes pOut c3.final ⋆
                  bytes pCtx (List.replicate 208 0) ⋆ array64 pK k512Words ⋆
                  region pW 128 ⋆ Eq m) mF) ?_ fun ⟨rf, ⟨⟩⟩ mF ⟨hrf, hmF⟩ => ?_
              · dsimp only [sha512CtxFinal208Spec, vals, Arg.val]
                simp only [BitVec.add_zero, BitVec.zero_mul]; refine ⟨c3, Eq m, ?_⟩
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                exact ⟨hi3.num_eq, by rw [hi3.p_eq, sha512Tail_length]; omega,
                  by rw [hmd64]; fperm hmJ, fun _ h => ⟨trivial, h⟩⟩
              · subst hrf
                have hlenFin : c3.final.length = 64 := by rw [hfinEq]; exact sha512_length _
                have hmF' : (region outPtr 64 ⋆ (bytes pOut c3.final ⋆
                    bytes pCtx (List.replicate 208 0) ⋆ array64 pK k512Words ⋆
                    region pW 128 ⋆ R)) mF := by
                  have h2 := sep_subst_eq_l (by fperm hmF) hmOut; fperm h2
                sym =>
                  fsteps
                  ftactic =>
                    simp only [BitVec.add_zero]
                    refine wp_call_memcpy_disj outPtr pOut hCpy rfl rfl hlenFin (by decide) hmF'
                      (R_src := bytes pCtx (List.replicate 208 0) ⋆ array64 pK k512Words ⋆
                        region pW 128 ⋆ R) (fun _ hmr => by fperm hmr) fun _ hmCp => ?_
                  fsteps_nogrp
                  tactic =>
                    have ha := bytes_to_region_sep (p := pOut) hlenFin (by fperm hmCp)
                    have hb := array64_to_region_sep (n := 640)
                      (by fperm ha) (by decide) (by decide)
                    have hc := bytes_to_region_sep (p := pCtx) (@List.length_replicate UInt8 208 0)
                      (by fperm hb)
                    rw [hfinEq] at hc; exact ⟨rfl, by fperm hc⟩)
    fun J1 hJ1 => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun (rc, ()) mB => rc = 1#32 ∧ (Sha512Ctx208Mem c3 pCtx ⋆
              array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m) mB)
            (fun _ xs mB hB => hJ1 xs mB hB) fun B _ => ?_
          let stCtx : Nat → Sha512CtxState | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
          refine wp_while_record (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
            (μ := fun i => 3 - i) (Inv := fun i => i ≤ 3)
            (MemPred := fun i => Sha512Ctx208Mem (stCtx i) pCtx ⋆ array64 pK k512Words ⋆
              region pW 128 ⋆ region pOut 64 ⋆ Eq m) (R := emp)
            (hentry := fun L hL => by
              dsimp only [wp, vals, Arg.val]
              exact hL 0 m3 (Nat.zero_le 3) (by rw [sep_emp]; exact hm3))
            (hbody := fun L i ml hi hml ih => by
              rw [sep_emp] at hml
              have hlds := load_ivec3_fields (by fperm hml) hVecs
              sym =>
                fsteps_nogrp
                · tactic =>
                    have h3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
                    have hilt : i < 3 := by omega
                    obtain ⟨cCur, acc, bs, dP, hEq1, hEq2, hInvB, hlenB, hltB, hmb, hldL, hldD⟩ :
                        ∃ (cCur : Sha512CtxState) (acc bs : List UInt8) (dP : BitVec 64),
                          cCur = stCtx i ∧ stCtx (i + 1) = cCur.update bs ∧
                          Sha512AccInv cCur acc ∧ bs.length < 2 ^ 64 ∧
                          acc.length + bs.length < 2 ^ 96 ∧
                          (bs.length > 0 → MemBytesReadable m dP bs) ∧
                          loadVal ml i64 (vecsPtr + BitVec.ofNat 64 i * 16#64 + 8#64) =
                            some (BitVec.ofNat 64 bs.length) ∧
                          loadVal ml i64 (vecsPtr + BitVec.ofNat 64 i * 16#64) = some dP := by
                      rcases i with _ | _ | _ | _
                      · exact ⟨c0, [], b0, d0, rfl, rfl, hi0, hl0, hlt0, hb0,
                          by simpa using hlds.2.1, by simpa using hlds.1⟩
                      · exact ⟨c1, b0, b1, d1, rfl, rfl, hi1, hl1, hlt1, hb1,
                          by simpa using hlds.2.2.2.1, by simpa using hlds.2.2.1⟩
                      · exact ⟨c2, b0 ++ b1, b2, d2, rfl, rfl, hi2, hl2, hlt2, hb2,
                          by simpa using hlds.2.2.2.2.2, by simpa using hlds.2.2.2.2.1⟩
                      · omega
                    refine wp_join_group (fun () m' =>
                        (Sha512Ctx208Mem (stCtx (i + 1)) pCtx ⋆ array64 pK k512Words ⋆
                          region pW 128 ⋆ region pOut 64 ⋆ Eq m) m')
                      (fun _ () m' hm' => by
                        have htoI : (BitVec.ofNat 64 i).toNat = i := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        have hto1 : (1#64 : BitVec 64).toNat = 1 := rfl
                        sym =>
                          fsteps_nogrp
                          all_goals tactic => first | omega | (rw [sep_emp, htoI, hto1]; exact hm'))
                      fun Jstep hJstep => by
                        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
                          CmpOp.evalBits, i64]
                        refine ⟨BitVec.ofNat 64 bs.length, hldL, ?_⟩; constructor
                        · intro _
                          refine ⟨dP, hldD, BitVec.ofNat 64 bs.length, hldL, ?_⟩
                          simp only [show (0 : BitVec 32) = 0#32 from rfl,
                            Base.bv64_signExtend_zero, BitVec.zero_mul, BitVec.add_zero]
                          rw [← hEq1] at hml
                          refine ⟨_, _, sha512_3part_update_call hUpd hInvB hlenB hltB
                            (by fperm hml) hmb, ?_, fun _ _ _ _ h => h⟩
                          rintro ⟨ru, ⟨⟩⟩ m' ⟨hru, hm'⟩; subst hru
                          refine ⟨fun hf => absurd hf (by decide), fun _ => ?_⟩
                          rw [← hEq2] at hm'; exact hJstep () m' (by fperm hm')
                        · intro hzero
                          have hbs0 : bs.length = 0 := by
                            change (0#64 : BitVec 64).ult
                              (BitVec.ofNat 64 bs.length) = false at hzero
                            simp only [BitVec.ult, BitVec.toNat_ofNat,
                              show (0 : Nat) % 2 ^ 64 = 0 from rfl, Nat.mod_eq_of_lt hlenB,
                              decide_eq_false_iff_not] at hzero; omega
                          have hnil : bs = [] := List.eq_nil_of_length_eq_zero hbs0; subst hnil
                          rw [← (show stCtx (i + 1) = stCtx i by rw [hEq2, ← hEq1]; rfl)] at hml
                          exact hJstep () ml hml
                · tactic =>
                    have h3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
                    have hieq : i = 3 := by omega
                    subst hieq; exact ⟨rfl, hml⟩)

#assert_std3 asym_sha512_3part_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519
