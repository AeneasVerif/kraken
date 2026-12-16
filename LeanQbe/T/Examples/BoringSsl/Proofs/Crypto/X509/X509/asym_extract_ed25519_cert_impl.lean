/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.V3ExtHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.CertHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.CertImplStages
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Proof for `asym_extract_ed25519_cert_impl`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem wpRoInd_store_meta_idx {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {metaPtr off old val : BitVec 64} {idx : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hoff : BitVec.signExtend 64 idx * 8#64 = off)
    (hm : (cell64 (metaPtr + off) old ⋆ R) m)
    (hk : ∀ m', (cell64 (metaPtr + off) val ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm idx, ()) } fun a =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var a.fst, Arg.imm 8#64, ()) } fun b =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var metaPtr, Arg.var b.fst, ()) } fun c =>
       .store (t := i64) (Arg.var val) (Arg.var c.fst) k) m := by
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  rw [hoff]; obtain ⟨hs, hm'⟩ := store_cell64 val hm
  exact ⟨hs, hk _ hm' (store_cell64_same_dom hm)⟩

private theorem wpRoInd_store_meta1_sub {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {metaPtr old a b : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (cell64 (metaPtr + 8#64) old ⋆ R) m)
    (hk : ∀ m', (cell64 (metaPtr + 8#64) (a - b) ⋆ R) m' → (∀ x, x ∈ m ↔ x ∈ m') →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1#32, ()) } fun s1 =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var s1.fst, Arg.imm 8#64, ()) } fun m1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var metaPtr, Arg.var m1.fst, ()) } fun p1 =>
       .let_ { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var a, Arg.var b, ()) } fun diff =>
       .store (t := i64) (Arg.var diff.fst) (Arg.var p1.fst) k) m := by
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  rw [show BitVec.signExtend 64 1#32 * 8#64 = 8#64 by decide]
  obtain ⟨hs, hm'⟩ := store_cell64 (a - b) hm
  exact ⟨hs, hk _ hm' (store_cell64_same_dom hm)⟩

private theorem wpRoInd_let_sub {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {x y : BitVec 64} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (x - y, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var x, Arg.var y, ()) } k) m := hk

private noncomputable abbrev tbsBodyStep (tbs0 : List UInt8) (certMode depthBelow : Nat) :
    Option (List UInt8) :=
  match tbsVerValStep tbs0 with
  | none => none
  | some (ver, tbs1) =>
    match derGetTlv tbs1 0x02 with
    | none => none
    | some (serial, tbs2) =>
      if !derIntegerValid serial false then none
      else match derGetTlv tbs2 0x30 with
      | none => none
      | some (tbsSigAlg, tbs3) =>
        if !isEd25519AlgSeq tbsSigAlg then none
        else match derGetTlv tbs3 0x30 with
        | none => none
        | some (issuer, tbs4) =>
          if !checkDerName issuer || (certMode == 1 && issuer.isEmpty) then none
          else match derGetTlv tbs4 0x30 with
          | none => none
          | some (validity, tbs5) =>
            match parseDerTime14 validity with
            | none => none
            | some (nb14, val1) =>
              match parseDerTime14 val1 with
              | some (na14, []) =>
                if !bytesLexLe nb14 na14 then none
                else match derGetTlv tbs5 0x30 with
                | none => none
                | some (subject, tbs6) =>
                  if !checkDerName subject || (certMode == 1 && subject.isEmpty) then none
                  else certSpkiExtStep tbs6 ver certMode depthBelow
              | _ => none

/-- Pure equivalence unfolding `extractEd25519CertFull` after the outer cert-seq + sig checks. -/
private theorem extractEd25519CertFull_eq_tbsBody
    {certDer csBs tbs0 cs1 saBs cs2 sbBs : List UInt8}
    {certMode depthBelow : Nat}
    (hD1 : derGetTlv certDer 0x30 = some (csBs, []))
    (hCsLe : csBs.length ≤ certDer.length)
    (hD2 : derGetTlv csBs 0x30 = some (tbs0, cs1))
    (hEndGt : certDer.length - csBs.length < certDer.length - cs1.length)
    (hD3 : derGetTlv cs1 0x30 = some (saBs, cs2))
    (hSaOk : isEd25519AlgSeq saBs = true)
    (hD4 : derGetTlv cs2 0x03 = some (sbBs, []))
    (hSb65 : sbBs.length = 65) (hSb0 : sbBs.getD 0 1 = 0)
    (hCertGe64 : 64 ≤ certDer.length)
    (hSigGeEnd : certDer.length - cs1.length ≤ certDer.length - 64) :
    extractEd25519CertFull certDer certMode depthBelow =
      (tbsBodyStep tbs0 certMode depthBelow).map fun pub32 =>
        { tbsOff := certDer.length - csBs.length,
          tbsLen := (certDer.length - cs1.length) - (certDer.length - csBs.length),
          sigOff := certDer.length - 64, pub32 := pub32 } := by
  unfold extractEd25519CertFull tbsBodyStep
  have h1 : ¬(csBs.length > certDer.length) := by omega
  have h2 : ¬(certDer.length - cs1.length ≤ certDer.length - csBs.length) := by omega
  have h3 : ¬(certDer.length < 64) := by omega
  have h4 : ¬(certDer.length - 64 < certDer.length - cs1.length) := by omega
  simp only [hD1, h1, h2, h3, h4, decide_false, Bool.false_eq_true, ↓reduceIte,
    hD2, hD3, hSaOk, Bool.not_true, hD4, hSb65, bne_self_eq_false, hSb0, Bool.or_self]
  clear hD1 hCsLe hD2 hEndGt hD3 hSaOk hD4 hSb65 hSb0 hCertGe64 hSigGeEnd h1 h2 h3 h4
  have hVerEq : ∀ (t : List UInt8),
      (match t with
       | 0xa0 :: _ =>
         match derGetTlv t 0xa0 with
         | some (verWrap, tbsRest) =>
           match derGetTlv verWrap 0x02 with
           | some ([v], []) => if decide (v.toNat > 2) then none else some (v.toNat, tbsRest)
           | _ => none
         | _ => none
       | _ => some (0, t)) = tbsVerValStep t := fun _ => rfl
  change (match tbsVerValStep tbs0 with
    | none => none
    | some (ver, tbs1) =>
      match derGetTlv tbs1 0x02 with
      | none => none
      | some (serial, tbs2) =>
        if !derIntegerValid serial false then none
        else match derGetTlv tbs2 0x30 with
        | none => none
        | some (tbsSigAlg, tbs3) =>
          if !isEd25519AlgSeq tbsSigAlg then none
          else match derGetTlv tbs3 0x30 with
          | none => none
          | some (issuer, tbs4) =>
            if !checkDerName issuer || (certMode == 1 && issuer.isEmpty) then none
            else match derGetTlv tbs4 0x30 with
            | none => none
            | some (validity, tbs5) =>
              match parseDerTime14 validity with
              | none => none
              | some (nb14, val1) =>
                match parseDerTime14 val1 with
                | some (na14, []) =>
                  if !bytesLexLe nb14 na14 then none
                  else match derGetTlv tbs5 0x30 with
                  | none => none
                  | some (subject, tbs6) =>
                    if !checkDerName subject || (certMode == 1 && subject.isEmpty) then none
                    else match derGetTlv tbs6 0x30 with
                    | none => none
                    | some (spki, tbs7) =>
                      match derGetTlv spki 0x30 with
                      | none => none
                      | some (spkiAlg, spki1) =>
                        if !isEd25519AlgSeq spkiAlg then none
                        else match derGetTlv spki1 0x03 with
                        | some (pkBits, []) =>
                          if pkBits.length != 33 || pkBits.getD 0 1 != 0 then none
                          else if !checkV3ExtensionsFull tbs7 ver certMode depthBelow then none
                          else some ({ tbsOff := certDer.length - csBs.length,
                                       tbsLen := (certDer.length - cs1.length) -
                                         (certDer.length - csBs.length),
                                       sigOff := certDer.length - 64,
                                       pub32 := pkBits.drop 1 } : ExtractedEd25519Cert)
                        | _ => none
                | _ => none) = _
  clear hVerEq
  cases tbsVerValStep tbs0 with
  | none => rfl
  | some p =>
    rcases p with ⟨ver, tbs1⟩; dsimp only
    cases derGetTlv tbs1 0x02 with
    | none => rfl
    | some p =>
      rcases p with ⟨s, t2⟩; dsimp only; cases derIntegerValid s false <;> try rfl
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases derGetTlv t2 0x30 with
      | none => rfl
      | some p =>
        rcases p with ⟨ta, t3⟩; dsimp only; cases isEd25519AlgSeq ta <;> try rfl
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases derGetTlv t3 0x30 with
        | none => rfl
        | some p =>
          rcases p with ⟨iss, t4⟩; dsimp only
          cases (!checkDerName iss || (certMode == 1 && iss.isEmpty)) <;> try rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases derGetTlv t4 0x30 with
          | none => rfl
          | some p =>
            rcases p with ⟨vb, t5⟩; dsimp only; cases parseDerTime14 vb with
            | none => rfl
            | some p =>
              rcases p with ⟨nb, v1⟩; dsimp only; cases parseDerTime14 v1 with
              | none => rfl
              | some p =>
                rcases p with ⟨na, v2⟩; cases v2 with
                | cons _ _ => rfl
                | nil =>
                  dsimp only; cases bytesLexLe nb na <;> try rfl
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases derGetTlv t5 0x30 with
                  | none => rfl
                  | some p =>
                    rcases p with ⟨su, t6⟩; dsimp only
                    cases (!checkDerName su || (certMode == 1 && su.isEmpty)) <;> try rfl
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    dsimp only [certSpkiExtStep]
                    cases derGetTlv t6 0x30 with
                    | none => rfl
                    | some p =>
                      rcases p with ⟨sp, t7⟩; dsimp only; cases derGetTlv sp 0x30 with
                      | none => rfl
                      | some p =>
                        rcases p with ⟨sa, sp1⟩; dsimp only; cases isEd25519AlgSeq sa <;> try rfl
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        cases derGetTlv sp1 0x03 with
                        | none => rfl
                        | some p =>
                          rcases p with ⟨pk, pr⟩; cases pr with
                          | cons _ _ => rfl
                          | nil =>
                            dsimp only; cases (pk.length != 33 || pk.getD 0 1 != 0) <;> try rfl
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            cases checkV3ExtensionsFull t7 ver certMode depthBelow <;> rfl

/-- Step 4 stage: parse `sig_bits` (`0x03`), verify length 65 & unused bits 0 & `sig_off`,
and store `out_meta3[2] = sig_off`. -/
private theorem wpRoInd_cert_sigbits_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {pCs pSb metaPtr certPtr certLen tbsEndVal mv0 mv1 mv2 : BitVec 64}
    {tbsEnd : Nat} {certDer cs2 : List UInt8}
    {Rest ROut R : Mem 64 → Prop} {m : Mem 64} {dSb : Cont [i32]} {next : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hpCsNe : pCs ≠ 0#64) (hpSbNe : pSb ≠ 0#64) (hc0 : certPtr ≠ 0#64)
    (hCertLen : certDer.length = certLen.toNat)
    (hCertNW : certPtr.toNat + certDer.length < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certDer.length)
    (hCs2Le : cs2.length ≤ certDer.length - tbsEnd)
    (hTbsEndBv : tbsEndVal = BitVec.ofNat 64 tbsEnd)
    (hm : (Eq (({ data := certPtr + BitVec.ofNat 64 (certDer.length - cs2.length),
                  len := BitVec.ofNat 64 cs2.length } : CBS).At pCs) ⋆
           region pSb 16 ⋆ cell64 metaPtr mv0 ⋆ cell64 (metaPtr + 8#64) mv1 ⋆
           cell64 (metaPtr + 16#64) mv2 ⋆ Rest ⋆ ROut) m)
    (hWeakenROut : ∀ {mX : Mem 64} {p : BitVec 64} {bs : List UInt8},
      X509FrameBytesReadable ro mX R p bs → X509FrameBytesReadable ro mX ROut p bs)
    (hfbCs2 : X509FrameBytesReadable ro m R
      (certPtr + BitVec.ofNat 64 (certDer.length - cs2.length)) cs2)
    (hFail : ∀ m', (region pSb 16 ⋆ region pCs 16 ⋆ region metaPtr 24 ⋆ Rest ⋆ ROut) m' →
      (match derGetTlv cs2 0x03 with
       | some (sbBs, []) => sbBs.length ≠ 65 ∨ sbBs.getD 0 1 ≠ 0
       | _ => True) → dSb (0#32, ()) m')
    (hNext : ∀ (sbBs : List UInt8) (m10s : Mem 64),
      derGetTlv cs2 0x03 = some (sbBs, []) →
      sbBs.length = 65 → sbBs.getD 0 1 = 0 →
      64 ≤ certDer.length → tbsEnd ≤ certDer.length - 64 →
      (region pSb 16 ⋆ region pCs 16 ⋆
        meta3Mem metaPtr mv0 mv1 (BitVec.ofNat 64 (certDer.length - 64)) ⋆ Rest ⋆ ROut) m10s →
      (∀ a, a ∈ m ↔ a ∈ m10s) →
      wpRoInd ro Γ Ψ Q X next m10s) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 3#32, ()) } fun tg =>
       .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
         (Arg.var pCs, Arg.var tg.fst, Arg.var pSb, ()) fun r1 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
       .jnz (Arg.var ok1.fst)
         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pCs, Arg.imm 8#64, ()) } fun lp =>
          .load i64 (Arg.var lp.fst) fun cl =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var cl, Arg.imm 0#64, ()) } fun cn0 =>
          .jnz (Arg.var cn0.fst) (.jump dSb (Arg.imm 0#32, ()))
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pSb, Arg.imm 8#64, ()) } fun slp =>
             .load i64 (Arg.var slp.fst) fun sl =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                     args := (Arg.var sl, Arg.imm 65#64, ()) } fun n65 =>
             .jnz (Arg.var n65.fst) (.jump dSb (Arg.imm 0#32, ()))
               (.load i64 (Arg.var pSb) fun sbd =>
                .let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm 0#32, ()) } fun s0 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var sbd, Arg.var s0.fst, ()) } fun pa0 =>
                .load i8 (Arg.var pa0.fst) fun sb0 =>
                .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var sb0, ()) } fun sw =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                        args := (Arg.var sw.fst, Arg.imm 0#32, ()) } fun sn0 =>
                .jnz (Arg.var sn0.fst) (.jump dSb (Arg.imm 0#32, ()))
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pCs, Arg.imm 8#64, ()) } fun clp2 =>
                   .load i64 (Arg.var clp2.fst) fun cl2 =>
                   .let_ { sig := [i64, i64], code := OpCode.sub i64,
                           args := (Arg.var certLen, Arg.var cl2, ()) } fun ste =>
                   .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                           args := (Arg.var ste.fst, Arg.imm 64#64, ()) } fun lt64 =>
                   .jnz (Arg.var lt64.fst) (.jump dSb (Arg.imm 0#32, ()))
                     (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                              args := (Arg.var ste.fst, Arg.imm 64#64, ()) } fun soff =>
                      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                              args := (Arg.var soff.fst, Arg.var tbsEndVal, ()) } fun ltEnd =>
                      .jnz (Arg.var ltEnd.fst) (.jump dSb (Arg.imm 0#32, ()))
                        (.load i64 (Arg.var pSb) fun sbd2 =>
                         .let_ { sig := [i32], code := OpCode.sext 32 64,
                                 args := (Arg.imm 1#32, ()) } fun s1 =>
                         .let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var sbd2, Arg.var s1.fst, ()) } fun lhs =>
                         .let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var certPtr, Arg.var soff.fst, ()) } fun rhs =>
                         .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                 args := (Arg.var lhs.fst, Arg.var rhs.fst, ()) } fun pne =>
                         .jnz (Arg.var pne.fst) (.jump dSb (Arg.imm 0#32, ()))
                           (.let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 2#32, ()) } fun idx2 =>
                            .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var idx2.fst, Arg.imm 8#64, ()) } fun off2 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var metaPtr, Arg.var off2.fst, ()) } fun mp2 =>
                            .store (t := i64) (Arg.var soff.fst) (Arg.var mp2.fst) next)))))))
         (.jump dSb (Arg.imm 0#32, ()))) m := by
  let cCs2 : CBS :=
    { data := certPtr + BitVec.ofNat 64 (certDer.length - cs2.length),
      len := BitVec.ofNat 64 cs2.length }
  have hCs2Ne : cCs2.data ≠ 0#64 :=
    ptr_add_ne_zero hc0 hCertNW (off := certDer.length - cs2.length) (by omega)
  have hCs2Len : cs2.length = cCs2.len.toNat := by
    simp [cCs2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := certLen.isLt; omega : cs2.length < 2 ^ 64)]
  refine wpRoInd_call_der_u32_jnz hDer hpCsNe hpSbNe hCs2Ne hCs2Len (by fperm hm)
    (frameBytesReadable_weaken_R (hWeakenROut hfbCs2) fun _ hmr =>
      ⟨cell64 metaPtr mv0 ⋆ cell64 (metaPtr + 8#64) mv1 ⋆ cell64 (metaPtr + 16#64) mv2 ⋆ Rest,
        by fperm hmr⟩) ?_ ?_
  · intro hN
    have hmR := meta3Mem_to_region (p := metaPtr) (m0 := mv0) (m1 := mv1) (m2 := mv2)
      (by unfold meta3Mem; fperm hm)
    exact hFail m (by have r := cbs_At_to_region (p := pCs) (by fperm hmR); fperm r)
      (by have h03 : derGetTlv cs2 0x03 = none := hN; simp [h03])
  · intro sbBs cs3 m10 hD4 hhdr4 hsum4 _ _ hm10 hdom10 _ _
    let hdr4 := cs2.length - (sbBs.length + cs3.length)
    let cCs3 : CBS :=
      { data := cCs2.data + BitVec.ofNat 64 hdr4 + BitVec.ofNat 64 sbBs.length,
        len := BitVec.ofNat 64 cs3.length }
    let cSb : CBS :=
      { data := cCs2.data + BitVec.ofNat 64 hdr4, len := BitVec.ofNat 64 sbBs.length }
    have hm10Fail : (region pSb 16 ⋆ region pCs 16 ⋆ region metaPtr 24 ⋆ Rest ⋆ ROut) m10 := by
      have hmR := meta3Mem_to_region (p := metaPtr) (m0 := mv0) (m1 := mv1) (m2 := mv2)
        (by unfold meta3Mem; fperm hm10)
      have r1 := cbs_At_to_region (p := pSb) (by fperm hmR)
      have r2 := cbs_At_to_region (p := pCs) (by fperm r1); fperm r2
    refine ⟨cCs3.len, load_cbs_len_ro (p := pCs) (by fperm hm10), ?_⟩
    cases cs3 with
    | cons bR rR =>
      have hNe0 : (cCs3.len != 0#64) = true := by
        rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
        have hlt : (bR :: rR).length < 2 ^ 64 := by have := certLen.isLt; omega
        simp only [cCs3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
      exact ⟨fun _ => hFail m10 hm10Fail
          (by have h03 : derGetTlv cs2 0x03 = some (sbBs, bR :: rR) := hD4; simp [h03]),
        fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
    | nil =>
      have hEq0 : (cCs3.len != 0#64) = false := by simp [cCs3]
      refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
      have hD4' : derGetTlv cs2 0x03 = some (sbBs, []) := hD4
      refine ⟨cSb.len, load_cbs_len_ro (p := pSb) (by fperm hm10), ?_⟩
      by_cases hsb65 : sbBs.length ≠ 65
      · have hNe65 : (cSb.len != 65#64) = true := by
          rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
          simp [cSb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
            (by have := certLen.isLt; omega : sbBs.length < 2 ^ 64)] at this
          exact hsb65 this
        exact ⟨fun _ => hFail m10 hm10Fail (by simp [hD4', hsb65]),
          fun hf => absurd (hNe65.symm.trans hf) (by decide)⟩
      have hsbEq65 : sbBs.length = 65 := Classical.not_not.mp hsb65
      have hEq65 : (cSb.len != 65#64) = false := by simp [cSb, hsbEq65]
      refine ⟨fun ht => absurd (hEq65.symm.trans ht) (by decide), fun _ => ?_⟩
      have hfbSb10 : X509FrameBytesReadable ro m10 R cSb.data sbBs := by
        have h := frameBytesReadable_slice
          (frameBytesReadable_ro_inter hfbCs2 (mem_inter_ro_of_same_dom hdom10))
          (off := hdr4) (len := sbBs.length) (by omega) (by have := certLen.isLt; omega)
        exact (derGetTlv_some_slice hD4).2.2.1.symm ▸ h
      have hBrSb : BytesReadable ro m10 cSb.data sbBs :=
        bytesReadable_of_frame (by fperm hm10 : (_ ⋆ ROut) m10) (hWeakenROut hfbSb10)
      have hLdSb0 := load_byte_of_bytesReadable hBrSb (i := 0) (by omega) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLdSb0
      refine ⟨cSb.data, load_cbs_data_ro (p := pSb) (by fperm hm10),
        (sbBs[0]'(by omega)).toBitVec, by
          dsimp only [Arg.val, lift2, i64]
          rw [Base.bv64_signExtend_zero, BitVec.add_zero]
          exact hLdSb0, ?_⟩
      have hGetSb0 : sbBs.getD 0 1 = sbBs[0]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < sbBs.length)]
      by_cases hsb0 : sbBs[0]'(by omega) ≠ 0
      · have hNe0 : (BitVec.setWidth 32 (sbBs[0]'(by omega)).toBitVec != 0#32) = true := by
          rw [bne_iff_ne]; intro heq; exact hsb0 ((bv8_zext32_eq_iff _ 0).mp heq)
        exact ⟨fun _ => hFail m10 hm10Fail
            (by rw [hD4']; dsimp only; rw [hGetSb0]; exact Or.inr hsb0),
          fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
      have hsb0Eq : sbBs[0]'(by omega) = 0 := Classical.not_not.mp hsb0
      have hEqSb0 : (BitVec.setWidth 32 (sbBs[0]'(by omega)).toBitVec != 0#32) = false := by
        rw [hsb0Eq]; rfl
      refine ⟨fun ht => absurd (hEqSb0.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨cCs3.len, load_cbs_len_ro (p := pCs) (by fperm hm10), ?_⟩
      have hSigTlvEnd : certLen - cCs3.len = certLen := by simp [cCs3]
      have hCertGe64 : 64 ≤ certDer.length := by omega
      have hNotLt64 : (certLen - cCs3.len).ult 64#64 = false := by
        rw [hSigTlvEnd]
        simp only [BitVec.ult, ← hCertLen, show (64#64 : BitVec 64).toNat = 64 from rfl,
          decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hNotLt64.symm.trans ht) (by decide), fun _ => ?_⟩
      let sigOff := certDer.length - 64
      have hSigOffBv : (certLen - cCs3.len) - 64#64 = BitVec.ofNat 64 sigOff := by
        rw [hSigTlvEnd]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by
          simp only [BitVec.le_def, ← hCertLen, show (64#64 : BitVec 64).toNat = 64 from rfl]
          omega), ← hCertLen, show (64#64 : BitVec 64).toNat = 64 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega)]
      have hSigGeEnd : ((certLen - cCs3.len) - 64#64).ult tbsEndVal = false := by
        rw [hSigOffBv, hTbsEndBv]
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega : sigOff < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega : tbsEnd < 2 ^ 64),
          decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hSigGeEnd.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨cSb.data, load_cbs_data_ro (p := pSb) (by fperm hm10), ?_⟩
      have hSbPtrEq : cSb.data + BitVec.signExtend 64 1#32 =
          certPtr + ((certLen - cCs3.len) - 64#64) := by
        have hs4 := hsum4; simp only [List.length_nil, Nat.add_zero] at hs4
        rw [Base.bv64_signExtend_one, hSigOffBv,
          show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
        dsimp only [cSb, cCs2, hdr4, sigOff]; rw [BitVec.add_assoc, BitVec.add_assoc,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 2; simp only [List.length_nil, Nat.add_zero]; omega
      have hPtrNeF : (cSb.data + BitVec.signExtend 64 1#32 !=
          certPtr + ((certLen - cCs3.len) - 64#64)) = false := by
        rw [hSbPtrEq]; exact bne_self_eq_false _
      refine ⟨fun ht => absurd (hPtrNeF.symm.trans ht) (by decide), fun _ => ?_⟩
      refine wpRoInd_store_meta_idx (idx := 2#32) (off := 16#64) (by decide)
        (by fperm hm10 : (cell64 (metaPtr + 16#64) mv2 ⋆
          (cell64 metaPtr mv0 ⋆ cell64 (metaPtr + 8#64) mv1 ⋆
            Eq (cCs3.At pCs) ⋆ Eq (cSb.At pSb) ⋆ Rest ⋆ ROut)) m10)
        fun m10s hm10s hdom10s => ?_
      have hm10s' : (region pSb 16 ⋆ region pCs 16 ⋆
          meta3Mem metaPtr mv0 mv1 (BitVec.ofNat 64 sigOff) ⋆ Rest ⋆ ROut) m10s := by
        dsimp only [Arg.val, lift2, i64] at hm10s
        rw [hSigOffBv] at hm10s
        have r1 := cbs_At_to_region (p := pCs) (by fperm hm10s)
        have r2 := cbs_At_to_region (p := pSb) (by fperm r1)
        unfold meta3Mem; fperm r2
      exact hNext sbBs m10s hD4' hsbEq65 (hGetSb0.trans hsb0Eq) hCertGe64 (by omega) hm10s'
        fun a => (hdom10 a).trans (hdom10s a)

/-- Step 1 stage: `bssl_cbs_init(&root, cert_der, cert_len)` + outer `cert_seq` (`0x30`) +
`root.len == 0` + `cert_seq.len <= cert_len` + `tbs_off = cert_len - cert_seq.len`. -/
private theorem wpRoInd_cert_root_seq_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pRoot pCs certPtr certLen : BitVec 64}
    {certDer : List UInt8} {Rest ROut R : Mem 64 → Prop} {m : Mem 64} {dDone : Cont [i32]}
    {next : Tup Val [i64] → Expr Val Cont rs}
    (hInit : Γ.Has "bssl_cbs_init" bsslCbsInitSpec)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hpRootNe : pRoot ≠ 0#64) (hpCsNe : pCs ≠ 0#64) (hc0 : certPtr ≠ 0#64)
    (hCertLen : certDer.length = certLen.toNat)
    (hm : (region pRoot 16 ⋆ region pCs 16 ⋆ Rest ⋆ ROut) m)
    (hWeakenROut : ∀ {mX : Mem 64} {p : BitVec 64} {bs : List UInt8},
      X509FrameBytesReadable ro mX R p bs → X509FrameBytesReadable ro mX ROut p bs)
    (hfb : X509FrameBytesReadable ro m R certPtr certDer)
    (hFail : ∀ m', (region pRoot 16 ⋆ region pCs 16 ⋆ Rest ⋆ ROut) m' →
      (match derGetTlv certDer 0x30 with | some (_, []) => False | _ => True) → dDone (0#32, ()) m')
    (hNext : ∀ (csBs : List UInt8) (m7 : Mem 64),
      derGetTlv certDer 0x30 = some (csBs, []) →
      (certDer.length - csBs.length = 2 ∨ certDer.length - csBs.length = 3 ∨
        certDer.length - csBs.length = 4) →
      csBs.length ≤ certDer.length →
      (region pRoot 16 ⋆ Eq (CBS.mk (certPtr + BitVec.ofNat 64 (certDer.length - csBs.length))
        (BitVec.ofNat 64 csBs.length) |>.At pCs) ⋆ Rest ⋆ ROut) m7 →
      (∀ a, a ∈ m ↔ a ∈ m7) →
      X509FrameBytesReadable ro m7 R
        (certPtr + BitVec.ofNat 64 (certDer.length - csBs.length)) csBs →
      wpRoInd ro Γ Ψ Q X (next (BitVec.ofNat 64 (certDer.length - csBs.length), ())) m7) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64]) (bs := []) "bssl_cbs_init"
         (Arg.var pRoot, Arg.var certPtr, Arg.var certLen, ()) fun _ =>
       .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 48#32, ()) } fun tg =>
       .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
         (Arg.var pRoot, Arg.var tg.fst, Arg.var pCs, ()) fun r1 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
       .jnz (Arg.var ok1.fst)
         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pRoot, Arg.imm 8#64, ()) } fun rlp =>
          .load i64 (Arg.var rlp.fst) fun rl =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var rl, Arg.imm 0#64, ()) } fun rn0 =>
          .jnz (Arg.var rn0.fst) (.jump dDone (Arg.imm 0#32, ()))
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pCs, Arg.imm 8#64, ()) } fun clp =>
             .load i64 (Arg.var clp.fst) fun cl =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                     args := (Arg.var cl, Arg.var certLen, ()) } fun gt =>
             .jnz (Arg.var gt.fst) (.jump dDone (Arg.imm 0#32, ()))
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pCs, Arg.imm 8#64, ()) } fun clp2 =>
                .load i64 (Arg.var clp2.fst) fun cl2 =>
                .let_ { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.var certLen, Arg.var cl2, ()) } next)))
         (.jump dDone (Arg.imm 0#32, ()))) m := by
  refine wpRoInd_call_cbs_init hInit (by fperm hm) fun m6 hm6 hdom6 => ?_
  have hfb6 := frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom6)
  refine wpRoInd_call_der_u32_jnz hDer hpRootNe hpCsNe hc0 hCertLen (by fperm hm6)
    (frameBytesReadable_weaken_R (hWeakenROut hfb6) fun _ hmr => ⟨Rest, by fperm hmr⟩) ?_ ?_
  · intro hN
    exact hFail m6 (by have r := cbs_At_to_region (p := pRoot) (by fperm hm6); fperm r)
      (by have h30 : derGetTlv certDer 0x30 = none := hN; simp [h30])
  · intro csBs rRem m7 hD1 hhdr1 hsum1 _ _ hm7 hdom7 _ _
    let hdr1 := certDer.length - (csBs.length + rRem.length)
    let cRoot' : CBS :=
      { data := certPtr + BitVec.ofNat 64 hdr1 + BitVec.ofNat 64 csBs.length,
        len := BitVec.ofNat 64 rRem.length }
    let cCs : CBS :=
      { data := certPtr + BitVec.ofNat 64 hdr1, len := BitVec.ofNat 64 csBs.length }
    have hm7RootR : (region pRoot 16 ⋆ Eq (cCs.At pCs) ⋆ Rest ⋆ ROut) m7 := by
      have r := cbs_At_to_region (p := pRoot) (by fperm hm7); fperm r
    refine ⟨cRoot'.len, load_cbs_len_ro (p := pRoot) (by fperm hm7), ?_⟩
    cases rRem with
    | cons bR rR =>
      have hNe0 : (cRoot'.len != 0#64) = true := by
        rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
        have hlt : (bR :: rR).length < 2 ^ 64 := by have := certLen.isLt; omega
        simp only [cRoot', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
      exact ⟨fun _ => hFail m7 (by have r := cbs_At_to_region (p := pCs) (by fperm hm7RootR)
                                   fperm r)
          (by have h30 : derGetTlv certDer 0x30 = some (csBs, bR :: rR) := hD1; simp [h30]),
        fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
    | nil =>
      have hEq0 : (cRoot'.len != 0#64) = false := by simp [cRoot']
      refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
      have hD1' : derGetTlv certDer 0x30 = some (csBs, []) := hD1
      have hCsLen : csBs.length = cCs.len.toNat := by
        simp [cCs, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega : csBs.length < 2 ^ 64)]
      refine ⟨cCs.len, load_cbs_len_ro (p := pCs) (by fperm hm7RootR), ?_⟩
      have hNotGt : certLen.ult cCs.len = false := by
        simp only [BitVec.ult, ← hCsLen, ← hCertLen, decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hNotGt.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨cCs.len, load_cbs_len_ro (p := pCs) (by fperm hm7RootR), ?_⟩
      refine wpRoInd_let_sub ?_
      have hTbsOffBv : certLen - cCs.len = BitVec.ofNat 64 (certDer.length - csBs.length) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, ← hCsLen, ← hCertLen]; omega),
          ← hCsLen, ← hCertLen, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega)]
      rw [hTbsOffBv]
      have hhdr1' : certDer.length - csBs.length = 2 ∨ certDer.length - csBs.length = 3 ∨
          certDer.length - csBs.length = 4 := by
        simpa only [List.length_nil, Nat.add_zero] using hhdr1
      have hfbCs7 : X509FrameBytesReadable ro m7 R
          (certPtr + BitVec.ofNat 64 (certDer.length - csBs.length)) csBs := by
        have h := frameBytesReadable_slice
          (frameBytesReadable_ro_inter hfb6 (mem_inter_ro_of_same_dom hdom7))
          (off := certDer.length - csBs.length) (len := csBs.length) (by omega)
          (hCertLen ▸ Nat.le_of_lt certLen.isLt)
        have hEqH : hdr1 = certDer.length - csBs.length := by
          simp [hdr1]
        rw [← hEqH] at h ⊢; exact (derGetTlv_some_slice hD1).2.2.1.symm ▸ h
      have hm7' : (region pRoot 16 ⋆ Eq (CBS.mk
          (certPtr + BitVec.ofNat 64 (certDer.length - csBs.length))
          (BitVec.ofNat 64 csBs.length) |>.At pCs) ⋆ Rest ⋆ ROut) m7 := by
        have hEqH : hdr1 = certDer.length - csBs.length := by simp [hdr1]
        dsimp only [cCs] at hm7RootR; rw [hEqH] at hm7RootR; exact hm7RootR
      exact hNext csBs m7 hD1' hhdr1' (by omega) hm7' (fun a => (hdom6 a).trans (hdom7 a)) hfbCs7

/-- Step 3 stage: parse `sig_alg` (`0x30`) from `cert_seq` and verify `asym_is_ed25519_alg_seq`. -/
private theorem wpRoInd_cert_sigalg_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pCs pSa certPtr : BitVec 64}
    {tbsEnd certLen : Nat} {cs1 : List UInt8} {Rest ROut R : Mem 64 → Prop} {m : Mem 64}
    {dDone : Cont [i32]} {next : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hAlg : Γ.Has "asym_is_ed25519_alg_seq" (asymIsEd25519AlgSeqSpec ro))
    (hpCsNe : pCs ≠ 0#64) (hpSaNe : pSa ≠ 0#64) (hc0 : certPtr ≠ 0#64)
    (hNull : x509NullReserved ro m) (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndEq : tbsEnd + cs1.length = certLen)
    (hm : (Eq (({ data := certPtr + BitVec.ofNat 64 tbsEnd,
                  len := BitVec.ofNat 64 cs1.length } : CBS).At pCs) ⋆
           region pSa 16 ⋆ Rest ⋆ ROut) m)
    (hWeakenROut : ∀ {mX : Mem 64} {p : BitVec 64} {bs : List UInt8},
      X509FrameBytesReadable ro mX R p bs → X509FrameBytesReadable ro mX ROut p bs)
    (hfb : X509FrameBytesReadable ro m R (certPtr + BitVec.ofNat 64 tbsEnd) cs1)
    (hFail : ∀ m', (region pCs 16 ⋆ region pSa 16 ⋆ Rest ⋆ ROut) m' →
      (match derGetTlv cs1 0x30 with
       | none => True | some (saBs, _) => isEd25519AlgSeq saBs = false) → dDone (0#32, ()) m')
    (hNext : ∀ (saBs cs2 : List UInt8) (m9 : Mem 64),
      derGetTlv cs1 0x30 = some (saBs, cs2) → isEd25519AlgSeq saBs = true →
      cs2.length ≤ cs1.length →
      (Eq (({ data := certPtr + BitVec.ofNat 64 (certLen - cs2.length),
              len := BitVec.ofNat 64 cs2.length } : CBS).At pCs) ⋆
        region pSa 16 ⋆ Rest ⋆ ROut) m9 →
      (∀ a, a ∈ m ↔ a ∈ m9) →
      X509FrameBytesReadable ro m9 R (certPtr + BitVec.ofNat 64 (certLen - cs2.length)) cs2 →
      wpRoInd ro Γ Ψ Q X next m9) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 48#32, ()) } fun tg =>
       .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
         (Arg.var pCs, Arg.var tg.fst, Arg.var pSa, ()) fun r1 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
       .jnz (Arg.var ok1.fst)
         (.load i64 (Arg.var pSa) fun alo =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pSa, Arg.imm 8#64, ()) } fun ahp =>
          .load i64 (Arg.var ahp.fst) fun ahi =>
          .call (as := [i64, i64]) (bs := [i32]) "asym_is_ed25519_alg_seq"
            (Arg.var alo, Arg.var ahi, ()) fun r2 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
          .jnz (Arg.var ok2.fst) next (.jump dDone (Arg.imm 0#32, ())))
         (.jump dDone (Arg.imm 0#32, ()))) m := by
  let cCs1 : CBS :=
    { data := certPtr + BitVec.ofNat 64 tbsEnd, len := BitVec.ofNat 64 cs1.length }
  have hCs1Ne := ptr_add_ne_zero hc0 hCertNW (off := tbsEnd) (by omega)
  have hCs1Len : cs1.length = cCs1.len.toNat := by
    simp [cCs1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cs1.length < 2 ^ 64)]
  refine wpRoInd_call_der_u32_jnz hDer hpCsNe hpSaNe hCs1Ne hCs1Len (by fperm hm)
    (frameBytesReadable_weaken_R (hWeakenROut hfb) fun _ hmr => ⟨Rest, by fperm hmr⟩) ?_ ?_
  · intro hN
    exact hFail m (by have r := cbs_At_to_region (p := pCs) (by fperm hm); fperm r)
      (by have h30 : derGetTlv cs1 0x30 = none := hN; simp [h30])
  · intro saBs cs2 m9 hD3 hhdr3 hsum3 _ _ hm9 hdom9 _ _
    let hdr3 := cs1.length - (saBs.length + cs2.length)
    let cCs2 : CBS :=
      { data := cCs1.data + BitVec.ofNat 64 hdr3 + BitVec.ofNat 64 saBs.length,
        len := BitVec.ofNat 64 cs2.length }
    let cSa : CBS :=
      { data := cCs1.data + BitVec.ofNat 64 hdr3, len := BitVec.ofNat 64 saBs.length }
    have hD3' : derGetTlv cs1 0x30 = some (saBs, cs2) := hD3
    have hfbCs19 := frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom9)
    have hfbSa9 : X509FrameBytesReadable ro m9 R cSa.data saBs := by
      have h := frameBytesReadable_slice hfbCs19 (off := hdr3) (len := saBs.length)
        (by omega) (by omega)
      exact (derGetTlv_some_slice hD3).2.2.1.symm ▸ h
    have hfbCs29 : X509FrameBytesReadable ro m9 R cCs2.data cs2 := by
      have h := frameBytesReadable_slice hfbCs19 (off := hdr3 + saBs.length) (len := cs2.length)
        (by omega) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      rw [List.take_of_length_le (by simp [List.length_drop, hdr3]; omega)] at h
      exact (derGetTlv_some_slice hD3).2.2.2.symm ▸ h
    have hNull9 := nullReserved_of_same_dom hdom9 hNull
    have hCs1NW := ptr_add_no_wrap hCertNW (off := tbsEnd) (sub := cs1.length) (by omega)
    have hSaNe := ptr_add_ne_zero hCs1Ne hCs1NW (off := hdr3) (by omega)
    have hSaLen : saBs.length = cSa.len.toNat := by
      simp [cSa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : saBs.length < 2 ^ 64)]
    have hBrSa : BytesReadable ro m9 cSa.data saBs :=
      bytesReadable_of_frame (by fperm hm9 : (_ ⋆ ROut) m9) (hWeakenROut hfbSa9)
    refine wpRoInd_call_alg_ptr_jnz hAlg hSaNe hNull9 hSaLen (by fperm hm9) hBrSa ?_ ?_
    · intro hSaOk
      have hCs2Ptr : cCs2.data = certPtr + BitVec.ofNat 64 (certLen - cs2.length) := by
        dsimp only [cCs2, cCs1]; rw [BitVec.add_assoc, BitVec.add_assoc,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega
      have hm9R : (Eq (CBS.mk (certPtr + BitVec.ofNat 64 (certLen - cs2.length))
          (BitVec.ofNat 64 cs2.length) |>.At pCs) ⋆ region pSa 16 ⋆ Rest ⋆ ROut) m9 := by
        have r := cbs_At_to_region (p := pSa) (by fperm hm9)
        have hP : cCs1.data + BitVec.ofNat 64 hdr3 + BitVec.ofNat 64 saBs.length =
            certPtr + BitVec.ofNat 64 (certLen - cs2.length) := hCs2Ptr
        rw [hP] at r; fperm r
      exact hNext saBs cs2 m9 hD3' hSaOk (by omega) hm9R hdom9 (hCs2Ptr ▸ hfbCs29)
    · intro hSaBad
      exact hFail m9
        (by have r1 := cbs_At_to_region (p := pSa) (by fperm hm9)
            have r2 := cbs_At_to_region (p := pCs) (by fperm r1); fperm r2)
        (by simp [hD3', hSaBad])

/-- Canonical FrameCalc V2.9 WP proof for `asym_extract_ed25519_cert_impl`. -/
public theorem asym_extract_ed25519_cert_impl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "bssl_cbs_init" bsslCbsInitSpec)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hAlg : Γ.Has "asym_is_ed25519_alg_seq" (asymIsEd25519AlgSeqSpec ro))
    (hInt : Γ.Has "asym_is_valid_der_integer" (asymIsValidDerIntegerSpec ro))
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro))
    (hTime : Γ.Has "asym_check_der_time" (asymCheckDerTimeSpec ro))
    (hLe : Γ.Has "asym_time14_le" (asymTime14LeSpec ro))
    (hExt : Γ.Has "asym_check_v3_extensions" (asymCheckV3ExtensionsSpec ro))
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, asymExtractEd25519CertImplSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_extract_ed25519_cert_impl_body a m Q X := by
  rintro ⟨certPtr, certLen, metaPtr, outPubPtr, certMode, depthBelow, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_extract_ed25519_cert_impl_body
  dsimp only [asymExtractEd25519CertImplSpec] at hspec
  by_cases hc0 : certPtr = 0#64
  · subst hc0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hc0 ?_
  by_cases ho0 : outPubPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr (Or.inr rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne ho0 ?_
  by_cases hm0p : metaPtr = 0#64
  · subst hm0p; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hm0p ?_
  rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hc0 h; exact hm0p h; exact ho0 h)]
    at hspec
  obtain ⟨hNull0, certDer, R, hCertLen, hCertNW, hMatch⟩ := hspec
  let ROut : Mem 64 → Prop :=
    match extractEd25519CertFull certDer certMode.toNat depthBelow.toNat with
    | none => R | some _ => region outPubPtr 32 ⋆ R
  obtain ⟨hmMeta0, hfb0⟩ :
      (region metaPtr 24 ⋆ ROut) m ∧ X509FrameBytesReadable ro m R certPtr certDer := by
    cases hE : extractEd25519CertFull certDer certMode.toNat depthBelow.toNat with
    | none => rw [hE] at hMatch; dsimp only [ROut]; rw [hE]; exact ⟨hMatch.1, hMatch.2.1⟩
    | some _ => rw [hE] at hMatch; dsimp only [ROut]; rw [hE]; exact ⟨by fperm hMatch.1, hMatch.2.1⟩
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pRoot m1 hm1 hDisj1 hNull1 dRoot hdRoot => ?_
  obtain ⟨hNull1', hpRootNe⟩ := hNull1 hNull0
  refine wpRoInd_sa_cbs_zero (H := Eq m1) rfl fun pCs m2 hm2 hDisj2 hNull2 dCs hdCs => ?_
  obtain ⟨hNull2', hpCsNe⟩ := hNull2 hNull1'
  refine wpRoInd_sa_cbs_zero (H := Eq m2) rfl fun pTbs m3 hm3 hDisj3 hNull3 dTbs hdTbs => ?_
  obtain ⟨hNull3', hpTbsNe⟩ := hNull3 hNull2'
  refine wpRoInd_sa_cbs_zero (H := Eq m3) rfl fun pSa m4 hm4 hDisj4 hNull4 dSa hdSa => ?_
  obtain ⟨hNull4', hpSaNe⟩ := hNull4 hNull3'
  refine wpRoInd_sa_cbs_zero (H := Eq m4) rfl fun pSb m5 hm5 hDisj5 hNull5 dSb hdSb => ?_
  obtain ⟨hNull5', hpSbNe⟩ := hNull5 hNull4'
  have hm5S : (region pSb 16 ⋆ region pSa 16 ⋆ region pTbs 16 ⋆ region pCs 16 ⋆ region pRoot 16 ⋆
      region metaPtr 24 ⋆ ROut) m5 := by
    have h1 := sep_subst_eq_l (by fperm hm1) hmMeta0
    have h2 := sep_subst_eq_l (by fperm hm2) h1
    have h3 := sep_subst_eq_l (by fperm hm3) h2
    have h4 := sep_subst_eq_l (by fperm hm4) h3
    have h5 := sep_subst_eq_l (by fperm hm5) h4; fperm h5
  have hfb5 : X509FrameBytesReadable ro m5 R certPtr certDer :=
    frameBytesReadable_ro_inter hfb0 fun h => hDisj5 (hDisj4 (hDisj3 (hDisj2 (hDisj1 h))))
  have hWeakenROut : ∀ {mX : Mem 64} {p : BitVec 64} {bs : List UInt8},
      X509FrameBytesReadable ro mX R p bs → X509FrameBytesReadable ro mX ROut p bs :=
    fun h => frameBytesReadable_weaken_R h fun m' hmr => by
      dsimp only [ROut] at hmr
      cases hE : extractEd25519CertFull certDer certMode.toNat depthBelow.toNat with
      | none => rw [hE] at hmr; exact ⟨emp, by have h1 : (R ⋆ emp) m' := by rw [sep_emp]; exact hmr
                                               fperm h1⟩
      | some _ => rw [hE] at hmr; exact ⟨region outPubPtr 32, by fperm hmr⟩
  have hUnw5 : ∀ (rc : BitVec 32) (H' : Mem 64 → Prop) (mF : Mem 64),
      (H' ⋆ (region pSb 16 ⋆ region pCs 16 ⋆ region pSa 16 ⋆ region pRoot 16) ⋆
        region pTbs 16) mF → (∀ m', H' m' → Q (rc, ()) m') → dSb (rc, ()) mF :=
    fun rc H' mF hmF hq =>
      hdSb (rc, ()) mF (H' ⋆ region pSa 16 ⋆ region pTbs 16 ⋆ region pCs 16 ⋆ region pRoot 16)
        (by fperm hmF) fun _ u1 =>
      hdSa (rc, ()) _ (H' ⋆ region pTbs 16 ⋆ region pCs 16 ⋆ region pRoot 16) (by fperm u1)
        fun _ u2 =>
      hdTbs (rc, ()) _ (H' ⋆ region pCs 16 ⋆ region pRoot 16) (by fperm u2) fun _ u3 =>
      hdCs (rc, ()) _ (H' ⋆ region pRoot 16) (by fperm u3) fun _ u4 =>
      hdRoot (rc, ()) _ H' (by fperm u4) hq
  have hFail5 : ∀ mF, (region pSb 16 ⋆ region pSa 16 ⋆ region pTbs 16 ⋆ region pCs 16 ⋆
      region pRoot 16 ⋆ region metaPtr 24 ⋆ ROut) mF →
      extractEd25519CertFull certDer certMode.toNat depthBelow.toNat = none →
      dSb (0#32, ()) mF := fun mF hmF hN => by
    have hEqR : ROut = R := by dsimp only [ROut]; rw [hN]
    rw [hEqR] at hmF; rw [hN] at hMatch
    exact hUnw5 0#32 (region metaPtr 24 ⋆ R) mF (by fperm hmF) hMatch.2.2
  -- 1. `bssl_cbs_init(&root, cert_der, cert_len)` & outer `cert_seq` (`0x30`)
  refine wpRoInd_cert_root_seq_stage hInit hDer hpRootNe hpCsNe hc0 hCertLen
    (by fperm hm5S : (region pRoot 16 ⋆ region pCs 16 ⋆ (region pSb 16 ⋆ region pSa 16 ⋆
      region pTbs 16 ⋆ region metaPtr 24) ⋆ ROut) m5) hWeakenROut hfb5 ?_ ?_
  · intro mF hmF hCond
    refine hFail5 mF (by fperm hmF) ?_
    cases hD1 : derGetTlv certDer 0x30 with
    | none => simp [extractEd25519CertFull, hD1]
    | some p =>
      rcases p with ⟨cs, rem⟩; cases rem with
      | nil => rw [hD1] at hCond; exact False.elim hCond
      | cons _ _ => simp [extractEd25519CertFull, hD1]
  · intro csBs m7 hD1' hhdr1 hCsLe hm7RootR hdom57 hfbCs7
    let tbsOff := certDer.length - csBs.length
    let cCs : CBS :=
      { data := certPtr + BitVec.ofNat 64 tbsOff, len := BitVec.ofNat 64 csBs.length }
    have hCsLen : csBs.length = cCs.len.toNat := by
      simp [cCs, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := certLen.isLt; omega : csBs.length < 2 ^ 64)]
    have hCsNe := ptr_add_ne_zero hc0 hCertNW (off := tbsOff) (by omega)
    -- 2. `tbs` (`0x30`), `tbs_end`, `out_meta3[0..1]`
    refine wpRoInd_call_der_u32_jnz hDer hpCsNe hpTbsNe hCsNe hCsLen (by fperm hm7RootR)
      (frameBytesReadable_weaken_R (hWeakenROut hfbCs7) fun _ hmr =>
        ⟨region pRoot 16 ⋆ region pSb 16 ⋆ region pSa 16 ⋆ region metaPtr 24, by fperm hmr⟩) ?_ ?_
    · intro hN
      exact hFail5 m7 (by have r := cbs_At_to_region (p := pCs) (by fperm hm7RootR); fperm r)
        (by have h30 : derGetTlv csBs 0x30 = none := hN
            simp [extractEd25519CertFull, hD1', show ¬(csBs.length > certDer.length) by omega,
              h30])
    · intro tbs0 cs1 m8 hD2 hhdr2 hsum2 _ _ hm8 hdom8 _ _
      let hdr2 := csBs.length - (tbs0.length + cs1.length)
      let tbsEnd := certDer.length - cs1.length
      have hPtrTbs0 : cCs.data + BitVec.ofNat 64 hdr2 =
          certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length) := by
        dsimp only [cCs, tbsEnd, tbsOff, hdr2]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2; omega
      have hPtrCs1 : cCs.data + BitVec.ofNat 64 hdr2 + BitVec.ofNat 64 tbs0.length =
          certPtr + BitVec.ofNat 64 tbsEnd := by
        rw [hPtrTbs0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      let cTbs0 : CBS :=
        { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length),
          len := BitVec.ofNat 64 tbs0.length }
      let cCs1 : CBS :=
        { data := certPtr + BitVec.ofNat 64 tbsEnd, len := BitVec.ofNat 64 cs1.length }
      have hm8' : (Eq (cCs1.At pCs) ⋆ Eq (cTbs0.At pTbs) ⋆ region pRoot 16 ⋆ region pSb 16 ⋆
          region pSa 16 ⋆ region metaPtr 24 ⋆ ROut) m8 := by
        rw [hPtrCs1, hPtrTbs0] at hm8; fperm hm8
      have hCs1Len : cs1.length = cCs1.len.toNat := by
        simp [cCs1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega : cs1.length < 2 ^ 64)]
      refine ⟨cCs1.len, load_cbs_len_ro (p := pCs) (by fperm hm8'), ?_⟩
      have hTbsEndBv : certLen - cCs1.len = BitVec.ofNat 64 tbsEnd := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, ← hCs1Len, ← hCertLen]; omega),
          ← hCs1Len, ← hCertLen, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega)]
      have hEndGt : (certLen - cCs1.len).ule (BitVec.ofNat 64 tbsOff) = false := by
        rw [hTbsEndBv]
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega : tbsEnd < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega : tbsOff < 2 ^ 64),
          decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hEndGt.symm.trans ht) (by decide), fun _ => ?_⟩
      obtain ⟨mv0, mv1, mv2, hm8Meta⟩ := region_to_meta3Mem (p := metaPtr) (by fperm hm8')
      unfold meta3Mem at hm8Meta
      refine wpRoInd_store_meta_idx (idx := 0#32) (off := 0#64) (by decide)
        (by rw [BitVec.add_zero]; fperm hm8Meta : (cell64 (metaPtr + 0#64) mv0 ⋆
          (cell64 (metaPtr + 8#64) mv1 ⋆ cell64 (metaPtr + 16#64) mv2 ⋆ Eq (cCs1.At pCs) ⋆
            Eq (cTbs0.At pTbs) ⋆ region pRoot 16 ⋆ region pSb 16 ⋆ region pSa 16 ⋆ ROut)) m8)
        fun m8a hm8a hdom8a => ?_
      refine wpRoInd_store_meta1_sub (by fperm hm8a) fun m8s hm8b hdom8b => ?_
      have hTbsLenBv : (certLen - cCs1.len) - BitVec.ofNat 64 tbsOff =
          BitVec.ofNat 64 (tbsEnd - tbsOff) := by
        rw [hTbsEndBv]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by
          simp only [BitVec.le_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := certLen.isLt; omega : tbsEnd < 2 ^ 64),
            Nat.mod_eq_of_lt (by have := certLen.isLt; omega : tbsOff < 2 ^ 64)]; omega)]
        simp [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega : tbsEnd < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega : tbsOff < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega : tbsEnd - tbsOff < 2 ^ 64)]
      have hm8s : (Eq (cCs1.At pCs) ⋆ region pSa 16 ⋆
          (Eq (cTbs0.At pTbs) ⋆ region pRoot 16 ⋆ region pSb 16 ⋆
            cell64 metaPtr (BitVec.ofNat 64 tbsOff) ⋆
            cell64 (metaPtr + 8#64) (BitVec.ofNat 64 (tbsEnd - tbsOff)) ⋆
            cell64 (metaPtr + 16#64) mv2) ⋆ ROut) m8s := by
        dsimp only [Arg.val, lift2, i64] at hm8b
        rw [BitVec.add_zero, hTbsLenBv] at hm8b; fperm hm8b
      have hdom8s : ∀ a, a ∈ m8 ↔ a ∈ m8s := fun a => (hdom8a a).trans (hdom8b a)
      have hNull8s := nullReserved_of_same_dom
        (fun a => (hdom57 a).trans ((hdom8 a).trans (hdom8s a))) hNull5'
      have hfbCs8s := frameBytesReadable_ro_inter hfbCs7
        (mem_inter_ro_of_same_dom fun a => (hdom8 a).trans (hdom8s a))
      have hfbTbs08s : X509FrameBytesReadable ro m8s R cTbs0.data tbs0 := by
        have h := frameBytesReadable_slice hfbCs8s (off := hdr2) (len := tbs0.length)
          (by omega) (by have := certLen.isLt; omega)
        rw [hPtrTbs0] at h; exact (derGetTlv_some_slice hD2).2.2.1.symm ▸ h
      have hfbCs18s : X509FrameBytesReadable ro m8s R cCs1.data cs1 := by
        have h := frameBytesReadable_slice hfbCs8s (off := hdr2 + tbs0.length) (len := cs1.length)
          (by omega) (by have := certLen.isLt; omega)
        have hP : cCs.data + BitVec.ofNat 64 (hdr2 + tbs0.length) = cCs1.data := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrCs1]
        rw [hP, List.take_of_length_le (by simp [List.length_drop, hdr2]; omega)] at h
        exact (derGetTlv_some_slice hD2).2.2.2.symm ▸ h
      have hD2' : derGetTlv csBs 0x30 = some (tbs0, cs1) := hD2
      -- 3. `sig_alg` (`0x30`) + `asym_is_ed25519_alg_seq`
      refine wpRoInd_cert_sigalg_stage hDer hAlg hpCsNe hpSaNe hc0 hNull8s hCertNW (by omega)
        hm8s hWeakenROut hfbCs18s ?_ ?_
      · intro mF hmF hCond
        have hmR := meta3Mem_to_region (p := metaPtr) (m0 := BitVec.ofNat 64 tbsOff)
          (m1 := BitVec.ofNat 64 (tbsEnd - tbsOff)) (m2 := mv2) (by unfold meta3Mem; fperm hmF)
        refine hFail5 mF (by have r := cbs_At_to_region (p := pTbs) (by fperm hmR); fperm r) ?_
        cases hD3 : derGetTlv cs1 0x30 with
        | none =>
          simp [extractEd25519CertFull, hD1', show ¬(csBs.length > certDer.length) by omega,
            hD2', hD3]
        | some p =>
          rcases p with ⟨sa, c2⟩; rw [hD3] at hCond
          simp [extractEd25519CertFull, hD1', show ¬(csBs.length > certDer.length) by omega,
            hD2', hD3, hCond]
      · intro saBs cs2 m9 hD3' hSaOk hCs2Le hm9SaR hdom9 hfbCs29
        have hNull9 := nullReserved_of_same_dom hdom9 hNull8s
        -- 4. `sig_bits` (`0x03`), `sig_off`, `out_meta3[2]`
        refine wpRoInd_cert_sigbits_stage hDer hpCsNe hpSbNe hc0 hCertLen hCertNW (by omega)
          (by omega) hTbsEndBv (by fperm hm9SaR : (Eq _ ⋆ region pSb 16 ⋆
            cell64 metaPtr (BitVec.ofNat 64 tbsOff) ⋆
            cell64 (metaPtr + 8#64) (BitVec.ofNat 64 (tbsEnd - tbsOff)) ⋆
            cell64 (metaPtr + 16#64) mv2 ⋆
            (Eq (cTbs0.At pTbs) ⋆ region pSa 16 ⋆ region pRoot 16) ⋆ ROut) m9)
          hWeakenROut hfbCs29 ?_ ?_
        · intro mF hmF hCond
          have r := cbs_At_to_region (p := pTbs) (by fperm hmF)
          refine hFail5 mF (by fperm r) ?_
          cases hD4c : derGetTlv cs2 0x03 with
          | none =>
            simp [extractEd25519CertFull, hD1', show ¬(csBs.length > certDer.length) by omega,
              hD2', hD3', hSaOk, hD4c]
          | some p =>
            rcases p with ⟨sbBs, cs3⟩; cases cs3 with
            | cons _ _ =>
              simp [extractEd25519CertFull, hD1', show ¬(csBs.length > certDer.length) by omega,
                hD2', hD3', hSaOk, hD4c]
            | nil =>
              rw [hD4c] at hCond; dsimp only at hCond
              rcases hCond with h65 | h0
              · simp [extractEd25519CertFull, hD1',
                  show ¬(csBs.length > certDer.length) by omega, hD2', hD3', hSaOk, hD4c, h65]
              · unfold extractEd25519CertFull
                simp only [hD1', show ¬(csBs.length > certDer.length) by omega, decide_false,
                  Bool.false_eq_true, ↓reduceIte, hD2', hD3', hSaOk, Bool.not_true, hD4c]
                rw [show (sbBs.getD 0 1 != 0) = true from bne_iff_ne.mpr h0]; simp
        · intro sbBs m10s hD4' hsbEq65 hGetSb0 hCertGe64 hSigGeEnd hm10s' hdom10s
          let sigOff := certDer.length - 64
          let F0 : Mem 64 → Prop :=
            region pSb 16 ⋆ region pCs 16 ⋆ region pSa 16 ⋆ region pRoot 16
          let Meta : Mem 64 → Prop := meta3Mem metaPtr (BitVec.ofNat 64 tbsOff)
            (BitVec.ofNat 64 (tbsEnd - tbsOff)) (BitVec.ofNat 64 sigOff)
          let M : Mem 64 → Prop := Meta ⋆ ROut
          have hWeakenM : ∀ mX, M mX → ∃ P, (P ⋆ R) mX := fun mX hMX => by
            obtain ⟨mR, hmSplit, hRO⟩ := sep_exists_split (by fperm hMX : (ROut ⋆ Meta) mX)
            dsimp only [ROut] at hRO
            cases hE : extractEd25519CertFull certDer certMode.toNat depthBelow.toNat with
            | none =>
              rw [hE] at hRO
              exact ⟨Meta, by have h := sep_subst_eq_l (by fperm hmSplit) hRO; fperm h⟩
            | some _ =>
              rw [hE] at hRO
              exact ⟨Meta ⋆ region outPubPtr 32,
                by have h := sep_subst_eq_l (by fperm hmSplit) hRO; fperm h⟩
          have hFail0 : ∀ mX, (region pTbs 16 ⋆ F0 ⋆ M) mX →
              tbsBodyStep tbs0 certMode.toNat depthBelow.toNat = none →
              dSb (0#32, ()) mX := fun mX hmX hN =>
            hFail5 mX (by have r := meta3Mem_to_region (by fperm hmX); fperm r)
              (by rw [extractEd25519CertFull_eq_tbsBody hD1' (by omega) hD2' (by omega) hD3'
                    hSaOk hD4' hsbEq65 hGetSb0 hCertGe64 hSigGeEnd, hN]; rfl)
          have hNull10s := nullReserved_of_same_dom hdom10s hNull9
          have hfbTbs010s : X509FrameBytesReadable ro m10s R cTbs0.data tbs0 :=
            frameBytesReadable_ro_inter hfbTbs08s
              (mem_inter_ro_of_same_dom fun a => (hdom9 a).trans (hdom10s a))
          have hExtFromTbs0 := extractEd25519CertFull_eq_tbsBody (certMode := certMode.toNat)
            (depthBelow := depthBelow.toNat) hD1' (by omega) hD2' (by omega) hD3' hSaOk hD4'
            hsbEq65 hGetSb0 hCertGe64 hSigGeEnd
          -- 5. Optional `[0]` version join
          refine wpRoInd_join_group (fun (ver8, ()) m11 =>
              ∃ (ver : Nat) (tbs1 : List UInt8),
                ver8 = BitVec.ofNat 8 ver ∧ ver ≤ 2 ∧ tbs1.length ≤ tbs0.length ∧
                tbsVerValStep tbs0 = some (ver, tbs1) ∧ x509NullReserved ro m11 ∧
                (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length),
                        len := BitVec.ofNat 64 tbs1.length } : CBS).At pTbs) ⋆ F0 ⋆ M) m11 ∧
                X509FrameBytesReadable ro m11 R
                  (certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length)) tbs1) ?_ ?_
          · rintro _ ⟨ver8, ⟨⟩⟩ m11 ⟨ver, tbs1, rfl, hVerLe, h1Le, hVerS, hNull11, hm11, hfb11⟩
            have hVerNat : (BitVec.ofNat 8 ver).toNat = ver := by
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ver < 256)]
            -- 6-7. `serial` + `tbs_sig_alg`
            refine wpRoInd_cert_serial_tsa_stage hDer hInt hAlg hpTbsNe hNull11 hc0 hCertNW
              (by omega) (by omega) hm11 hWeakenM hfb11 ?_ ?_
            · intro mX hmX hCond
              refine hFail0 mX hmX ?_
              unfold tbsBodyStep; rw [hVerS]; dsimp only
              cases hS : derGetTlv tbs1 0x02 with
              | none => rfl
              | some p =>
                rcases p with ⟨s, t2⟩; rw [hS] at hCond; dsimp only at hCond ⊢
                cases hV : derIntegerValid s false
                · rfl
                · rw [hV] at hCond
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCond ⊢
                  cases hT : derGetTlv t2 0x30 with
                  | none => rfl
                  | some q => rcases q with ⟨ta, t3⟩; rw [hT] at hCond; simp [hCond]
            · intro _ _ dTsa serBs tbs2 tsaBs tbs3 mD F1 hDSer' hIntV hDTsa' hTsaOk h3Le
                hNullD hmD hfbD hUnw1
              have hFail1 : ∀ mX, (region pTbs 16 ⋆ F1 ⋆ M) mX →
                  tbsBodyStep tbs0 certMode.toNat depthBelow.toNat = none →
                  dTsa (0#32, ()) mX := fun mX hmX hN =>
                hUnw1 0#32 (region pTbs 16 ⋆ M) mX (by fperm hmX) fun m' hm' =>
                  hFail0 m' (by fperm hm') hN
              -- 8. `issuer` + CA non-empty check
              refine wpRoInd_cert_name_stage hDer hName hpTbsNe hNullD hc0 hCertNW (by omega)
                (by omega) hmD hWeakenM hfbD ?_ ?_
              · intro mX hmX hCond
                refine hFail1 mX hmX ?_
                simp only [tbsBodyStep, hVerS, hDSer', hIntV, hDTsa', hTsaOk, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte]
                cases hI : derGetTlv tbs3 0x30 with
                | none => rfl
                | some p => rcases p with ⟨iss, t4⟩; rw [hI] at hCond; simp [hCond]
              · intro _ _ dIss issBs tbs4 mF F2 hDIss' hIssOk hIssCaOk h4Le hNullF hmF hfbF
                  hUnw2
                have hFail2 : ∀ mX, (region pTbs 16 ⋆ F2 ⋆ M) mX →
                    tbsBodyStep tbs0 certMode.toNat depthBelow.toNat = none →
                    dIss (0#32, ()) mX := fun mX hmX hN =>
                  hUnw2 0#32 (region pTbs 16 ⋆ M) mX (by fperm hmX) fun m' hm' =>
                    hFail1 m' (by fperm hm') hN
                -- 9. `validity` + `nb14`/`na14` + `asym_time14_le`
                refine wpRoInd_cert_val_stage hDer hTime hLe hpTbsNe hNullF hc0 hCertNW
                  (by omega) (by omega) hmF hWeakenM hfbF ?_ ?_
                · intro mX hmX hCond
                  refine hFail2 mX hmX ?_
                  simp only [tbsBodyStep, hVerS, hDSer', hIntV, hDTsa', hTsaOk, hDIss',
                    hIssOk, hIssCaOk, Bool.not_true, Bool.or_self, Bool.false_eq_true,
                    ↓reduceIte]
                  cases hV : derGetTlv tbs4 0x30 with
                  | none => rfl
                  | some p =>
                    rcases p with ⟨vb, t5⟩; rw [hV] at hCond; dsimp only at hCond ⊢
                    cases hT1 : parseDerTime14 vb with
                    | none => rfl
                    | some q =>
                      rcases q with ⟨nb, v1⟩; rw [hT1] at hCond; dsimp only at hCond ⊢
                      cases hT2 : parseDerTime14 v1 with
                      | none => rfl
                      | some r =>
                        rcases r with ⟨na, v2⟩; cases v2 with
                        | cons _ _ => rfl
                        | nil => rw [hT2] at hCond; simp [hCond]
                · intro _ _ dNa valBs tbs5 nb14 val1 na14 mL F3 hDVal' hT1 hT2 hLeOk h5Le
                    hNullL hmL hfbL hUnw3
                  have hFail3 : ∀ mX, (region pTbs 16 ⋆ F3 ⋆ M) mX →
                      tbsBodyStep tbs0 certMode.toNat depthBelow.toNat = none →
                      dNa (0#32, ()) mX := fun mX hmX hN =>
                    hUnw3 0#32 (region pTbs 16 ⋆ M) mX (by fperm hmX) fun m' hm' =>
                      hFail2 m' (by fperm hm') hN
                  -- 10. `subject` + CA non-empty check
                  refine wpRoInd_cert_name_stage hDer hName hpTbsNe hNullL hc0 hCertNW
                    (by omega) (by omega) hmL hWeakenM hfbL ?_ ?_
                  · intro mX hmX hCond
                    refine hFail3 mX hmX ?_
                    simp only [tbsBodyStep, hVerS, hDSer', hIntV, hDTsa', hTsaOk, hDIss',
                      hIssOk, hIssCaOk, hDVal', hT1, hT2, hLeOk, Bool.not_true, Bool.or_self,
                      Bool.false_eq_true, ↓reduceIte]
                    cases hSu : derGetTlv tbs5 0x30 with
                    | none => rfl
                    | some p => rcases p with ⟨su, t6⟩; rw [hSu] at hCond; simp [hCond]
                  · intro _ _ dSubj subjBs tbs6 mN F4 hDSubj' hSubjOk hSubjCaOk h6Le hNullN
                      hmN hfbN hUnw4
                    have hSpkiEq : tbsBodyStep tbs0 certMode.toNat depthBelow.toNat =
                        certSpkiExtStep tbs6 (BitVec.ofNat 8 ver).toNat certMode.toNat
                          depthBelow.toNat := by
                      simp [tbsBodyStep, hVerS, hDSer', hIntV, hDTsa', hTsaOk, hDIss', hIssOk,
                        hIssCaOk, hDVal', hT1, hT2, hLeOk, hDSubj', hSubjOk, hSubjCaOk,
                        hVerNat]
                    have hROutEq : ROut =
                        match certSpkiExtStep tbs6 (BitVec.ofNat 8 ver).toNat certMode.toNat
                            depthBelow.toNat with
                        | none => R | some _ => region outPubPtr 32 ⋆ R := by
                      dsimp only [ROut]; rw [hExtFromTbs0, hSpkiEq]
                      cases certSpkiExtStep tbs6 (BitVec.ofNat 8 ver).toNat certMode.toNat
                        depthBelow.toNat <;> rfl
                    -- 11. `spki` + `asym_check_v3_extensions` + `bssl_memcpy_u8`
                    refine wpRoInd_cert_spki_stage (Rest := F4 ⋆ Meta) hDer hAlg hExt hCpy
                      hpTbsNe hNullN hc0 hCertNW (by omega) (by omega)
                      (by dsimp only [M] at hmN; rw [hROutEq] at hmN
                          dsimp only at hmN ⊢
                          cases hSE : certSpkiExtStep tbs6 (BitVec.ofNat 8 ver).toNat
                            certMode.toNat depthBelow.toNat <;>
                            (rw [hSE] at hmN; dsimp only at hmN ⊢; fperm hmN)) hfbN ?_ ?_
                    · intro m' hm' hN
                      have hBodyN : tbsBodyStep tbs0 certMode.toNat depthBelow.toNat = none :=
                        by rw [hSpkiEq, hN]
                      have hFullN : extractEd25519CertFull certDer certMode.toNat
                          depthBelow.toNat = none := by rw [hExtFromTbs0, hBodyN]; rfl
                      exact hUnw4 0#32 (region pTbs 16 ⋆ M) m'
                        (by dsimp only [M]; rw [show ROut = R by dsimp only [ROut]; rw [hFullN]]
                            fperm hm')
                        fun m'' hm'' => hFail3 m'' (by fperm hm'') hBodyN
                    · intro pub32 m' hS hm'
                      have hFullS : extractEd25519CertFull certDer certMode.toNat
                          depthBelow.toNat = some
                          { tbsOff := tbsOff, tbsLen := tbsEnd - tbsOff,
                            sigOff := sigOff, pub32 := pub32 } := by
                        rw [hExtFromTbs0, hSpkiEq, hS]; rfl
                      rw [hFullS] at hMatch
                      exact hUnw4 1#32 (region pTbs 16 ⋆ Meta ⋆ Eq (pub32.At outPubPtr) ⋆ R) m'
                        (by fperm hm') fun m1'' h1'' =>
                        hUnw3 1#32 (region pTbs 16 ⋆ Meta ⋆ Eq (pub32.At outPubPtr) ⋆ R) m1''
                          (by fperm h1'') fun m2'' h2'' =>
                        hUnw2 1#32 (region pTbs 16 ⋆ Meta ⋆ Eq (pub32.At outPubPtr) ⋆ R) m2''
                          (by fperm h2'') fun m3'' h3'' =>
                        hUnw1 1#32 (region pTbs 16 ⋆ Meta ⋆ Eq (pub32.At outPubPtr) ⋆ R) m3''
                          (by fperm h3'') fun m4'' h4'' =>
                        hUnw5 1#32 (Meta ⋆ Eq (pub32.At outPubPtr) ⋆ R) m4'' (by fperm h4'')
                          hMatch.2.2
          · intro JVer hJVer
            let OutSlot : Mem 64 → Prop :=
              match extractEd25519CertFull certDer certMode.toNat depthBelow.toNat with
              | none => emp | some _ => region outPubPtr 32
            have hROutIso : ∀ mX, ROut mX ↔ (OutSlot ⋆ R) mX := fun mX => by
              dsimp only [ROut, OutSlot]
              cases extractEd25519CertFull certDer certMode.toNat depthBelow.toNat
              · dsimp only
                exact ⟨fun h => by have h1 : (R ⋆ emp) mX := by rw [sep_emp]; exact h
                                   fperm h1,
                       fun h => by have h1 : (R ⋆ emp) mX := by fperm h
                                   rw [sep_emp] at h1; exact h1⟩
              · exact Iff.rfl
            have hSplitROut : ∀ (P : Mem 64 → Prop) mX, (P ⋆ ROut) mX ↔ (P ⋆ OutSlot ⋆ R) mX :=
              fun P mX => by
                constructor <;> intro h
                · obtain ⟨mR, hs, hR⟩ := sep_exists_split (by fperm h : (ROut ⋆ P) mX)
                  have h' := sep_subst_eq_l (by fperm hs) ((hROutIso mR).mp hR); fperm h'
                · obtain ⟨mR, hs, hR⟩ := sep_exists_split (by fperm h : ((OutSlot ⋆ R) ⋆ P) mX)
                  have h' := sep_subst_eq_l (by fperm hs) ((hROutIso mR).mpr hR); fperm h'
            refine wpRoInd_tbs_opt_ver_val hDer hpTbsNe hNull10s hc0 hCertNW (by omega)
              (by omega)
              (by have h := (hSplitROut (Eq (cTbs0.At pTbs) ⋆ F0 ⋆ Meta) m10s).mp
                    (by fperm hm10s')
                  fperm h : (Eq (cTbs0.At pTbs) ⋆ (F0 ⋆ Meta ⋆ OutSlot) ⋆ R) m10s)
              hfbTbs010s
              (fun m' hm' _ hN => hFail0 m'
                (by have h := (hSplitROut (region pTbs 16 ⋆ F0 ⋆ Meta) m').mpr (by fperm hm')
                    dsimp only [M]; fperm h)
                (by unfold tbsBodyStep; rw [hN]))
              (fun ver tbs1 m' hVerLe h1Le hm' hdom' hfb' hVerS =>
                hJVer (BitVec.ofNat 8 ver, ()) m'
                  ⟨ver, tbs1, rfl, hVerLe, h1Le, hVerS,
                    nullReserved_of_same_dom hdom' hNull10s,
                    by have h := (hSplitROut (Eq _ ⋆ F0 ⋆ Meta) m').mpr (by fperm hm')
                       dsimp only [M]; fperm h,
                    hfb'⟩)

#assert_std3 asym_extract_ed25519_cert_impl_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
