/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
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
# FrameCalc V2.9 WP Proof for `bssl_x509_dns_match_rfc6125`

Proves `bssl_x509_dns_match_rfc6125_wp` against `bsslX509DnsMatchRfc6125Spec ro`
(RFC 6125 §6.4.3 / BoringSSL `v3_utl.cc:equal_wildcard` DNS SAN hostname matching, calling
`asym_is_alnum` and `asym_ascii_eq_nocase`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-! ## 1. Pure Byte, List, & RFC 6125 Helper Lemmas -/

private theorem bv32_ofNat_eq_zext_u8 (k : Nat) (hk : k < 256) :
    BitVec.ofNat 32 k = BitVec.setWidth 32 (UInt8.ofNat k).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
    UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
  simp [UInt8.ofNat, UInt8.toNat, Nat.mod_eq_of_lt hk]

private theorem bv8_zext32_eq_nat (b : UInt8) (k : Nat) (hk : k < 256) :
    (BitVec.setWidth 32 b.toBitVec == BitVec.ofNat 32 k) = decide (b = UInt8.ofNat k) := by
  rw [bv32_ofNat_eq_zext_u8 k hk]
  by_cases h : b = UInt8.ofNat k
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq; exact h ((bv8_zext32_eq_iff b (UInt8.ofNat k)).mp heq)

private theorem bv8_zext32_ne_nat (b : UInt8) (k : Nat) (hk : k < 256) :
    (BitVec.setWidth 32 b.toBitVec != BitVec.ofNat 32 k) = decide (b ≠ UInt8.ofNat k) := by
  rw [bv32_ofNat_eq_zext_u8 k hk]
  by_cases h : b = UInt8.ofNat k
  · subst h; simp
  · rw [decide_eq_true h, bne_iff_ne]
    intro heq; exact h ((bv8_zext32_eq_iff b (UInt8.ofNat k)).mp heq)

private theorem bv8_zext32_gt127_iff (b : UInt8) :
    (127#32 : BitVec 32).ult (BitVec.setWidth 32 b.toBitVec) = decide (127 < b.toNat) := by
  simp only [BitVec.ult, show (127#32 : BitVec 32).toNat = 127 from rfl,
    Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]

private theorem asciiEqNoCase_of_ne_len :
    ∀ {a b : List UInt8}, a.length ≠ b.length → asciiEqNoCase a b = false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, h => by
    unfold asciiEqNoCase
    rw [asciiEqNoCase_of_ne_len (by simp at h; omega), Bool.and_false]

private theorem splitFirstDotAux_acc :
    ∀ (bs acc : List UInt8),
      splitFirstDotAux bs acc =
        (splitFirstDotAux bs []).map fun p => (acc.reverse ++ p.1, p.2)
  | [], _ => rfl
  | c :: rest, acc => by
    unfold splitFirstDotAux
    by_cases hc : c = 0x2e
    · subst hc; simp
    · have hne : (c == 0x2e) = false := beq_eq_false_iff_ne.mpr hc
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [splitFirstDotAux_acc rest (c :: acc), splitFirstDotAux_acc rest [c]]
      cases splitFirstDotAux rest [] with
      | none => rfl
      | some p => simp [List.reverse_cons, List.append_assoc]

private theorem splitFirstDotAux_cons_ne {c : UInt8} {rest : List UInt8} (hne : c ≠ 0x2e) :
    splitFirstDotAux (c :: rest) [] =
      (splitFirstDotAux rest []).map fun p => (c :: p.1, p.2) := by
  have h1 : splitFirstDotAux (c :: rest) [] =
      if (c == 0x2e) = true then some ([], 0x2e :: rest) else splitFirstDotAux rest [c] := rfl
  rw [h1, beq_eq_false_iff_ne.mpr hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [splitFirstDotAux_acc rest [c]]
  cases splitFirstDotAux rest [] with
  | none => rfl
  | some p => simp

private theorem splitFirstDotAux_of_prefix (host : List UInt8) :
    ∀ (dot : Nat) (hdot : dot ≤ host.length),
      (∀ j (hj : j < dot), host[j]'(by omega) ≠ 0x2e) →
      splitFirstDotAux host [] =
        (splitFirstDotAux (host.drop dot) []).map fun p => (host.take dot ++ p.1, p.2)
  | 0, _, _ => by simp
  | k + 1, hle, hall => by
    have ih := splitFirstDotAux_of_prefix host k (by omega)
      (fun j hj => hall j (by omega))
    have hlt : k < host.length := by omega
    have hdrop : host.drop k = (host[k]'hlt) :: host.drop (k + 1) := List.drop_eq_getElem_cons hlt
    rw [ih, hdrop, splitFirstDotAux_cons_ne (hall k (by omega))]
    cases splitFirstDotAux (host.drop (k + 1)) [] with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      rw [List.take_succ_eq_append_getElem hlt, List.append_assoc]; rfl

private theorem list_all_take_of_forall (host : List UInt8) (p : UInt8 → Bool) :
    ∀ (k : Nat) (hk : k ≤ host.length),
      (∀ j (hj : j < k), p (host[j]'(by omega)) = true) →
      (host.take k).all p = true
  | 0, _, _ => rfl
  | k + 1, hle, hall => by
    have hlt : k < host.length := by omega
    rw [List.take_succ_eq_append_getElem hlt, List.all_append,
      list_all_take_of_forall host p k (by omega) (fun j hj => hall j (by omega))]
    simp [hall k (by omega)]

private theorem take_getLast?_eq : ∀ {host : List UInt8} {dot : Nat} (hpos : 0 < dot)
    (hle : dot ≤ host.length),
    (host.take dot).getLast? = some (host[dot - 1]'(by omega))
  | [], _, hpos, hle => by simp at hle; omega
  | _ :: _, 0, hpos, _ => by omega
  | _ :: _, 1, _, _ => rfl
  | _ :: b :: rest, k + 2, _, hle =>
    take_getLast?_eq (host := b :: rest) (dot := k + 1) (by omega) (by simp at hle ⊢; omega)

private theorem take_getD0_eq {host : List UInt8} {dot : Nat} (hpos : 0 < dot)
    (hle : dot ≤ host.length) :
    (host.take dot).getD 0 0 = host[0]'(by omega) := by
  cases host with
  | nil => simp at hle; omega
  | cons _ _ => cases dot with | zero => omega | succ _ => rfl

private abbrev dnsWildcardHostMatch (rest host : List UInt8) : Bool :=
  match splitFirstDotAux host [] with
  | none => false
  | some (lbl, sfx) =>
    decide (1 ≤ lbl.length) && decide (lbl.length ≤ 63) &&
      lbl.all (fun c => isAsciiAlnum c || c == 0x2d) &&
      lbl.getD 0 0 != 0x2d && lbl.getLast? != some 0x2d &&
      asciiEqNoCase (0x2e :: rest) sfx

private abbrev dnsWildcardPatMatch (pat host : List UInt8) : Bool :=
  match pat with
  | 0x2a :: 0x2e :: rest =>
    if decide (pat.length < 5) || !checkWildcardSuffixAux rest 1 0 0x2e then false
    else dnsWildcardHostMatch rest host
  | _ => false

private theorem matchDnsRfc6125_after_host {pat host : List UInt8}
    (hpPos : 0 < pat.length) (hpLe : pat.length ≤ 255)
    (hhPos : 0 < host.length) (hhLe : host.length ≤ 255)
    (hHostOk : host.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f) && c != 0x2a) = true) :
    matchDnsRfc6125 pat host =
      if !pat.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) then false
      else if !pat.contains 0x2a then asciiEqNoCase pat host
      else dnsWildcardPatMatch pat host := by
  have hpNe : pat.isEmpty = false := by cases pat with | nil => simp at hpPos | cons _ _ => rfl
  have hhNe : host.isEmpty = false := by cases host with | nil => simp at hhPos | cons _ _ => rfl
  unfold matchDnsRfc6125 dnsWildcardPatMatch dnsWildcardHostMatch
  simp only [hpNe, hhNe, show decide (pat.length > 255) = false by simp; omega,
    show decide (host.length > 255) = false by simp; omega, hHostOk,
    Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem wpRoInd_call_is_alnum {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {c : UInt8}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hAlnum : Γ.Has "asym_is_alnum" asymIsAlnumSpec)
    (hk : wpRoInd ro Γ Ψ Q X (k (if isAsciiAlnum c then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i8]) (bs := [i32]) "asym_is_alnum"
      (Arg.var c.toBitVec, ()) k) m := by
  refine wpRoInd_call_has hAlnum
    (fun r m' => r.1 = (if isAsciiAlnum c then 1#32 else 0#32) ∧ m' = m)
    ⟨rfl, rfl⟩ fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk

private theorem wpRoInd_call_ascii_eq_nocase {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {m : Mem 64} {aPtr bPtr n : BitVec 64} {aBs bBs : List UInt8}
    (hEq : Γ.Has "asym_ascii_eq_nocase" (asymAsciiEqNocaseSpec ro))
    (haL : aBs.length = n.toNat) (hbL : bBs.length = n.toNat)
    (haM : BytesReadable ro m aPtr aBs) (hbM : BytesReadable ro m bPtr bBs)
    (hQ : Q (if asciiEqNoCase aBs bBs then 1#32 else 0#32, ()) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_ascii_eq_nocase"
      (Arg.var aPtr, Arg.var bPtr, Arg.var n, ()) fun r => .ret (Arg.var r.fst, ())) m := by
  refine wpRoInd_call_has hEq
    (fun r m' => r.1 = (if asciiEqNoCase aBs bBs then 1#32 else 0#32) ∧ m' = m)
    ⟨aBs, bBs, haL, hbL, haM, hbM, rfl, rfl⟩
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hQ

/-! ## 2. IL Stage Sub-Expression Abbreviations -/

private def dnsHostLoopExpr (patPtr patLen hostPtr hostLen : BitVec 64) :
    Expr Val Cont [i32] :=
  .group (sig := [[i64]]) (fun Js => Blocks.cons (fun pDot =>
    .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
              args := (Arg.var pDot.fst, Arg.imm 0#64, ()) } fun e0 =>
      .jnz (Arg.var e0.fst) (.ret (Arg.imm 0#32, ()))
        (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                 args := (Arg.var pDot.fst, Arg.imm 63#64, ()) } fun g63 =>
         .jnz (Arg.var g63.fst) (.ret (Arg.imm 0#32, ()))
           (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                    args := (Arg.var pDot.fst, Arg.var hostLen, ()) } fun geH =>
            .jnz (Arg.var geH.fst) (.ret (Arg.imm 0#32, ()))
              (.let_ { sig := [i32], code := OpCode.sext 32 64,
                       args := (Arg.imm 0#32, ()) } fun z0 =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hostPtr, Arg.var z0.fst, ()) } fun a0 =>
               .load i8 (Arg.var a0.fst) fun c0 =>
               .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var c0, ()) } fun w0 =>
               .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                       args := (Arg.var w0.fst, Arg.imm 45#32, ()) } fun d0 =>
               .jnz (Arg.var d0.fst) (.ret (Arg.imm 0#32, ()))
                 (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var pDot.fst, Arg.imm 1#64, ()) } fun dm1 =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hostPtr, Arg.var dm1.fst, ()) } fun am1 =>
                  .load i8 (Arg.var am1.fst) fun cm1 =>
                  .let_ { sig := [i8], code := OpCode.zext 8 32,
                          args := (Arg.var cm1, ()) } fun wm1 =>
                  .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                          args := (Arg.var wm1.fst, Arg.imm 45#32, ()) } fun dm =>
                  .jnz (Arg.var dm.fst) (.ret (Arg.imm 0#32, ()))
                    (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                             args := (Arg.var patLen, Arg.imm 1#64, ()) } fun sfxL =>
                     .let_ { sig := [i64, i64], code := OpCode.sub i64,
                             args := (Arg.var hostLen, Arg.var pDot.fst, ()) } fun remL =>
                     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var remL.fst, Arg.var sfxL.fst, ()) } fun nLen =>
                     .jnz (Arg.var nLen.fst) (.ret (Arg.imm 0#32, ()))
                       (.let_ { sig := [i32], code := OpCode.sext 32 64,
                                args := (Arg.imm 1#32, ()) } fun o1 =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var patPtr, Arg.var o1.fst, ()) } fun p1 =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var hostPtr, Arg.var pDot.fst, ()) } fun hd =>
                        .call (as := [i64, i64, i64]) (bs := [i32]) "asym_ascii_eq_nocase"
                          (Arg.var p1.fst, Arg.var hd.fst, Arg.var sfxL.fst, ()) fun r =>
                          .ret (Arg.var r.fst, ())))))))) Blocks.nil) (fun JExit =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
              args := (Arg.var pDot.fst, Arg.var hostLen, ()) } fun ltH =>
      .jnz (Arg.var ltH.fst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hostPtr, Arg.var pDot.fst, ()) } fun ah =>
         .load i8 (Arg.var ah.fst) fun ch =>
         .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ch, ()) } fun wh =>
         .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                 args := (Arg.var wh.fst, Arg.imm 46#32, ()) } fun neDot =>
         .jnz (Arg.var neDot.fst)
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hostPtr, Arg.var pDot.fst, ()) } fun ah2 =>
            .load i8 (Arg.var ah2.fst) fun ch2 =>
            .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pDot.fst, Arg.imm 1#64, ()) } fun d1 =>
              .jump Js.fst (Arg.var d1.fst, ())) Blocks.nil) (fun JStep =>
              .call (as := [i8]) (bs := [i32]) "asym_is_alnum" (Arg.var ch2, ()) fun ra =>
              .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var ra.fst, Arg.imm 0#32, ()) } fun okA =>
              .jnz (Arg.var okA.fst) (.jump JStep.fst ())
                (.let_ { sig := [i8], code := OpCode.zext 8 32,
                         args := (Arg.var ch2, ()) } fun wc2 =>
                 .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                         args := (Arg.var wc2.fst, Arg.imm 45#32, ()) } fun neD =>
                 .jnz (Arg.var neD.fst) (.ret (Arg.imm 0#32, ())) (.jump JStep.fst ()))))
           (.jump JExit.fst ()))
        (.jump JExit.fst ()))) Blocks.nil)
   (fun Js => .jump Js.fst (Arg.imm 0#64, ()))

private def dnsSuffixLoopExpr (patPtr patLen hostPtr hostLen : BitVec 64)
    (initPrev : BitVec 8) : Expr Val Cont [i32] :=
  .group (sig := [[i64, i64, i8, i64]]) (fun Js => Blocks.cons (fun pS =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            args := (Arg.var pS.snd.snd.snd.fst, Arg.var patLen, ()) } fun ltP =>
    .jnz (Arg.var ltP.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var patPtr, Arg.var pS.snd.snd.snd.fst, ()) } fun ap =>
       .load i8 (Arg.var ap.fst) fun c =>
       .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var c, ()) } fun wc =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
               args := (Arg.var wc.fst, Arg.imm 42#32, ()) } fun isStar =>
       .jnz (Arg.var isStar.fst) (.ret (Arg.imm 0#32, ()))
         (.group (sig := [[i64, i64, i8]]) (fun _ => Blocks.cons (fun pN =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var pS.snd.snd.snd.fst, Arg.imm 1#64, ()) } fun i1 =>
           .jump Js.fst (Arg.var pN.fst, Arg.var pN.snd.fst, Arg.var pN.snd.snd.fst,
             Arg.var i1.fst, ())) Blocks.nil) (fun JNext =>
          .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var c, ()) } fun wc2 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var wc2.fst, Arg.imm 46#32, ()) } fun isDot =>
          .jnz (Arg.var isDot.fst)
            (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var pS.snd.fst, Arg.imm 0#64, ()) } fun l0 =>
             .jnz (Arg.var l0.fst) (.ret (Arg.imm 0#32, ()))
               (.let_ { sig := [i8], code := OpCode.zext 8 32,
                        args := (Arg.var pS.snd.snd.fst, ()) } fun wp =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var wp.fst, Arg.imm 45#32, ()) } fun pD =>
                .jnz (Arg.var pD.fst) (.ret (Arg.imm 0#32, ()))
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pS.fst, Arg.imm 1#64, ()) } fun d1 =>
                   .jump JNext.fst (Arg.var d1.fst, Arg.imm 0#64, Arg.var c, ()))))
            (.group (sig := [[i64, i8]]) (fun _ => Blocks.cons (fun pL =>
              .jump JNext.fst (Arg.var pS.fst, Arg.var pL.fst, Arg.var pL.snd.fst, ()))
              Blocks.nil) (fun JLbl =>
             .call (as := [i8]) (bs := [i32]) "asym_is_alnum" (Arg.var c, ()) fun ra =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var ra.fst, Arg.imm 0#32, ()) } fun okA =>
             .jnz (Arg.var okA.fst)
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pS.snd.fst, Arg.imm 1#64, ()) } fun l1 =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                        args := (Arg.var l1.fst, Arg.imm 63#64, ()) } fun g63 =>
                .jnz (Arg.var g63.fst) (.ret (Arg.imm 0#32, ()))
                  (.jump JLbl.fst (Arg.var l1.fst, Arg.var c, ())))
               (.let_ { sig := [i8], code := OpCode.zext 8 32,
                        args := (Arg.var c, ()) } fun wc3 =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var wc3.fst, Arg.imm 45#32, ()) } fun isD =>
                .jnz (Arg.var isD.fst)
                  (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                           args := (Arg.var pS.snd.fst, Arg.imm 0#64, ()) } fun l0 =>
                   .jnz (Arg.var l0.fst) (.ret (Arg.imm 0#32, ()))
                     (.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var pS.snd.fst, Arg.imm 1#64, ()) } fun l1 =>
                      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                              args := (Arg.var l1.fst, Arg.imm 63#64, ()) } fun g63 =>
                      .jnz (Arg.var g63.fst) (.ret (Arg.imm 0#32, ()))
                        (.jump JLbl.fst (Arg.var l1.fst, Arg.var c, ()))))
                  (.ret (Arg.imm 0#32, ()))))))))
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var pS.snd.fst, Arg.imm 0#64, ()) } fun l0 =>
       .jnz (Arg.var l0.fst) (.ret (Arg.imm 0#32, ()))
         (.let_ { sig := [i8], code := OpCode.zext 8 32,
                  args := (Arg.var pS.snd.snd.fst, ()) } fun wp =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var wp.fst, Arg.imm 45#32, ()) } fun pD =>
          .jnz (Arg.var pD.fst) (.ret (Arg.imm 0#32, ()))
            (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                     args := (Arg.var pS.fst, Arg.imm 2#64, ()) } fun dlt =>
             .jnz (Arg.var dlt.fst) (.ret (Arg.imm 0#32, ()))
               (dnsHostLoopExpr patPtr patLen hostPtr hostLen))))) Blocks.nil)
   (fun Js => .jump Js.fst (Arg.imm 1#64, Arg.imm 0#64, Arg.var initPrev, Arg.imm 2#64, ()))

private def dnsScanPatExpr (patPtr patLen hostPtr hostLen : BitVec 64) :
    Expr Val Cont [i32] :=
  .group (sig := [[i32, i64]]) (fun Js => Blocks.cons (fun pP =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            args := (Arg.var pP.snd.fst, Arg.var patLen, ()) } fun ltP =>
    .jnz (Arg.var ltP.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var patPtr, Arg.var pP.snd.fst, ()) } fun ap =>
       .load i8 (Arg.var ap.fst) fun c =>
       .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var c, ()) } fun w0 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
               args := (Arg.var w0.fst, Arg.imm 0#32, ()) } fun e0 =>
       .jnz (Arg.var e0.fst) (.ret (Arg.imm 0#32, ()))
         (.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var c, ()) } fun w1 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                  args := (Arg.var w1.fst, Arg.imm 127#32, ()) } fun g7f =>
          .jnz (Arg.var g7f.fst) (.ret (Arg.imm 0#32, ()))
            (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pS =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pP.snd.fst, Arg.imm 1#64, ()) } fun i1 =>
              .jump Js.fst (Arg.var pS.fst, Arg.var i1.fst, ())) Blocks.nil) (fun JSt =>
             .let_ { sig := [i8], code := OpCode.zext 8 32,
                     args := (Arg.var c, ()) } fun w2 =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                     args := (Arg.var w2.fst, Arg.imm 42#32, ()) } fun e42 =>
             .jnz (Arg.var e42.fst) (.jump JSt.fst (Arg.imm 1#32, ()))
               (.jump JSt.fst (Arg.var pP.fst, ()))))))
      (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
               args := (Arg.var pP.fst, Arg.imm 0#32, ()) } fun noSt =>
       .jnz (Arg.var noSt.fst)
         (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var patLen, Arg.var hostLen, ()) } fun neL =>
          .jnz (Arg.var neL.fst) (.ret (Arg.imm 0#32, ()))
            (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_ascii_eq_nocase"
              (Arg.var patPtr, Arg.var hostPtr, Arg.var patLen, ()) fun r =>
              .ret (Arg.var r.fst, ())))
         (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                  args := (Arg.var patLen, Arg.imm 5#64, ()) } fun lt5 =>
          .jnz (Arg.var lt5.fst) (.ret (Arg.imm 0#32, ()))
            (.let_ { sig := [i32], code := OpCode.sext 32 64,
                     args := (Arg.imm 0#32, ()) } fun z0 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var patPtr, Arg.var z0.fst, ()) } fun a0 =>
             .load i8 (Arg.var a0.fst) fun c0 =>
             .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var c0, ()) } fun w0 =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var w0.fst, Arg.imm 42#32, ()) } fun n42 =>
             .jnz (Arg.var n42.fst) (.ret (Arg.imm 0#32, ()))
               (.let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm 1#32, ()) } fun z1 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var patPtr, Arg.var z1.fst, ()) } fun a1 =>
                .load i8 (Arg.var a1.fst) fun c1 =>
                .let_ { sig := [i8], code := OpCode.zext 8 32,
                        args := (Arg.var c1, ()) } fun w1 =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                        args := (Arg.var w1.fst, Arg.imm 46#32, ()) } fun n46 =>
                .jnz (Arg.var n46.fst) (.ret (Arg.imm 0#32, ()))
                  (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                           args := (Arg.imm 46#32, ()) } fun pDot8 =>
                   dnsSuffixLoopExpr patPtr patLen hostPtr hostLen pDot8.fst)))))) Blocks.nil)
   (fun Js => .jump Js.fst (Arg.imm 0#32, Arg.imm 0#64, ()))

/-! ## 3. Stage 4: Wildcard Host First-Label Scan & Suffix Equality -/

private theorem dns_wildcard_host_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {patPtr patLen hostPtr hostLen : BitVec 64} {rest host : List UInt8}
    (hAlnum : Γ.Has "asym_is_alnum" asymIsAlnumSpec)
    (hEq : Γ.Has "asym_ascii_eq_nocase" (asymAsciiEqNocaseSpec ro))
    (hpL : (0x2a :: 0x2e :: rest).length = patLen.toNat)
    (hhL : host.length = hostLen.toNat)
    (hpGe5 : 5 ≤ patLen.toNat) (hpLe : patLen.toNat ≤ 255) (hhLe : hostLen.toNat ≤ 255)
    (hpM : BytesReadable ro m patPtr (0x2a :: 0x2e :: rest))
    (hhM : BytesReadable ro m hostPtr host)
    (hQ : Q (if dnsWildcardHostMatch rest host then 1#32 else 0#32, ()) m) :
    wpRoInd ro Γ Ψ Q X (dnsHostLoopExpr patPtr patLen hostPtr hostLen) m := by
  have hhFit : host.length < 2 ^ 64 := by omega
  have hpFit : (0x2a :: 0x2e :: rest).length < 2 ^ 64 := by omega
  dsimp only [dnsHostLoopExpr]
  refine wpRoInd_loop_pure (α := Nat)
    (proj := fun dot => (BitVec.ofNat 64 dot, ())) (μ := fun dot => host.length - dot)
    (Inv := fun dot => ∃ _ : dot ≤ host.length,
      ∀ j (hj : j < dot), host[j]'(by omega) ≠ 0x2e ∧
        (isAsciiAlnum (host[j]'(by omega)) = true ∨ host[j]'(by omega) = 0x2d))
    (hentry := fun J hJ => hJ 0 ⟨Nat.zero_le _, fun _ hj => by omega⟩)
    (hbody := fun J dot ⟨hDotLe, hPre⟩ ih => ?_)
  dsimp only [Blocks.get]
  refine wpRoInd_join_group
    (fun () m' => m = m' ∧ ∀ (hlt : dot < host.length), host[dot]'hlt = 0x2e) ?_ ?_
  · rintro _ ⟨⟩ _ ⟨rfl, hAtDot⟩
    by_cases hDot0 : dot = 0
    · subst hDot0
      have hRes : dnsWildcardHostMatch rest host = false := by
        unfold dnsWildcardHostMatch
        cases host with
        | nil => rfl
        | cons h0 hs =>
          have h0e : h0 = 0x2e := hAtDot (by simp)
          subst h0e; simp [splitFirstDotAux]
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hRes] using hQ,
        fun hf => absurd (show (0#64 == 0#64) = false from hf) (by decide)⟩
    have hEq0F : (BitVec.ofNat 64 dot == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; apply hDot0
      have := congrArg BitVec.toNat heq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dot < 2 ^ 64)] using this
    refine ⟨fun ht => absurd (hEq0F.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases hGt63 : 63 < dot
    · have hGtT : (63#64 : BitVec 64).ult (BitVec.ofNat 64 dot) = true := by
        simp only [BitVec.ult, show (63#64 : BitVec 64).toNat = 63 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dot < 2 ^ 64), decide_eq_true_eq]
        exact hGt63
      have hRes : dnsWildcardHostMatch rest host = false := by
        unfold dnsWildcardHostMatch
        rw [splitFirstDotAux_of_prefix host dot hDotLe (fun j hj => (hPre j hj).1)]
        cases splitFirstDotAux (host.drop dot) [] with
        | none => rfl
        | some p =>
          have hlen : ¬(min dot host.length + p.1.length ≤ 63) := by omega
          simp [hlen]
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hRes] using hQ,
        fun hf => absurd (hGtT.symm.trans hf) (by decide)⟩
    have hGtF : (63#64 : BitVec 64).ult (BitVec.ofNat 64 dot) = false := by
      simp only [BitVec.ult, show (63#64 : BitVec 64).toNat = 63 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dot < 2 ^ 64),
        decide_eq_false_iff_not]; exact hGt63
    refine ⟨fun ht => absurd (hGtF.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases hGeH : hostLen.toNat ≤ dot
    · have hGeT : hostLen.ule (BitVec.ofNat 64 dot) = true := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dot < 2 ^ 64),
          decide_eq_true_eq]; exact hGeH
      have hRes : dnsWildcardHostMatch rest host = false := by
        unfold dnsWildcardHostMatch
        rw [splitFirstDotAux_of_prefix host dot hDotLe (fun j hj => (hPre j hj).1),
          List.drop_eq_nil_of_le (by omega)]; rfl
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hRes] using hQ,
        fun hf => absurd (hGeT.symm.trans hf) (by decide)⟩
    have hGeF : hostLen.ule (BitVec.ofNat 64 dot) = false := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dot < 2 ^ 64),
        decide_eq_false_iff_not]; exact hGeH
    refine ⟨fun ht => absurd (hGeF.symm.trans ht) (by decide), fun _ => ?_⟩
    have hDotLt : dot < host.length := by omega
    have hSplitEq : splitFirstDotAux host [] = some (host.take dot, host.drop dot) := by
      rw [splitFirstDotAux_of_prefix host dot hDotLe (fun j hj => (hPre j hj).1),
        List.drop_eq_getElem_cons hDotLt, hAtDot hDotLt]
      simp [splitFirstDotAux]
    have hAllLbl : (host.take dot).all (fun c => isAsciiAlnum c || c == 0x2d) = true :=
      list_all_take_of_forall host _ dot hDotLe fun j hj => by
        rcases (hPre j hj).2 with ha | hd
        · simp [ha]
        · simp [hd]
    have hLd0 : loadVal (roLoadMem ro.mem m) i8 (hostPtr + BitVec.signExtend 64 0#32) =
        some (host[0]'(by omega)).toBitVec := by
      rw [Base.bv64_signExtend_zero]
      have h := load_byte_of_bytesReadable hhM (i := 0) (by omega) hhFit
      simpa using h
    refine ⟨(host[0]'(by omega)).toBitVec, hLd0, ?_⟩
    by_cases h0Dash : host[0]'(by omega) = 0x2d
    · have hEqT : (BitVec.setWidth 32 (host[0]'(by omega)).toBitVec == 45#32) = true := by
        rw [bv8_zext32_eq_nat _ 45 (by decide)]; simp [h0Dash]
      have hRes : dnsWildcardHostMatch rest host = false := by
        unfold dnsWildcardHostMatch; rw [hSplitEq]; dsimp only
        have hG0 : (host.take dot).getD 0 0 = 0x2d := by
          rw [take_getD0_eq (by omega) hDotLe, h0Dash]
        rw [hG0]; simp
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hRes] using hQ,
        fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
    have hEqF : (BitVec.setWidth 32 (host[0]'(by omega)).toBitVec == 45#32) = false := by
      rw [bv8_zext32_eq_nat _ 45 (by decide)]; simp [h0Dash]
    refine ⟨fun ht => absurd (hEqF.symm.trans ht) (by decide), fun _ => ?_⟩
    have hDm1 : BitVec.ofNat 64 dot - 1#64 = BitVec.ofNat 64 (dot - 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hLdLast : loadVal (roLoadMem ro.mem m) i8
        (hostPtr + (BitVec.ofNat 64 dot - 1#64)) = some (host[dot - 1]'(by omega)).toBitVec := by
      rw [hDm1]; exact load_byte_of_bytesReadable hhM (i := dot - 1) (by omega) hhFit
    refine ⟨(host[dot - 1]'(by omega)).toBitVec, hLdLast, ?_⟩
    by_cases hLDash : host[dot - 1]'(by omega) = 0x2d
    · have hEqT : (BitVec.setWidth 32 (host[dot - 1]'(by omega)).toBitVec == 45#32) = true := by
        rw [bv8_zext32_eq_nat _ 45 (by decide)]; simp [hLDash]
      have hRes : dnsWildcardHostMatch rest host = false := by
        unfold dnsWildcardHostMatch; rw [hSplitEq]
        have hGL : (host.take dot).getLast? = some 0x2d := by
          rw [take_getLast?_eq (by omega) hDotLe, hLDash]
        simp [hGL]
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hRes] using hQ,
        fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
    have hEqLF : (BitVec.setWidth 32 (host[dot - 1]'(by omega)).toBitVec == 45#32) = false := by
      rw [bv8_zext32_eq_nat _ 45 (by decide)]; simp [hLDash]
    refine ⟨fun ht => absurd (hEqLF.symm.trans ht) (by decide), fun _ => ?_⟩
    have hSfxL : (patLen - 1#64).toNat = patLen.toNat - 1 := by
      rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    have hRemL : (hostLen - BitVec.ofNat 64 dot).toNat = hostLen.toNat - dot := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : dot < 2 ^ 64)]; omega
    have hMatchEq : dnsWildcardHostMatch rest host =
        asciiEqNoCase (0x2e :: rest) (host.drop dot) := by
      unfold dnsWildcardHostMatch; rw [hSplitEq]; dsimp only
      have hLblLen : (host.take dot).length = dot := List.length_take_of_le hDotLe
      have hG0 : ((host.take dot).getD 0 0 != 0x2d) = true := by
        rw [take_getD0_eq (by omega) hDotLe]; exact bne_iff_ne.mpr h0Dash
      have hGL : ((host.take dot).getLast? != some 0x2d) = true := by
        rw [take_getLast?_eq (by omega) hDotLe, bne_iff_ne]; intro heq
        exact hLDash (Option.some.inj heq)
      rw [hG0, hGL]; simp [hLblLen, show 1 ≤ dot by omega, show dot ≤ 63 by omega, hAllLbl]
    have hQ' : Q (if asciiEqNoCase (0x2e :: rest) (host.drop dot) then 1#32 else 0#32, ()) m := by
      rwa [hMatchEq] at hQ
    by_cases hLenEq : hostLen.toNat - dot = patLen.toNat - 1
    · have hNeF : (hostLen - BitVec.ofNat 64 dot != patLen - 1#64) = false := by
        rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [hRemL, hSfxL, hLenEq]
      refine ⟨fun ht => absurd (hNeF.symm.trans ht) (by decide), fun _ => ?_⟩
      have hSfxPat : BytesReadable ro m (patPtr + BitVec.signExtend 64 1#32) (0x2e :: rest) := by
        have hs := bytesReadable_slice hpM (off := 1) (len := (0x2e :: rest).length)
          (by simp; omega) (by omega)
        rw [show BitVec.ofNat 64 1 = BitVec.signExtend 64 1#32 by decide] at hs
        simpa using hs
      have hSfxHost : BytesReadable ro m (hostPtr + BitVec.ofNat 64 dot) (host.drop dot) := by
        have hs := bytesReadable_slice hhM (off := dot) (len := (host.drop dot).length)
          (by simp; omega) (by omega)
        rwa [List.take_of_length_le (Nat.le_refl _)] at hs
      change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := [i32])
        "asym_ascii_eq_nocase" (Arg.var (patPtr + BitVec.signExtend 64 1#32),
          Arg.var (hostPtr + BitVec.ofNat 64 dot), Arg.var (patLen - 1#64), ())
        fun r => .ret (Arg.var r.fst, ())) m
      exact wpRoInd_call_ascii_eq_nocase (aBs := 0x2e :: rest) (bBs := host.drop dot) hEq
        (by rw [hSfxL]; simp at hpL ⊢; omega) (by rw [hSfxL]; simp; omega)
        hSfxPat hSfxHost hQ'
    · have hNeT : (hostLen - BitVec.ofNat 64 dot != patLen - 1#64) = true := by
        rw [bne_iff_ne]; intro heq; apply hLenEq
        have := congrArg BitVec.toNat heq; rwa [hRemL, hSfxL] at this
      have hAeqF : asciiEqNoCase (0x2e :: rest) (host.drop dot) = false :=
        asciiEqNoCase_of_ne_len (by simp at hpL ⊢; omega)
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hAeqF] using hQ',
        fun hf => absurd (hNeT.symm.trans hf) (by decide)⟩
  · intro JExit hJExit
    by_cases hlt : dot < host.length
    · have hUlt : (BitVec.ofNat 64 dot).ult hostLen = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dot < 2 ^ 64),
          decide_eq_true_eq]; omega
      refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
      let ch := host[dot]'hlt
      have hLd := load_byte_of_bytesReadable hhM (i := dot) hlt hhFit
      refine ⟨ch.toBitVec, hLd, ?_⟩
      by_cases hIsDot : ch = 0x2e
      · have hNeF : (BitVec.setWidth 32 ch.toBitVec != 46#32) = false := by
          rw [bv8_zext32_ne_nat _ 46 (by decide)]; simp [hIsDot]
        exact ⟨fun ht => absurd (hNeF.symm.trans ht) (by decide),
          fun _ => hJExit () m ⟨rfl, fun _ => hIsDot⟩⟩
      have hNeT : (BitVec.setWidth 32 ch.toBitVec != 46#32) = true := by
        rw [bv8_zext32_ne_nat _ 46 (by decide)]; simp [hIsDot]
      refine ⟨fun _ => ?_, fun hf => absurd (hNeT.symm.trans hf) (by decide)⟩
      refine ⟨ch.toBitVec, hLd, ?_⟩
      refine wpRoInd_join_group (fun () m' => m = m' ∧ (isAsciiAlnum ch = true ∨ ch = 0x2d))
        ?_ ?_
      · rintro _ ⟨⟩ _ ⟨rfl, hOkCh⟩
        simp only [Blocks.get]
        dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
        rw [bv64_add_one_eq dot (by omega)]
        refine ih (dot + 1) (by omega) ⟨by omega, fun j hj => ?_⟩
        by_cases hjk : j < dot
        · exact hPre j hjk
        · have heq : j = dot := by omega
          subst heq; exact ⟨hIsDot, hOkCh⟩
      · intro JStep hJStep
        refine wpRoInd_call_is_alnum hAlnum ?_
        cases hAl : isAsciiAlnum ch
        · refine wpRoInd_jnz_ne0_0 ?_
          by_cases hDash : ch = 0x2d
          · have hNeDF : (BitVec.setWidth 32 ch.toBitVec != 45#32) = false := by
              rw [bv8_zext32_ne_nat _ 45 (by decide)]; simp [hDash]
            exact ⟨fun ht => absurd (hNeDF.symm.trans ht) (by decide),
              fun _ => hJStep () m ⟨rfl, Or.inr hDash⟩⟩
          have hNeDT : (BitVec.setWidth 32 ch.toBitVec != 45#32) = true := by
            rw [bv8_zext32_ne_nat _ 45 (by decide)]; simp [hDash]
          have hRes : dnsWildcardHostMatch rest host = false := by
            unfold dnsWildcardHostMatch
            rw [splitFirstDotAux_of_prefix host dot hDotLe (fun j hj => (hPre j hj).1),
              List.drop_eq_getElem_cons hlt, splitFirstDotAux_cons_ne hIsDot]
            cases splitFirstDotAux (host.drop (dot + 1)) [] with
            | none => rfl
            | some p =>
              simp only [Option.map_some, List.all_append, List.all_cons, hAl,
                beq_eq_false_iff_ne.mpr hDash, Bool.or_self, Bool.false_and, Bool.and_false]
          exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hRes] using hQ,
            fun hf => absurd (hNeDT.symm.trans hf) (by decide)⟩
        · exact wpRoInd_jnz_ne0_1 (hJStep () m ⟨rfl, Or.inl hAl⟩)
    · have hUltF : (BitVec.ofNat 64 dot).ult hostLen = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dot < 2 ^ 64),
          decide_eq_false_iff_not]; omega
      exact ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide),
        fun _ => hJExit () m ⟨rfl, fun h => absurd h hlt⟩⟩

/-! ## 4. Stage 3: Wildcard Pattern Suffix Validation Loop -/

private theorem dns_wildcard_suffix_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {patPtr patLen hostPtr hostLen : BitVec 64} {rest host : List UInt8}
    (hAlnum : Γ.Has "asym_is_alnum" asymIsAlnumSpec)
    (hEq : Γ.Has "asym_ascii_eq_nocase" (asymAsciiEqNocaseSpec ro))
    (hpL : (0x2a :: 0x2e :: rest).length = patLen.toNat)
    (hhL : host.length = hostLen.toNat)
    (hpGe5 : 5 ≤ patLen.toNat) (hpLe : patLen.toNat ≤ 255) (hhLe : hostLen.toNat ≤ 255)
    (hpM : BytesReadable ro m patPtr (0x2a :: 0x2e :: rest))
    (hhM : BytesReadable ro m hostPtr host)
    (hQ : Q (if (if !checkWildcardSuffixAux rest 1 0 0x2e then false
                 else dnsWildcardHostMatch rest host)
             then 1#32 else 0#32, ()) m) :
    wpRoInd ro Γ Ψ Q X (dnsSuffixLoopExpr patPtr patLen hostPtr hostLen
      ((46#32 : BitVec 32).setWidth 8)) m := by
  let pat := (0x2a : UInt8) :: 0x2e :: rest
  have hpL' : pat.length = patLen.toNat := hpL
  have hpFit : pat.length < 2 ^ 64 := by omega
  dsimp only [dnsSuffixLoopExpr]
  refine wpRoInd_loop_pure (α := Nat × Nat × UInt8 × Nat)
    (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, s.2.2.1.toBitVec,
      BitVec.ofNat 64 s.2.2.2, ()))
    (μ := fun s => pat.length - s.2.2.2)
    (Inv := fun s => 2 ≤ s.2.2.2 ∧ s.2.2.2 ≤ pat.length ∧ s.1 ≤ s.2.2.2 - 1 ∧ s.2.1 ≤ 63 ∧
      checkWildcardSuffixAux (pat.drop s.2.2.2) s.1 s.2.1 s.2.2.1 =
        checkWildcardSuffixAux rest 1 0 0x2e)
    (hentry := fun J hJ => hJ (1, 0, 0x2e, 2) ⟨Nat.le_refl _, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, rfl⟩)
    (hbody := fun J ⟨dots, lbl, prev, i⟩ hInvAll ih => ?_)
  rcases hInvAll with ⟨hi2, hiLe, hDotsLe, hLblLe, hInv⟩
  dsimp only at hi2 hiLe hDotsLe hLblLe hInv
  dsimp only [Blocks.get]
  by_cases hlt : i < pat.length
  · have hUlt : (BitVec.ofNat 64 i).ult patLen = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        decide_eq_true_eq]; omega
    refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
    let c := pat[i]'hlt
    have hLd := load_byte_of_bytesReadable hpM (i := i) hlt hpFit
    have hDrop : pat.drop i = c :: pat.drop (i + 1) := List.drop_eq_getElem_cons hlt
    rw [hDrop, checkWildcardSuffixAux] at hInv
    refine ⟨c.toBitVec, hLd, ?_⟩
    by_cases hStar : c = 0x2a
    · have hEqT : (BitVec.setWidth 32 c.toBitVec == 42#32) = true := by
        rw [bv8_zext32_eq_nat _ 42 (by decide)]; simp [hStar]
      have hF : checkWildcardSuffixAux rest 1 0 0x2e = false := by rw [← hInv, hStar]; simp
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
        fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
    have hStarF : (BitVec.setWidth 32 c.toBitVec == 42#32) = false := by
      rw [bv8_zext32_eq_nat _ 42 (by decide)]; simp [hStar]
    refine ⟨fun ht => absurd (hStarF.symm.trans ht) (by decide), fun _ => ?_⟩
    refine wpRoInd_join_group (fun (d', l', p', ()) m' => m = m' ∧
        ∃ dn ln pn, d' = BitVec.ofNat 64 dn ∧ l' = BitVec.ofNat 64 ln ∧ p' = pn.toBitVec ∧
          dn ≤ i ∧ ln ≤ 63 ∧
          checkWildcardSuffixAux (pat.drop (i + 1)) dn ln pn =
            checkWildcardSuffixAux rest 1 0 0x2e) ?_ ?_
    · rintro _ ⟨d', l', p', ⟨⟩⟩ _ ⟨rfl, dn, ln, pn, rfl, rfl, rfl, hd', hl', hInv'⟩
      simp only [Blocks.get]
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
      rw [bv64_add_one_eq i (by omega)]
      exact ih (dn, ln, pn, i + 1) (by dsimp only; omega)
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hl', hInv'⟩
    · intro JNext hJNext
      by_cases hDot : c = 0x2e
      · have hEqT : (BitVec.setWidth 32 c.toBitVec == 46#32) = true := by
          rw [bv8_zext32_eq_nat _ 46 (by decide)]; simp [hDot]
        refine ⟨fun _ => ?_, fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
        by_cases hL0 : lbl = 0
        · subst hL0
          have hF : checkWildcardSuffixAux rest 1 0 0x2e = false := by
            rw [← hInv, hDot]; simp
          exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
            fun hf => absurd (show (0#64 == 0#64) = false from hf) (by decide)⟩
        have hL0F : (BitVec.ofNat 64 lbl == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; apply hL0
          have := congrArg BitVec.toNat heq
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lbl < 2 ^ 64)] using this
        refine ⟨fun ht => absurd (hL0F.symm.trans ht) (by decide), fun _ => ?_⟩
        by_cases hPD : prev = 0x2d
        · have hPT : (BitVec.setWidth 32 prev.toBitVec == 45#32) = true := by
            rw [bv8_zext32_eq_nat _ 45 (by decide)]; simp [hPD]
          have hF : checkWildcardSuffixAux rest 1 0 0x2e = false := by
            rw [← hInv, hDot, hPD]; simp
          exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
            fun hf => absurd (hPT.symm.trans hf) (by decide)⟩
        have hPF : (BitVec.setWidth 32 prev.toBitVec == 45#32) = false := by
          rw [bv8_zext32_eq_nat _ 45 (by decide)]; simp [hPD]
        refine ⟨fun ht => absurd (hPF.symm.trans ht) (by decide), fun _ => ?_⟩
        dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
        rw [bv64_add_one_eq dots (by omega)]
        refine hJNext _ m ⟨rfl, dots + 1, 0, c, rfl, rfl, rfl, by omega, by omega, ?_⟩
        rw [← hInv, hDot]; simp [hL0, hPD]
      · have hDotF : (BitVec.setWidth 32 c.toBitVec == 46#32) = false := by
          rw [bv8_zext32_eq_nat _ 46 (by decide)]; simp [hDot]
        refine ⟨fun ht => absurd (hDotF.symm.trans ht) (by decide), fun _ => ?_⟩
        refine wpRoInd_join_group (fun (l', p', ()) m' => m = m' ∧
            ∃ ln pn, l' = BitVec.ofNat 64 ln ∧ p' = pn.toBitVec ∧ ln ≤ 63 ∧
              checkWildcardSuffixAux (pat.drop (i + 1)) dots ln pn =
                checkWildcardSuffixAux rest 1 0 0x2e) ?_ ?_
        · rintro _ ⟨l', p', ⟨⟩⟩ _ ⟨rfl, ln, pn, rfl, rfl, hl', hInv'⟩
          simp only [Blocks.get]
          dsimp only [wpRoInd, vals, Arg.val]
          exact hJNext _ m ⟨rfl, dots, ln, pn, rfl, rfl, rfl, by omega, hl', hInv'⟩
        · intro JLbl hJLbl
          refine wpRoInd_call_is_alnum hAlnum ?_
          cases hAl : isAsciiAlnum c
          · refine wpRoInd_jnz_ne0_0 ?_
            by_cases hDash : c = 0x2d
            · have hEqT : (BitVec.setWidth 32 c.toBitVec == 45#32) = true := by
                rw [bv8_zext32_eq_nat _ 45 (by decide)]; simp [hDash]
              refine ⟨fun _ => ?_, fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
              by_cases hL0 : lbl = 0
              · subst hL0
                have hF : checkWildcardSuffixAux rest 1 0 0x2e = false := by
                  rw [← hInv, hDash]; simp [show isAsciiAlnum 0x2d = false by decide]
                exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
                  fun hf => absurd (show (0#64 == 0#64) = false from hf) (by decide)⟩
              have hL0F : (BitVec.ofNat 64 lbl == 0#64) = false := by
                rw [beq_eq_false_iff_ne]; intro heq; apply hL0
                have := congrArg BitVec.toNat heq
                simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lbl < 2 ^ 64)] using this
              refine ⟨fun ht => absurd (hL0F.symm.trans ht) (by decide), fun _ => ?_⟩
              dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
                CmpOp.evalBits, i64]
              rw [bv64_add_one_eq lbl (by omega)]
              by_cases hGt : 63 < lbl + 1
              · have hGtT : (63#64 : BitVec 64).ult (BitVec.ofNat 64 (lbl + 1)) = true := by
                  simp only [BitVec.ult, show (63#64 : BitVec 64).toNat = 63 from rfl,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lbl + 1 < 2 ^ 64),
                    decide_eq_true_eq]; exact hGt
                have hF : checkWildcardSuffixAux rest 1 0 0x2e = false := by
                  rw [← hInv, hDash]
                  simp [show isAsciiAlnum 0x2d = false by decide, show lbl + 1 > 63 by omega]
                exact ⟨fun _ => by simpa [hF] using hQ,
                  fun hf => absurd (hGtT.symm.trans hf) (by decide)⟩
              have hGtF : (63#64 : BitVec 64).ult (BitVec.ofNat 64 (lbl + 1)) = false := by
                simp only [BitVec.ult, show (63#64 : BitVec 64).toNat = 63 from rfl,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lbl + 1 < 2 ^ 64),
                  decide_eq_false_iff_not]; exact hGt
              refine ⟨fun ht => absurd (hGtF.symm.trans ht) (by decide), fun _ => ?_⟩
              refine hJLbl _ m ⟨rfl, lbl + 1, c, rfl, rfl, by omega, ?_⟩
              rw [← hInv, hDash]
              simp [show isAsciiAlnum 0x2d = false by decide, hL0, show ¬(lbl + 1 > 63) by omega]
            · have hDashF : (BitVec.setWidth 32 c.toBitVec == 45#32) = false := by
                rw [bv8_zext32_eq_nat _ 45 (by decide)]; simp [hDash]
              have hF : checkWildcardSuffixAux rest 1 0 0x2e = false := by
                rw [← hInv]; simp [hStar, hDot, hAl, hDash]
              exact ⟨fun ht => absurd (hDashF.symm.trans ht) (by decide),
                fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ⟩
          · refine wpRoInd_jnz_ne0_1 ?_
            dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
              CmpOp.evalBits, i64]
            rw [bv64_add_one_eq lbl (by omega)]
            by_cases hGt : 63 < lbl + 1
            · have hGtT : (63#64 : BitVec 64).ult (BitVec.ofNat 64 (lbl + 1)) = true := by
                simp only [BitVec.ult, show (63#64 : BitVec 64).toNat = 63 from rfl,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lbl + 1 < 2 ^ 64),
                  decide_eq_true_eq]; exact hGt
              have hF : checkWildcardSuffixAux rest 1 0 0x2e = false := by
                rw [← hInv]; simp [hStar, hDot, hAl, show lbl + 1 > 63 by omega]
              exact ⟨fun _ => by simpa [hF] using hQ,
                fun hf => absurd (hGtT.symm.trans hf) (by decide)⟩
            have hGtF : (63#64 : BitVec 64).ult (BitVec.ofNat 64 (lbl + 1)) = false := by
              simp only [BitVec.ult, show (63#64 : BitVec 64).toNat = 63 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lbl + 1 < 2 ^ 64),
                decide_eq_false_iff_not]; exact hGt
            refine ⟨fun ht => absurd (hGtF.symm.trans ht) (by decide), fun _ => ?_⟩
            refine hJLbl _ m ⟨rfl, lbl + 1, c, rfl, rfl, by omega, ?_⟩
            rw [← hInv]; simp [hStar, hDot, hAl, show ¬(lbl + 1 > 63) by omega]
  · have hUltF : (BitVec.ofNat 64 i).ult patLen = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        decide_eq_false_iff_not]; omega
    refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), checkWildcardSuffixAux] at hInv
    by_cases hL0 : lbl = 0
    · subst hL0
      have hF : checkWildcardSuffixAux rest 1 0 0x2e = false := by rw [← hInv]; simp
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
        fun hf => absurd (show (0#64 == 0#64) = false from hf) (by decide)⟩
    have hL0F : (BitVec.ofNat 64 lbl == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; apply hL0
      have := congrArg BitVec.toNat heq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lbl < 2 ^ 64)] using this
    refine ⟨fun ht => absurd (hL0F.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases hPD : prev = 0x2d
    · have hPT : (BitVec.setWidth 32 prev.toBitVec == 45#32) = true := by
        rw [bv8_zext32_eq_nat _ 45 (by decide)]; simp [hPD]
      have hF : checkWildcardSuffixAux rest 1 0 0x2e = false := by rw [← hInv, hPD]; simp
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
        fun hf => absurd (hPT.symm.trans hf) (by decide)⟩
    have hPF : (BitVec.setWidth 32 prev.toBitVec == 45#32) = false := by
      rw [bv8_zext32_eq_nat _ 45 (by decide)]; simp [hPD]
    refine ⟨fun ht => absurd (hPF.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases hDlt : dots < 2
    · have hDT : (BitVec.ofNat 64 dots).ult 2#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega : dots < 2 ^ 64), decide_eq_true_eq]; exact hDlt
      have hF : checkWildcardSuffixAux rest 1 0 0x2e = false := by
        rw [← hInv]; simp [show ¬(dots ≥ 2) by omega]
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
        fun hf => absurd (hDT.symm.trans hf) (by decide)⟩
    have hDF : (BitVec.ofNat 64 dots).ult 2#64 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega : dots < 2 ^ 64), decide_eq_false_iff_not]; exact hDlt
    refine ⟨fun ht => absurd (hDF.symm.trans ht) (by decide), fun _ => ?_⟩
    have hSfxOk : checkWildcardSuffixAux rest 1 0 0x2e = true := by
      rw [← hInv]; simp [show lbl > 0 by omega, hPD, show dots ≥ 2 by omega]
    exact dns_wildcard_host_stage hAlnum hEq hpL hhL hpGe5 hpLe hhLe hpM hhM
      (by simpa [hSfxOk] using hQ)

/-! ## 5. Stage 2: Pattern Character & Wildcard Scan -/

private theorem dns_scan_pat_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {patPtr patLen hostPtr hostLen : BitVec 64} {pat host : List UInt8}
    (hAlnum : Γ.Has "asym_is_alnum" asymIsAlnumSpec)
    (hEq : Γ.Has "asym_ascii_eq_nocase" (asymAsciiEqNocaseSpec ro))
    (hpL : pat.length = patLen.toNat) (hhL : host.length = hostLen.toNat)
    (hpPos : 0 < patLen.toNat) (hpLe : patLen.toNat ≤ 255)
    (hhPos : 0 < hostLen.toNat) (hhLe : hostLen.toNat ≤ 255)
    (hpM : BytesReadable ro m patPtr pat) (hhM : BytesReadable ro m hostPtr host)
    (hHostOk : host.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f) && c != 0x2a) = true)
    (hQ : Q (if matchDnsRfc6125 pat host then 1#32 else 0#32, ()) m) :
    wpRoInd ro Γ Ψ Q X (dnsScanPatExpr patPtr patLen hostPtr hostLen) m := by
  have hpFit : pat.length < 2 ^ 64 := by omega
  have hMatch := matchDnsRfc6125_after_host (pat := pat) (host := host)
    (by omega) (by omega) (by omega) (by omega) hHostOk
  rw [hMatch] at hQ
  dsimp only [dnsScanPatExpr]
  refine wpRoInd_loop_pure (α := Bool × Nat)
    (proj := fun s => (if s.1 then 1#32 else 0#32, BitVec.ofNat 64 s.2, ()))
    (μ := fun s => pat.length - s.2)
    (Inv := fun s => s.2 ≤ pat.length ∧
      pat.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) =
        (pat.drop s.2).all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) ∧
      (s.1 || (pat.drop s.2).contains 0x2a) = pat.contains 0x2a)
    (hentry := fun J hJ => hJ (false, 0) ⟨Nat.zero_le _, rfl, by simp⟩)
    (hbody := fun J ⟨hasSt, i⟩ hInvAll ih => ?_)
  rcases hInvAll with ⟨hiLe, hAllInv, hStInv⟩
  dsimp only at hiLe hAllInv hStInv
  dsimp only [Blocks.get]
  by_cases hlt : i < pat.length
  · have hUlt : (BitVec.ofNat 64 i).ult patLen = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        decide_eq_true_eq]; omega
    refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
    let c := pat[i]'hlt
    have hLd := load_byte_of_bytesReadable hpM (i := i) hlt hpFit
    have hDrop : pat.drop i = c :: pat.drop (i + 1) := List.drop_eq_getElem_cons hlt
    rw [hDrop, List.all_cons] at hAllInv
    refine ⟨c.toBitVec, hLd, ?_⟩
    by_cases hc0 : c = 0
    · have hEqT : (BitVec.setWidth 32 c.toBitVec == 0#32) = true := by
        rw [bv8_zext32_eq_nat _ 0 (by decide)]; simp [hc0]
      have hAllF : pat.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) = false := by
        rw [hAllInv, hc0]; simp
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hAllF] using hQ,
        fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
    have hc0F : (BitVec.setWidth 32 c.toBitVec == 0#32) = false := by
      rw [bv8_zext32_eq_nat _ 0 (by decide)]; simp [hc0]
    refine ⟨fun ht => absurd (hc0F.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases hc7f : 127 < c.toNat
    · have hGtT : (127#32 : BitVec 32).ult (BitVec.setWidth 32 c.toBitVec) = true := by
        rw [bv8_zext32_gt127_iff]; simp [hc7f]
      have hAllF : pat.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) = false := by
        rw [hAllInv]; simp [show ¬(c.toNat ≤ 0x7f) by omega]
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hAllF] using hQ,
        fun hf => absurd (hGtT.symm.trans hf) (by decide)⟩
    have hc7fF : (127#32 : BitVec 32).ult (BitVec.setWidth 32 c.toBitVec) = false := by
      rw [bv8_zext32_gt127_iff]; simp [hc7f]
    refine ⟨fun ht => absurd (hc7fF.symm.trans ht) (by decide), fun _ => ?_⟩
    have hAllNext : pat.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) =
        (pat.drop (i + 1)).all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) := by
      rw [hAllInv]; simp [hc0, show c.toNat ≤ 0x7f by omega]
    refine wpRoInd_join_group (fun (stV, ()) m' => m = m' ∧
        ∃ st' : Bool, stV = (if st' then 1#32 else 0#32) ∧
          (st' || (pat.drop (i + 1)).contains 0x2a) = pat.contains 0x2a) ?_ ?_
    · rintro _ ⟨stV, ⟨⟩⟩ _ ⟨rfl, st', rfl, hSt'⟩
      simp only [Blocks.get]
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
      rw [bv64_add_one_eq i (by omega)]
      exact ih (st', i + 1) (by omega) ⟨by omega, hAllNext, hSt'⟩
    · intro JSt hJSt
      by_cases hStar : c = 0x2a
      · have hEqT : (BitVec.setWidth 32 c.toBitVec == 42#32) = true := by
          rw [bv8_zext32_eq_nat _ 42 (by decide)]; simp [hStar]
        refine ⟨fun _ => hJSt (1#32, ()) m ⟨rfl, true, rfl, ?_⟩,
          fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
        rw [← hStInv, hDrop, hStar]; simp
      · have hEqF : (BitVec.setWidth 32 c.toBitVec == 42#32) = false := by
          rw [bv8_zext32_eq_nat _ 42 (by decide)]; simp [hStar]
        refine ⟨fun ht => absurd (hEqF.symm.trans ht) (by decide),
          fun _ => hJSt (if hasSt then 1#32 else 0#32, ()) m ⟨rfl, hasSt, rfl, ?_⟩⟩
        rw [← hStInv, hDrop]; simp [Ne.symm hStar]
  · have hUltF : (BitVec.ofNat 64 i).ult patLen = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        decide_eq_false_iff_not]; omega
    refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)] at hAllInv hStInv
    have hPatOk : pat.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) = true := hAllInv
    have hPatSt : pat.contains 0x2a = hasSt := by simpa using hStInv.symm
    rw [hPatOk, hPatSt] at hQ
    cases hasSt
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hQ
      refine ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
      by_cases hLenEq : patLen = hostLen
      · have hNeF : (patLen != hostLen) = false := bne_eq_false_iff_eq.mpr hLenEq
        refine ⟨fun ht => absurd (hNeF.symm.trans ht) (by decide), fun _ => ?_⟩
        exact wpRoInd_call_ascii_eq_nocase hEq hpL (hLenEq ▸ hhL) hpM hhM hQ
      · have hNeT : (patLen != hostLen) = true := bne_iff_ne.mpr hLenEq
        have hF : asciiEqNoCase pat host = false := asciiEqNoCase_of_ne_len fun heq =>
          hLenEq (BitVec.eq_of_toNat_eq (by rw [← hpL, ← hhL, heq]))
        exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
          fun hf => absurd (hNeT.symm.trans hf) (by decide)⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQ
      refine ⟨fun ht => absurd (show (1#32 == 0#32) = true from ht) (by decide), fun _ => ?_⟩
      by_cases hLt5 : patLen.toNat < 5
      · have hLtT : patLen.ult 5#64 = true := by
          simp only [BitVec.ult, show (5#64 : BitVec 64).toNat = 5 from rfl, decide_eq_true_eq]
          exact hLt5
        have hW : dnsWildcardPatMatch pat host = false := by
          unfold dnsWildcardPatMatch
          cases pat with
          | nil => rfl
          | cons p0 ps =>
            cases ps with
            | nil => split <;> simp_all
            | cons p1 rest =>
              by_cases hp01 : p0 = 0x2a ∧ p1 = 0x2e
              · rcases hp01 with ⟨rfl, rfl⟩
                have hlt5' : (0x2a :: 0x2e :: rest).length < 5 := by omega
                rw [show decide ((0x2a :: 0x2e :: rest).length < 5) = true from
                  decide_eq_true hlt5']
                rfl
              · split
                · rename_i heq; cases heq; exact absurd ⟨rfl, rfl⟩ hp01
                · rfl
        exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hW] using hQ,
          fun hf => absurd (hLtT.symm.trans hf) (by decide)⟩
      have hLtF : patLen.ult 5#64 = false := by
        simp only [BitVec.ult, show (5#64 : BitVec 64).toNat = 5 from rfl,
          decide_eq_false_iff_not]; exact hLt5
      refine ⟨fun ht => absurd (hLtF.symm.trans ht) (by decide), fun _ => ?_⟩
      rcases pat with _ | ⟨p0, _ | ⟨p1, rest⟩⟩
      · simp at hpL; omega
      · simp at hpL; omega
      · have hLd0 : loadVal (roLoadMem ro.mem m) i8 (patPtr + BitVec.signExtend 64 0#32) =
            some p0.toBitVec := by
          rw [Base.bv64_signExtend_zero]
          have h := load_byte_of_bytesReadable hpM (i := 0) (by simp) hpFit
          simpa using h
        refine ⟨p0.toBitVec, hLd0, ?_⟩
        by_cases hp0 : p0 = 0x2a
        · subst hp0
          have hNeF : (BitVec.setWidth 32 (0x2a : UInt8).toBitVec != 42#32) = false := by decide
          refine ⟨fun ht => absurd (hNeF.symm.trans ht) (by decide), fun _ => ?_⟩
          have hLd1 : loadVal (roLoadMem ro.mem m) i8 (patPtr + BitVec.signExtend 64 1#32) =
              some p1.toBitVec := by
            rw [show BitVec.signExtend 64 1#32 = BitVec.ofNat 64 1 by decide]
            exact load_byte_of_bytesReadable hpM (i := 1) (by simp) hpFit
          refine ⟨p1.toBitVec, hLd1, ?_⟩
          by_cases hp1 : p1 = 0x2e
          · subst hp1
            have hNe1F : (BitVec.setWidth 32 (0x2e : UInt8).toBitVec != 46#32) = false := by decide
            refine ⟨fun ht => absurd (hNe1F.symm.trans ht) (by decide), fun _ => ?_⟩
            have hW : dnsWildcardPatMatch (0x2a :: 0x2e :: rest) host =
                if !checkWildcardSuffixAux rest 1 0 0x2e then false
                else dnsWildcardHostMatch rest host := by
              unfold dnsWildcardPatMatch
              simp only [show decide ((0x2a :: 0x2e :: rest).length < 5) = false by
                simp only [decide_eq_false_iff_not]; omega, Bool.false_or]
            rw [hW] at hQ
            exact dns_wildcard_suffix_stage hAlnum hEq hpL hhL (by omega) hpLe hhLe hpM hhM hQ
          · have hNe1T : (BitVec.setWidth 32 p1.toBitVec != 46#32) = true := by
              rw [bv8_zext32_ne_nat _ 46 (by decide)]; simp [hp1]
            have hW : dnsWildcardPatMatch (0x2a :: p1 :: rest) host = false := by
              unfold dnsWildcardPatMatch; split
              · rename_i heq; cases heq; exact absurd rfl hp1
              · rfl
            exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hW] using hQ,
              fun hf => absurd (hNe1T.symm.trans hf) (by decide)⟩
        · have hNe0T : (BitVec.setWidth 32 p0.toBitVec != 42#32) = true := by
            rw [bv8_zext32_ne_nat _ 42 (by decide)]; simp [hp0]
          have hW : dnsWildcardPatMatch (p0 :: p1 :: rest) host = false := by
            unfold dnsWildcardPatMatch; split
            · rename_i heq; cases heq; exact absurd rfl hp0
            · rfl
          exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hW] using hQ,
            fun hf => absurd (hNe0T.symm.trans hf) (by decide)⟩

/-! ## 6. Main Entry Theorem (`bssl_x509_dns_match_rfc6125_wp`) -/

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_dns_match_rfc6125`. -/
public theorem bssl_x509_dns_match_rfc6125_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAlnum : Γ.Has "asym_is_alnum" asymIsAlnumSpec)
    (hEq : Γ.Has "asym_ascii_eq_nocase" (asymAsciiEqNocaseSpec ro)) :
    ∀ a m Q X, bsslX509DnsMatchRfc6125Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_dns_match_rfc6125_body a m Q X := by
  rintro ⟨patPtr, patLen, hostPtr, hostLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_dns_match_rfc6125_body
  dsimp only [bsslX509DnsMatchRfc6125Spec] at hspec
  by_cases hp0 : patPtr = 0#64
  · subst hp0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hp0 ?_
  by_cases hh0 : hostPtr = 0#64
  · subst hh0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hh0 ?_
  by_cases hpl0 : patLen = 0#64
  · subst hpl0; rw [ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))] at hspec
    exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hpl0 ?_
  by_cases hhl0 : hostLen = 0#64
  · subst hhl0; rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl rfl))))] at hspec
    exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hhl0 ?_
  by_cases hpGt : (255#64 : BitVec 64).ult patLen = true
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpGt)))))] at hspec
    exact ⟨fun _ => hspec, fun hf => absurd (hpGt.symm.trans hf) (by decide)⟩
  have hpGtF : (255#64 : BitVec 64).ult patLen = false := Bool.eq_false_iff.mpr hpGt
  refine ⟨fun ht => absurd (hpGtF.symm.trans ht) (by decide), fun _ => ?_⟩
  by_cases hhGt : (255#64 : BitVec 64).ult hostLen = true
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hhGt)))))] at hspec
    exact ⟨fun _ => hspec, fun hf => absurd (hhGt.symm.trans hf) (by decide)⟩
  have hhGtF : (255#64 : BitVec 64).ult hostLen = false := Bool.eq_false_iff.mpr hhGt
  refine ⟨fun ht => absurd (hhGtF.symm.trans ht) (by decide), fun _ => ?_⟩
  rw [ite_eq_right (by
    intro h; rcases h with h | h | h | h | h | h
    · exact hp0 h
    · exact hh0 h
    · exact hpl0 h
    · exact hhl0 h
    · exact hpGt h
    · exact hhGt h)] at hspec
  obtain ⟨pat, host, hpL, hhL, hpM, hhM, hQ⟩ := hspec
  have hpPos : 0 < patLen.toNat :=
    Nat.pos_of_ne_zero fun h0 => hpl0 (BitVec.eq_of_toNat_eq h0)
  have hhPos : 0 < hostLen.toNat :=
    Nat.pos_of_ne_zero fun h0 => hhl0 (BitVec.eq_of_toNat_eq h0)
  have hpLe : patLen.toNat ≤ 255 := by
    simp only [BitVec.ult, show (255#64 : BitVec 64).toNat = 255 from rfl,
      decide_eq_false_iff_not] at hpGtF; omega
  have hhLe : hostLen.toNat ≤ 255 := by
    simp only [BitVec.ult, show (255#64 : BitVec 64).toNat = 255 from rfl,
      decide_eq_false_iff_not] at hhGtF; omega
  have hhFit : host.length < 2 ^ 64 := by omega
  have hBadHost : host.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f) && c != 0x2a) = false →
      matchDnsRfc6125 pat host = false := fun hF => by
    unfold matchDnsRfc6125
    cases pat with
    | nil => simp
    | cons _ _ => cases host with | nil => simp | cons _ _ => simp [hF]
  refine wpRoInd_loop_pure (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 i, ())) (μ := fun i => host.length - i)
    (Inv := fun i => i ≤ host.length ∧
      host.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f) && c != 0x2a) =
        (host.drop i).all (fun c => c != 0 && decide (c.toNat ≤ 0x7f) && c != 0x2a))
    (hentry := fun J hJ => hJ 0 ⟨Nat.zero_le _, rfl⟩)
    (hbody := fun J i ⟨hiLe, hInv⟩ ih => ?_)
  dsimp only [Blocks.get]
  by_cases hlt : i < host.length
  · have hUlt : (BitVec.ofNat 64 i).ult hostLen = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        decide_eq_true_eq]; omega
    refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
    let c := host[i]'hlt
    have hLd := load_byte_of_bytesReadable hhM (i := i) hlt hhFit
    have hDrop : host.drop i = c :: host.drop (i + 1) := List.drop_eq_getElem_cons hlt
    rw [hDrop, List.all_cons] at hInv
    refine ⟨c.toBitVec, hLd, ?_⟩
    by_cases hc0 : c = 0
    · have hEqT : (BitVec.setWidth 32 c.toBitVec == 0#32) = true := by
        rw [bv8_zext32_eq_nat _ 0 (by decide)]; simp [hc0]
      have hF : matchDnsRfc6125 pat host = false := hBadHost (by rw [hInv, hc0]; simp)
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
        fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
    have hc0F : (BitVec.setWidth 32 c.toBitVec == 0#32) = false := by
      rw [bv8_zext32_eq_nat _ 0 (by decide)]; simp [hc0]
    refine ⟨fun ht => absurd (hc0F.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases hc7f : 127 < c.toNat
    · have hGtT : (127#32 : BitVec 32).ult (BitVec.setWidth 32 c.toBitVec) = true := by
        rw [bv8_zext32_gt127_iff]; simp [hc7f]
      have hF : matchDnsRfc6125 pat host = false :=
        hBadHost (by rw [hInv]; simp [show ¬(c.toNat ≤ 0x7f) by omega])
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
        fun hf => absurd (hGtT.symm.trans hf) (by decide)⟩
    have hc7fF : (127#32 : BitVec 32).ult (BitVec.setWidth 32 c.toBitVec) = false := by
      rw [bv8_zext32_gt127_iff]; simp [hc7f]
    refine ⟨fun ht => absurd (hc7fF.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases hStar : c = 0x2a
    · have hEqT : (BitVec.setWidth 32 c.toBitVec == 42#32) = true := by
        rw [bv8_zext32_eq_nat _ 42 (by decide)]; simp [hStar]
      have hF : matchDnsRfc6125 pat host = false := hBadHost (by rw [hInv, hStar]; simp)
      exact ⟨fun _ => by change Q (0#32, ()) m; simpa [hF] using hQ,
        fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
    have hStarF : (BitVec.setWidth 32 c.toBitVec == 42#32) = false := by
      rw [bv8_zext32_eq_nat _ 42 (by decide)]; simp [hStar]
    refine ⟨fun ht => absurd (hStarF.symm.trans ht) (by decide), fun _ => ?_⟩
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
    rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq i (by omega)]
    exact ih (i + 1) (by omega) ⟨by omega, by
      rw [hInv]; simp [hc0, show c.toNat ≤ 0x7f by omega, hStar]⟩
  · have hUltF : (BitVec.ofNat 64 i).ult hostLen = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        decide_eq_false_iff_not]; omega
    refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)] at hInv
    exact dns_scan_pat_stage hAlnum hEq hpL hhL hpPos hpLe hhPos hhLe hpM hhM hInv hQ

#assert_std3 bssl_x509_dns_match_rfc6125_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
