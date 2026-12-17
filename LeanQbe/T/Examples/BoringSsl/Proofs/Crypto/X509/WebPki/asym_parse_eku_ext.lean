/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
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
# FrameCalc V2.9 WP Proof for `asym_parse_eku_ext`

Proves `asym_parse_eku_ext_wp` against `asymParseEkuExtSpec ro` (`parseEkuExt`,
RFC 5280 §4.2.1.12 `ExtKeyUsageSyntax` parser setting `BSSL_EKU_*` bitmask).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem parseEkuOidsAux_fuel :
    ∀ f1 f2 bs acc, bs.length ≤ f1 → bs.length ≤ f2 →
      parseEkuOidsAux f1 bs acc = parseEkuOidsAux f2 bs acc
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, [], _, _, _ => rfl
  | _ + 1, 0, [], _, _, _ => rfl
  | 0, _, _ :: _, _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, _, h2 => by simp at h2
  | f1 + 1, f2 + 1, bs, acc, h1, h2 => by
    unfold parseEkuOidsAux
    by_cases hemp : bs.isEmpty = true
    · simp [hemp]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      cases hD : derGetTlv24 bs 0x06 with
      | none => rfl
      | some p =>
        rcases p with ⟨oid, rest⟩; dsimp only
        have hlt : rest.length < bs.length := by
          have ⟨hh, hs, _, _⟩ := derGetTlv24_some_slice hD; omega
        split
        · rfl
        · exact parseEkuOidsAux_fuel f1 f2 rest _ (by omega) (by omega)

private def ekuStep (acc : EkuFlags) (oid : List UInt8) : EkuFlags :=
  if oid == oidEkuServerAuth then { acc with serverAuth := true }
  else if oid == oidEkuClientAuth then { acc with clientAuth := true }
  else if oid == oidEkuAny then { acc with anyEku := true }
  else if oid == oidEkuCodeSigning then { acc with codeSigning := true }
  else if oid == oidEkuTimeStamping then { acc with timeStamping := true }
  else if oid == oidEkuOcspSigning then { acc with ocspSigning := true }
  else { acc with other := true }

private theorem ekuMask_or_server (acc : EkuFlags) :
    ekuFlagsToMask acc ||| 0x01#32 = ekuFlagsToMask { acc with serverAuth := true } := by
  rcases acc with ⟨b1, b2, b3, b4, b5, b6, b7⟩; revert b1 b2 b3 b4 b5 b6 b7; decide

private theorem ekuMask_or_client (acc : EkuFlags) :
    ekuFlagsToMask acc ||| 0x02#32 = ekuFlagsToMask { acc with clientAuth := true } := by
  rcases acc with ⟨b1, b2, b3, b4, b5, b6, b7⟩; revert b1 b2 b3 b4 b5 b6 b7; decide

private theorem ekuMask_or_any (acc : EkuFlags) :
    ekuFlagsToMask acc ||| 0x04#32 = ekuFlagsToMask { acc with anyEku := true } := by
  rcases acc with ⟨b1, b2, b3, b4, b5, b6, b7⟩; revert b1 b2 b3 b4 b5 b6 b7; decide

private theorem ekuMask_or_codesign (acc : EkuFlags) :
    ekuFlagsToMask acc ||| 0x08#32 = ekuFlagsToMask { acc with codeSigning := true } := by
  rcases acc with ⟨b1, b2, b3, b4, b5, b6, b7⟩; revert b1 b2 b3 b4 b5 b6 b7; decide

private theorem ekuMask_or_timestamp (acc : EkuFlags) :
    ekuFlagsToMask acc ||| 0x10#32 = ekuFlagsToMask { acc with timeStamping := true } := by
  rcases acc with ⟨b1, b2, b3, b4, b5, b6, b7⟩; revert b1 b2 b3 b4 b5 b6 b7; decide

private theorem ekuMask_or_ocsp (acc : EkuFlags) :
    ekuFlagsToMask acc ||| 0x20#32 = ekuFlagsToMask { acc with ocspSigning := true } := by
  rcases acc with ⟨b1, b2, b3, b4, b5, b6, b7⟩; revert b1 b2 b3 b4 b5 b6 b7; decide

private theorem ekuMask_or_other (acc : EkuFlags) :
    ekuFlagsToMask acc ||| 0x40#32 = ekuFlagsToMask { acc with other := true } := by
  rcases acc with ⟨b1, b2, b3, b4, b5, b6, b7⟩; revert b1 b2 b3 b4 b5 b6 b7; decide

private theorem wpRoInd_sa_cbs_copy_ro {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {R : Mem 64 → Prop} {m : Mem 64}
    {srcPtr : BitVec 64} {cbs : CBS}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : (Eq (cbs.At srcPtr) ⋆ R) m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (Eq (cbs.At p) ⋆ Eq m) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (∀ ms, region p 16 ms → ms.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 16) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 16) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 16 8 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8#64, ()) }
          fun q => .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst)
            (.load i64 (Arg.var srcPtr) fun ldD =>
             .store (t := i64) (Arg.var ldD) (Arg.var p)
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var srcPtr, Arg.imm 8#64, ()) } fun s1 =>
                .load i64 (Arg.var s1.fst) fun ldL =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p, Arg.imm 8#64, ()) } fun s2 =>
                .store (t := i64) (Arg.var ldL) (Arg.var s2.fst) (body p done))))) k) m := by
  refine wpRoInd_sa_cbs_init (dArg := Arg.imm 0#64) (lArg := Arg.imm 0#64) (H := Eq m) rfl
    fun p m1 hm1 hDisj1 hRegRo hNull1 done hdone => ?_
  have hm1S := sep_subst_eq_l (by fperm hm1 : (Eq m ⋆ _) m1) hm
  have hLdD : loadVal (roLoadMem ro.mem m1) i64 srcPtr = some cbs.data :=
    load_cbs_data_ro (p := srcPtr) (by fperm hm1S)
  refine ⟨cbs.data, hLdD, ?_⟩
  rw [cbs_At_eq_sep (p := p)] at hm1
  obtain ⟨hs1, hm2⟩ := store_cell64 cbs.data
    (by fperm hm1 : (cell64 p 0#64 ⋆ (cell64 (p + 8#64) 0#64 ⋆ Eq m)) m1)
  refine ⟨hs1, ?_⟩
  have hm2S := sep_subst_eq_l (by fperm hm2 : (Eq m ⋆ _) _) hm
  have hLdL : loadVal (roLoadMem ro.mem _) i64 (srcPtr + 8#64) = some cbs.len :=
    load_cbs_len_ro (p := srcPtr) (by fperm hm2S)
  refine ⟨cbs.len, hLdL, ?_⟩
  obtain ⟨hs2, hm3⟩ := store_cell64 cbs.len
    (by fperm hm2 : (cell64 (p + 8#64) 0#64 ⋆ (cell64 p cbs.data ⋆ Eq m)) _)
  refine ⟨hs2, ?_⟩
  have hm3c : (Eq (cbs.At p) ⋆ Eq m)
      (storeMem (storeMem m1 i64 p cbs.data) i64 (p + 8#64) cbs.len) := by
    rw [cbs_At_eq_sep (p := p)]; fperm hm3
  exact hbody p _ hm3c
    (fun hd => storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint (hDisj1 hd) hs1) hs2)
    hRegRo
    (fun hn => let ⟨hn1, hp⟩ := hNull1 hn
      ⟨nullReserved_of_store (nullReserved_of_store hn1), hp⟩)
    done hdone

private theorem sep_inter_ro_2reg {ro : RoState} {p1 p2 : BitVec 64} {m m' : Mem 64}
    {c1 c2 : CBS}
    (hR1 : ∀ ms, region p1 16 ms → ms.inter ro.mem = ∅)
    (hR2 : ∀ ms, region p2 16 ms → ms.inter ro.mem = ∅)
    (hm : (Eq (c1.At p1) ⋆ Eq (c2.At p2) ⋆ Eq m) m') (hd : m.inter ro.mem = ∅) :
    m'.inter ro.mem = ∅ := by
  obtain ⟨m12, m3, hu1, _, h12, rfl⟩ := sep_iff.mp hm
  obtain ⟨m1, m2, hu2, _, h1, h2⟩ := sep_iff.mp h12
  rw [← hu1, ← hu2]
  exact mem_union_inter_empty (mem_union_inter_empty
    (hR1 m1 (cbs_At_is_region _ _ h1)) (hR2 m2 (cbs_At_is_region _ _ h2))) hd

private theorem wpRoInd_eku_oid_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {sym : Sym} {pOid : BitVec 64}
    {wantLen : BitVec 64} {mask bit : BitVec 32}
    {cbs : CBS} {oidBs wantBs : List UInt8} {R : Mem 64 → Prop}
    {J : Cont [i32]} {elseBody : Tup Cont [[i32]] → Expr Val Cont rs}
    (hOid : Γ.Has "asym_oid_eq_bytes" (asymOidEqBytesSpec ro))
    (hRoSym : WebPkiRoHasBytes ro sym wantBs) (hDisj : m.inter ro.mem = ∅)
    (hpNe : pOid ≠ 0#64) (hoidL : oidBs.length = cbs.len.toNat)
    (hwantL : wantBs.length = wantLen.toNat)
    (hm : (Eq (cbs.At pOid) ⋆ R) m) (hoidM : BytesReadable ro m cbs.data oidBs)
    (hHit : oidBs = wantBs → J (mask ||| bit, ()) m)
    (hMiss : oidBs ≠ wantBs →
      ∀ J1 : Cont [i32], (∀ r m', J r m' → J1 r m') →
        wpRoInd ro Γ Ψ Q X (elseBody (J1, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.roAddr sym fun roSym =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var roSym, Arg.var a.fst, ()) } fun b =>
       .call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
         (Arg.var pOid, Arg.var b.fst, Arg.imm wantLen, ()) fun r =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r.fst, Arg.imm 0, ()) } fun c =>
       .jnz (Arg.var c.fst)
         (.let_ { sig := [i32, i32], code := OpCode.or i32,
                  args := (Arg.var mask, Arg.imm bit, ()) } fun m' =>
          .jump J (Arg.var m'.fst, ()))
         (.group (sig := [[i32]])
           (fun _ => .cons (fun r => .jump J (Arg.var r.fst, ())) .nil)
           (fun Js1 => elseBody Js1))) m := by
  obtain ⟨pSym, hAddr, _, hBrSym⟩ := webPkiRoHasBytes_readable hRoSym hDisj
  refine ⟨pSym, hAddr, ?_⟩
  change wpRoInd ro Γ Ψ Q X
    (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
      (Arg.var pOid, Arg.var (pSym + BitVec.signExtend 64 (0 : BitVec 32)),
        Arg.imm wantLen, ()) _) m
  rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
  refine wpRoInd_call_oid_eq_bytes hOid hpNe hoidL hwantL hm hoidM hBrSym ?_
  by_cases heq : oidBs = wantBs
  · rw [ite_eq_left heq]; exact wpRoInd_jnz_ne0_1 (hHit heq)
  · rw [ite_eq_right heq]; refine wpRoInd_jnz_ne0_0 ?_
    exact wpRoInd_join_group (P := J) (fun _ r m' h => h) fun J1 hJ1 => hMiss heq J1 hJ1

private theorem eku_oid_dispatch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {pOid : BitVec 64} {cbs : CBS}
    {oidBs : List UInt8} {acc : EkuFlags} {R : Mem 64 → Prop} {J : Cont [i32]}
    (hRo : WebPkiRo ro) (hOid : Γ.Has "asym_oid_eq_bytes" (asymOidEqBytesSpec ro))
    (hDisj : m.inter ro.mem = ∅) (hpNe : pOid ≠ 0#64) (hoidL : oidBs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At pOid) ⋆ R) m) (hoidM : BytesReadable ro m cbs.data oidBs)
    (hJ : J (ekuFlagsToMask (ekuStep acc oidBs), ()) m) :
    wpRoInd ro Γ Ψ Q X
      (.roAddr "k_oid_eku_server" fun r0 =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var r0, Arg.var a.fst, ()) } fun b =>
       .call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
         (Arg.var pOid, Arg.var b.fst, Arg.imm 8, ()) fun r =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r.fst, Arg.imm 0, ()) } fun c =>
       .jnz (Arg.var c.fst)
         (.let_ { sig := [i32, i32], code := OpCode.or i32,
                  args := (Arg.var (ekuFlagsToMask acc), Arg.imm 1, ()) } fun m' =>
          .jump J (Arg.var m'.fst, ()))
         (.group (sig := [[i32]]) (fun _ => .cons (fun r => .jump J (Arg.var r.fst, ())) .nil)
           fun J1 =>
           .roAddr "k_oid_eku_client" fun r0 =>
           .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var r0, Arg.var a.fst, ()) } fun b =>
           .call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
             (Arg.var pOid, Arg.var b.fst, Arg.imm 8, ()) fun r =>
           .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                   args := (Arg.var r.fst, Arg.imm 0, ()) } fun c =>
           .jnz (Arg.var c.fst)
             (.let_ { sig := [i32, i32], code := OpCode.or i32,
                      args := (Arg.var (ekuFlagsToMask acc), Arg.imm 2, ()) } fun m' =>
              .jump J1.fst (Arg.var m'.fst, ()))
             (.group (sig := [[i32]])
               (fun _ => .cons (fun r => .jump J1.fst (Arg.var r.fst, ())) .nil) fun J2 =>
               .roAddr "k_oid_eku_any" fun r0 =>
               .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var r0, Arg.var a.fst, ()) } fun b =>
               .call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
                 (Arg.var pOid, Arg.var b.fst, Arg.imm 4, ()) fun r =>
               .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                       args := (Arg.var r.fst, Arg.imm 0, ()) } fun c =>
               .jnz (Arg.var c.fst)
                 (.let_ { sig := [i32, i32], code := OpCode.or i32,
                          args := (Arg.var (ekuFlagsToMask acc), Arg.imm 4, ()) } fun m' =>
                  .jump J2.fst (Arg.var m'.fst, ()))
                 (.group (sig := [[i32]])
                   (fun _ => .cons (fun r => .jump J2.fst (Arg.var r.fst, ())) .nil) fun J3 =>
                   .roAddr "k_oid_eku_codesign" fun r0 =>
                   .let_ { sig := [i32], code := OpCode.sext 32 64,
                           args := (Arg.imm 0, ()) } fun a =>
                   .let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var r0, Arg.var a.fst, ()) } fun b =>
                   .call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
                     (Arg.var pOid, Arg.var b.fst, Arg.imm 8, ()) fun r =>
                   .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                           args := (Arg.var r.fst, Arg.imm 0, ()) } fun c =>
                   .jnz (Arg.var c.fst)
                     (.let_ { sig := [i32, i32], code := OpCode.or i32,
                              args := (Arg.var (ekuFlagsToMask acc), Arg.imm 8, ()) } fun m' =>
                      .jump J3.fst (Arg.var m'.fst, ()))
                     (.group (sig := [[i32]])
                       (fun _ => .cons (fun r => .jump J3.fst (Arg.var r.fst, ())) .nil) fun J4 =>
                       .roAddr "k_oid_eku_timestamp" fun r0 =>
                       .let_ { sig := [i32], code := OpCode.sext 32 64,
                               args := (Arg.imm 0, ()) } fun a =>
                       .let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var r0, Arg.var a.fst, ()) } fun b =>
                       .call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
                         (Arg.var pOid, Arg.var b.fst, Arg.imm 8, ()) fun r =>
                       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                               args := (Arg.var r.fst, Arg.imm 0, ()) } fun c =>
                       .jnz (Arg.var c.fst)
                         (.let_ { sig := [i32, i32], code := OpCode.or i32,
                                  args := (Arg.var (ekuFlagsToMask acc), Arg.imm 16, ()) } fun m' =>
                          .jump J4.fst (Arg.var m'.fst, ()))
                         (.group (sig := [[i32]])
                           (fun _ => .cons (fun r => .jump J4.fst (Arg.var r.fst, ())) .nil)
                           fun J5 =>
                           .roAddr "k_oid_eku_ocsp" fun r0 =>
                           .let_ { sig := [i32], code := OpCode.sext 32 64,
                                   args := (Arg.imm 0, ()) } fun a =>
                           .let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var r0, Arg.var a.fst, ()) } fun b =>
                           .call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
                             (Arg.var pOid, Arg.var b.fst, Arg.imm 8, ()) fun r =>
                           .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                   args := (Arg.var r.fst, Arg.imm 0, ()) } fun c =>
                           .jnz (Arg.var c.fst)
                             (.let_ { sig := [i32, i32], code := OpCode.or i32,
                                      args := (Arg.var (ekuFlagsToMask acc), Arg.imm 32, ()) }
                               fun m' => .jump J5.fst (Arg.var m'.fst, ()))
                             (.let_ { sig := [i32, i32], code := OpCode.or i32,
                                      args := (Arg.var (ekuFlagsToMask acc), Arg.imm 64, ()) }
                               fun m' => .jump J5.fst (Arg.var m'.fst, ())))))))) m := by
  refine wpRoInd_eku_oid_step (wantLen := 8#64) hOid hRo.oid_eku_server hDisj hpNe hoidL rfl
    hm hoidM ?_ ?_
  · intro h1; rw [show (1 : BitVec 32) = 0x01#32 from rfl, ekuMask_or_server]
    simpa [ekuStep, h1] using hJ
  · intro h1 J1 hJ1
    refine wpRoInd_eku_oid_step (wantLen := 8#64) hOid hRo.oid_eku_client hDisj hpNe hoidL rfl
      hm hoidM ?_ ?_
    · intro h2; apply hJ1; rw [show (2 : BitVec 32) = 0x02#32 from rfl, ekuMask_or_client]
      have hst : ekuStep acc oidBs = { acc with clientAuth := true } := by
        unfold ekuStep; rw [h2]; rfl
      rwa [← hst]
    · intro h2 J2 hJ2
      refine wpRoInd_eku_oid_step (wantLen := 4#64) hOid hRo.oid_eku_any hDisj hpNe hoidL rfl
        hm hoidM ?_ ?_
      · intro h3; apply hJ2; apply hJ1
        rw [show (4 : BitVec 32) = 0x04#32 from rfl, ekuMask_or_any]
        have hst : ekuStep acc oidBs = { acc with anyEku := true } := by
          unfold ekuStep; rw [h3]; rfl
        rwa [← hst]
      · intro h3 J3 hJ3
        refine wpRoInd_eku_oid_step (wantLen := 8#64) hOid hRo.oid_eku_codesign hDisj hpNe hoidL
          rfl hm hoidM ?_ ?_
        · intro h4; apply hJ3; apply hJ2; apply hJ1
          rw [show (8 : BitVec 32) = 0x08#32 from rfl, ekuMask_or_codesign]
          have hst : ekuStep acc oidBs = { acc with codeSigning := true } := by
            unfold ekuStep; rw [h4]; rfl
          rwa [← hst]
        · intro h4 J4 hJ4
          refine wpRoInd_eku_oid_step (wantLen := 8#64) hOid hRo.oid_eku_timestamp hDisj hpNe hoidL
            rfl hm hoidM ?_ ?_
          · intro h5; apply hJ4; apply hJ3; apply hJ2; apply hJ1
            rw [show (16 : BitVec 32) = 0x10#32 from rfl, ekuMask_or_timestamp]
            have hst : ekuStep acc oidBs = { acc with timeStamping := true } := by
              unfold ekuStep; rw [h5]; rfl
            rwa [← hst]
          · intro h5 J5 hJ5
            obtain ⟨pOcsp, hOcspAddr, _, hOcspBr⟩ :=
              webPkiRoHasBytes_readable hRo.oid_eku_ocsp hDisj
            refine ⟨pOcsp, hOcspAddr, ?_⟩
            change wpRoInd ro Γ Ψ Q X
              (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
                (Arg.var pOid, Arg.var (pOcsp + BitVec.signExtend 64 (0 : BitVec 32)),
                  Arg.imm 8#64, ()) _) m
            rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
            refine wpRoInd_call_oid_eq_bytes hOid hpNe hoidL rfl hm hoidM hOcspBr ?_
            by_cases h6 : oidBs = oidEkuOcspSigning
            · rw [ite_eq_left h6]; refine wpRoInd_jnz_ne0_1 ?_
              dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i32]
              apply hJ5; apply hJ4; apply hJ3; apply hJ2; apply hJ1
              rw [show (32 : BitVec 32) = 0x20#32 from rfl, ekuMask_or_ocsp]
              have hst : ekuStep acc oidBs = { acc with ocspSigning := true } := by
                unfold ekuStep; rw [h6]; rfl
              rwa [← hst]
            · rw [ite_eq_right h6]; refine wpRoInd_jnz_ne0_0 ?_
              dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i32]
              apply hJ5; apply hJ4; apply hJ3; apply hJ2; apply hJ1
              rw [show (64 : BitVec 32) = 0x40#32 from rfl, ekuMask_or_other]
              have hst : ekuStep acc oidBs = { acc with other := true } := by
                unfold ekuStep; simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
                  beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4,
                  beq_eq_false_iff_ne.mpr h5, beq_eq_false_iff_ne.mpr h6,
                  Bool.false_eq_true, ↓reduceIte]
              rwa [← hst]

/-- Canonical FrameCalc V2.9 WP proof for `asym_parse_eku_ext`. -/
public theorem asym_parse_eku_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : WebPkiRo ro)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hOid : Γ.Has "asym_oid_eq_bytes" (asymOidEqBytesSpec ro)) :
    ∀ a m Q X, asymParseEkuExtSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_parse_eku_ext_body a m Q X := by
  rintro ⟨valPtr, outMaskPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_parse_eku_ext_body
  dsimp only [asymParseEkuExtSpec] at hspec
  by_cases hv0 : valPtr = 0#64
  · subst hv0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hv0 ?_
  by_cases ho0 : outMaskPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne ho0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hv0 h; exact ho0 h)] at hspec
  obtain ⟨hNull0, hDisj0, valCbs, bs, R, hbsLen, hValDataNe, hValNW, hm0, hfb0, hMatch⟩ := hspec
  refine wpRoInd_sa_cbs_copy_ro (by fperm hm0 : (Eq (valCbs.At valPtr) ⋆ _) m)
    fun pVal m1 hm1 hDisj1 hRegValRo hNull1 dVal hdVal => ?_
  obtain ⟨hNull1', hpValNe⟩ := hNull1 hNull0
  refine wpRoInd_sa_cbs_init (dArg := Arg.imm 0#64) (lArg := Arg.imm 0#64) hm1
    fun pSeq m2 hm2 hDisj2 hRegSeqRo hNull2 dSeq hdSeq => ?_
  obtain ⟨hNull2', hpSeqNe⟩ := hNull2 hNull1'
  have hDisj2' : m2.inter ro.mem = ∅ := hDisj2 (hDisj1 hDisj0)
  have hUnwFail : ∀ mF, (region pSeq 16 ⋆ region pVal 16 ⋆ Eq m) mF → Q (0#32, ()) m →
      dSeq (0#32, ()) mF := fun mF hmF hq =>
    hdSeq (0#32, ()) mF (region pVal 16 ⋆ Eq m) (by fperm hmF) fun _ h1 =>
      hdVal (0#32, ()) _ (Eq m) (by fperm h1) fun _ heq => heq ▸ hq
  by_cases hd0 : valCbs.data = 0#64
  · have hnil : bs = [] := Classical.byContradiction fun hne => hValDataNe hne hd0
    subst hnil
    have hP : parseEkuExt [] = none := rfl
    rw [hP] at hMatch
    refine wpRoInd_call_has hDer (fun r m' => r.1 = 0#32 ∧ m' = m2) ?_ ?_
    · dsimp only [bsslDerGetTlv24Spec, vals, Arg.val, lift1, i32, i8]
      rw [ite_eq_right (by intro h; rcases h with h | h; exact hpValNe h; exact hpSeqNe h)]
      refine ⟨valCbs, Eq (({ data := 0#64, len := 0#64 } : CBS).At pSeq) ⋆ Eq m,
        by fperm hm2, ?_⟩
      rw [ite_eq_left hd0]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      refine wpRoInd_jnz_ne0_0 ?_
      have r1 := cbs_At_to_region (p := pSeq) (by fperm hm2)
      have r2 := cbs_At_to_region (p := pVal) (by fperm r1)
      exact hUnwFail m2 (by fperm r2) hMatch
  have hTag30 : UInt8.ofBitVec ((48 : BitVec 32).setWidth 8) = 0x30 := rfl
  have hTag06 : UInt8.ofBitVec ((6 : BitVec 32).setWidth 8) = 0x06 := rfl
  have hfb2 : WebPkiFrameBytesReadable ro m2 (Eq m) valCbs.data bs := by
    have hbr := webPkiFrameBytesReadable_to_bytesReadable (by fperm hm0) hfb0
    exact fbr_of_br_eq hbr fun hd => hDisj2 (hDisj1 hd)
  have hm2R : (Eq (valCbs.At pVal) ⋆ region pSeq 16 ⋆ Eq m) m2 := by
    have r := cbs_At_to_region (p := pSeq) hm2; fperm r
  refine wpRoInd_call_der24_u32_jnz (R := Eq m) hDer hpValNe hpSeqNe hd0 hbsLen hm2R hfb2 ?_ ?_
  · intro hNone; rw [hTag30] at hNone
    have hP : parseEkuExt bs = none := by unfold parseEkuExt; simp [hNone]
    rw [hP] at hMatch
    have r := cbs_At_to_region (p := pVal) (by fperm hm2R)
    exact hUnwFail m2 (by fperm r) hMatch
  · intro seqBs rem0 m3 hD30 _ hSum30 _ _ hm3 hdom3 _ hfbSeq3
    rw [hTag30] at hD30
    have hNull3 : webPkiNullReserved ro m3 := nullReserved_of_same_dom hdom3 hNull2'
    have hDisj3 : m3.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom3 hDisj2'
    refine ⟨BitVec.ofNat 64 rem0.length, load_cbs_len_ro (p := pVal) (by fperm hm3), ?_⟩
    cases rem0 with
    | cons r0 rs =>
      have hNe0 : (BitVec.ofNat 64 (r0 :: rs).length != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have h0 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := valCbs.len.isLt; omega : (r0 :: rs).length < 2 ^ 64)] at h0
        simp at h0
      have hP : parseEkuExt bs = none := by unfold parseEkuExt; simp [hD30]
      rw [hP] at hMatch
      refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
      have r1 := cbs_At_to_region (p := pSeq) (by fperm hm3)
      have r2 := cbs_At_to_region (p := pVal) (by fperm r1)
      exact hUnwFail m3 (by fperm r2) hMatch
    | nil =>
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      refine ⟨BitVec.ofNat 64 seqBs.length, load_cbs_len_ro (p := pSeq) (by fperm hm3), ?_⟩
      cases seqBs with
      | nil =>
        have hP : parseEkuExt bs = none := by unfold parseEkuExt; simp [hD30]
        rw [hP] at hMatch
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        have r1 := cbs_At_to_region (p := pSeq) (by fperm hm3)
        have r2 := cbs_At_to_region (p := pVal) (by fperm r1)
        exact hUnwFail m3 (by fperm r2) hMatch
      | cons s0 sRest =>
        have hNe0 : (BitVec.ofNat 64 (s0 :: sRest).length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have h0 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            have := valCbs.len.isLt; omega : (s0 :: sRest).length < 2 ^ 64)] at h0
          simp at h0
        refine ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide), fun _ => ?_⟩
        let hdr0 := bs.length - ((s0 :: sRest).length + ([] : List UInt8).length)
        let cVal3 : CBS := ⟨valCbs.data + BitVec.ofNat 64 hdr0 +
          BitVec.ofNat 64 (s0 :: sRest).length, BitVec.ofNat 64 ([] : List UInt8).length⟩
        let cSeq3 : CBS := ⟨valCbs.data + BitVec.ofNat 64 hdr0,
          BitVec.ofNat 64 (s0 :: sRest).length⟩
        have hParseInit : parseEkuOidsAux (s0 :: sRest).length (s0 :: sRest) {} =
            parseEkuExt bs := by
          unfold parseEkuExt; simp [hD30]
        have hMask0 : ekuFlagsToMask {} = 0#32 := rfl
        refine wpRoInd_loop_group (fun remL xs mL =>
            ∃ (cSeq : CBS) (curBs : List UInt8) (acc : EkuFlags),
              remL = curBs.length ∧ xs = (ekuFlagsToMask acc, ()) ∧
              curBs.length = cSeq.len.toNat ∧
              (curBs ≠ [] → cSeq.data ≠ 0#64) ∧ cSeq.data.toNat + curBs.length < 2 ^ 64 ∧
              webPkiNullReserved ro mL ∧ mL.inter ro.mem = ∅ ∧
              (Eq (cSeq.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆ Eq m) mL ∧
              WebPkiFrameBytesReadable ro mL (Eq m) cSeq.data curBs ∧
              parseEkuOidsAux curBs.length curBs acc = parseEkuExt bs)
          ?_ fun J hJ =>
            hJ (s0 :: sRest).length (0#32, ()) m3
              ⟨cSeq3, s0 :: sRest, {}, rfl, by rw [hMask0],
                by dsimp only [cSeq3]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                  have := valCbs.len.isLt; omega)],
                fun _ => ptr_add_ne_zero hd0 hValNW (by omega),
                ptr_add_no_wrap hValNW (by omega),
                hNull3, hDisj3, by fperm hm3, hfbSeq3, hParseInit⟩
        rintro J _ xs mL ih ⟨cSeq, curBs, acc, hRem, rfl, hcurLen, hDataNe, hNW, hNullL, hDisjL,
          hmL, hfbL, hInv⟩
        subst hRem
        dsimp only [Blocks.get]
        refine ⟨cSeq.len, load_cbs_len_ro (p := pSeq) (by fperm hmL), ?_⟩
        cases curBs with
        | nil =>
          have hl0 : cSeq.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hcurLen]; rfl)
          have hgt : (0#64 : BitVec 64).ult cSeq.len = false := by rw [hl0]; rfl
          refine ⟨fun ht => absurd (hgt.symm.trans ht) (by decide), fun _ => ?_⟩
          have hP : parseEkuExt bs = some acc := by rw [← hInv]; rfl
          rw [hP] at hMatch
          have hmLExp : (Eq (cSeq.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆
              Eq (valCbs.At valPtr) ⋆ region outMaskPtr 4 ⋆ R) mL := by
            have h1 := sep_subst_eq_l (by fperm hmL) hm0; fperm h1
          obtain ⟨oldM, hmCell⟩ := region_to_cell32 (by fperm hmLExp : (region outMaskPtr 4 ⋆ _) mL)
          obtain ⟨hs, hmSt⟩ := store_cell (t := i32) (ekuFlagsToMask acc) (by decide) hmCell
          refine ⟨hs, ?_⟩
          change (cell32 outMaskPtr (ekuFlagsToMask acc) ⋆ _) _ at hmSt
          have r1 := cbs_At_to_region (p := pSeq) (by fperm hmSt)
          have r2 := cbs_At_to_region (p := pVal) (by fperm r1)
          exact hdSeq (1#32, ()) _
            (region pVal 16 ⋆ Eq (valCbs.At valPtr) ⋆ cell32 outMaskPtr (ekuFlagsToMask acc) ⋆ R)
            (by dsimp only [Arg.val]; fperm r2) fun _ h1 =>
              hdVal (1#32, ()) _
                (Eq (valCbs.At valPtr) ⋆ cell32 outMaskPtr (ekuFlagsToMask acc) ⋆ R)
                (by fperm h1) hMatch
        | cons b0 rest0 =>
          have hgt : (0#64 : BitVec 64).ult cSeq.len = true := by
            simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
            rw [← hcurLen]; simp
          refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
          have hDataNe' : cSeq.data ≠ 0#64 := hDataNe (List.cons_ne_nil _ _)
          refine wpRoInd_sa_cbs_zero (H := Eq mL) rfl
            fun pOid mA hmA hDisjA hNullA dOid hdOid => ?_
          obtain ⟨hNullA', hpOidNe⟩ := hNullA hNullL
          have hDisjA' : mA.inter ro.mem = ∅ := hDisjA hDisjL
          have hmAS : (Eq (cSeq.At pSeq) ⋆ region pOid 16 ⋆ Eq (cVal3.At pVal) ⋆ Eq m) mA := by
            have h1 := sep_subst_eq_l (by fperm hmA) hmL; fperm h1
          have hfbA : WebPkiFrameBytesReadable ro mA (Eq (cVal3.At pVal) ⋆ Eq m)
              cSeq.data (b0 :: rest0) :=
            frameBytesReadable_weaken_R (frameBytesReadable_ro_inter hfbL hDisjA)
              fun _ hmr => ⟨Eq (cVal3.At pVal), by fperm hmr⟩
          have hRetFailOid : ∀ mF,
              (region pOid 16 ⋆ region pSeq 16 ⋆ region pVal 16 ⋆ Eq m) mF →
              parseEkuExt bs = none → dOid (1000#32, ekuFlagsToMask acc, 0#32, ()) mF :=
            fun mF hmF hNone => by
              rw [hNone] at hMatch
              exact hdOid (1000#32, ekuFlagsToMask acc, 0#32, ()) mF
                (region pSeq 16 ⋆ region pVal 16 ⋆ Eq m) (by fperm hmF) fun m' hm' =>
                  ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
                   fun _ => hUnwFail m' hm' hMatch⟩
          refine wpRoInd_call_der24_u32_jnz (R := Eq (cVal3.At pVal) ⋆ Eq m)
            hDer hpSeqNe hpOidNe hDataNe' hcurLen (by fperm hmAS) hfbA ?_ ?_
          · intro hNone; rw [hTag06] at hNone
            have hP : parseEkuExt bs = none := by
              rw [← hInv]; simp [parseEkuOidsAux, hNone]
            have r1 := cbs_At_to_region (p := pSeq) (by fperm hmAS)
            have r2 := cbs_At_to_region (p := pVal) (by fperm r1)
            exact hRetFailOid mA (by fperm r2) hP
          · intro oidBs rest mB hD06 _ hSum06 _ _ hmB hdomB hfbRemB hfbOidB
            rw [hTag06] at hD06
            have hDisjB : mB.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdomB hDisjA'
            let hdr06 := (b0 :: rest0).length - (oidBs.length + rest.length)
            let cSeq' : CBS := ⟨cSeq.data + BitVec.ofNat 64 hdr06 + BitVec.ofNat 64 oidBs.length,
              BitVec.ofNat 64 rest.length⟩
            let cOid : CBS := ⟨cSeq.data + BitVec.ofNat 64 hdr06, BitVec.ofNat 64 oidBs.length⟩
            refine ⟨cOid.len, load_cbs_len_ro (p := pOid) (by fperm hmB), ?_⟩
            cases oidBs with
            | nil =>
              have hP : parseEkuExt bs = none := by
                rw [← hInv]; simp [parseEkuOidsAux, hD06]
              refine ⟨fun _ => ?_, fun hf => absurd (by
                change (BitVec.ofNat 64 0 == 0#64) = false at hf; exact hf) (by decide)⟩
              have r1 := cbs_At_to_region (p := pOid) (by fperm hmB)
              have r2 := cbs_At_to_region (p := pSeq) (by fperm r1)
              have r3 := cbs_At_to_region (p := pVal) (by fperm r2)
              exact hRetFailOid mB (by fperm r3) hP
            | cons o0 oRest =>
              have hOidLen : (o0 :: oRest).length = cOid.len.toNat := by
                dsimp only [cOid]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                  have := cSeq.len.isLt; omega)]
              have hNe0 : (cOid.len == 0#64) = false := by
                rw [beq_eq_false_iff_ne]; intro heq
                have h0 := congrArg BitVec.toNat heq
                rw [← hOidLen] at h0; simp at h0
              refine ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide), fun _ => ?_⟩
              have hOidBr : BytesReadable ro mB cOid.data (o0 :: oRest) :=
                webPkiFrameBytesReadable_to_bytesReadable (by fperm hmB) hfbOidB
              have hRestLen : rest.length = cSeq'.len.toNat := by
                dsimp only [cSeq']; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                  have := cSeq.len.isLt; omega)]
              have hSeq'Data : cSeq'.data =
                  cSeq.data + BitVec.ofNat 64 (hdr06 + (o0 :: oRest).length) := by
                simp only [cSeq', BitVec.ofNat_add, BitVec.add_assoc]
              have hfbRestM : WebPkiFrameBytesReadable ro mB (Eq m) cSeq'.data rest := by
                have h1 := frameBytesReadable_slice
                  (frameBytesReadable_ro_inter hfbL fun hd =>
                    mem_inter_ro_of_same_dom hdomB (hDisjA hd))
                  (off := hdr06 + (o0 :: oRest).length) (len := rest.length)
                  (by omega) (hcurLen ▸ Nat.le_of_lt cSeq.len.isLt)
                rw [← hSeq'Data, List.take_of_length_le (by simp [List.length_drop, hdr06]; omega)]
                  at h1
                exact (derGetTlv24_some_slice hD06).2.2.2.symm ▸ h1
              refine wpRoInd_join_group
                (P := fun r mJ => mJ = mB ∧ r.1 = ekuFlagsToMask (ekuStep acc (o0 :: oRest)))
                (fun _ ⟨m', ⟨⟩⟩ mJ ⟨hmJ, hmk⟩ => by
                  subst mJ; subst hmk
                  have rOid := cbs_At_to_region (p := pOid) (by fperm hmB)
                  refine hdOid (0#32, ekuFlagsToMask (ekuStep acc (o0 :: oRest)), 0#32, ()) mB
                    (Eq (cSeq'.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆ Eq m) (by fperm rOid) fun m' hm' =>
                      ⟨fun _ => ?_,
                       fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
                  have hDisj' : m'.inter ro.mem = ∅ :=
                    sep_inter_ro_2reg hRegSeqRo hRegValRo hm' hDisj0
                  have hNull' : webPkiNullReserved ro m' :=
                    nullReserved_of_sep_eq hNull0 (by fperm hm' : (Eq m ⋆ _) m')
                  have hfbRest' : WebPkiFrameBytesReadable ro m' (Eq m) cSeq'.data rest :=
                    frameBytesReadable_ro_inter hfbRestM (fun _ => hDisj')
                  have hInv' : parseEkuOidsAux rest.length rest (ekuStep acc (o0 :: oRest)) =
                      parseEkuExt bs := by
                    have hFuel := parseEkuOidsAux_fuel rest0.length rest.length rest
                      (ekuStep acc (o0 :: oRest)) (by simp at hSum06; omega) (Nat.le_refl _)
                    rw [← hInv]; simp only [parseEkuOidsAux, List.length_cons, List.isEmpty_cons,
                      Bool.false_eq_true, ↓reduceIte, hD06]
                    exact hFuel.symm
                  exact ih rest.length (ekuFlagsToMask (ekuStep acc (o0 :: oRest)), ()) m'
                    (by omega)
                    ⟨cSeq', rest, ekuStep acc (o0 :: oRest), rfl, rfl, hRestLen,
                      fun _ => hSeq'Data ▸ ptr_add_ne_zero hDataNe' hNW (by omega),
                      by rw [hSeq'Data]; exact ptr_add_no_wrap hNW (by omega),
                      hNull', hDisj', hm', hfbRest', hInv'⟩)
                fun Jm hJm =>
                  eku_oid_dispatch (R := Eq (cSeq'.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆ Eq m)
                    hRo hOid hDisjB hpOidNe hOidLen (by fperm hmB) hOidBr (hJm _ mB ⟨rfl, rfl⟩)

#assert_std3 asym_parse_eku_ext_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
