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
# FrameCalc V2.9 WP Proof for `asym_validate_san_ext`

Proves `asym_validate_san_ext_wp` against `asymValidateSanExtSpec ro` (`parseSanExt`,
RFC 5280 §4.2.1.6 `SubjectAltName` `GeneralNames SIZE (1..MAX)` syntax validator).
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

private def sanItemOk (tag : UInt8) (gn : List UInt8) : Prop :=
  if tag = 0xa0 then True
  else if tag = 0x81 then isAllAscii gn = true
  else if tag = 0x82 then isAllAscii gn = true
  else if tag = 0xa3 then True
  else if tag = 0xa4 then
    match derGetTlv24 gn 0x30 with
    | some (dn, []) => (parseDerNameRdns dn).isSome = true
    | _ => False
  else if tag = 0xa5 then True
  else if tag = 0x86 then isAllAscii gn = true
  else if tag = 0x87 then gn.length = 4 ∨ gn.length = 16
  else if tag = 0x88 then gn ≠ []
  else False

private theorem parseGeneralNamesAux_fuel :
    ∀ f1 f2 bs, bs.length ≤ f1 → bs.length ≤ f2 →
      parseGeneralNamesAux f1 bs = parseGeneralNamesAux f2 bs
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, [], _, _ => rfl
  | _ + 1, 0, [], _, _ => rfl
  | 0, _, _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, h2 => by simp at h2
  | f1 + 1, f2 + 1, bs, h1, h2 => by
    unfold parseGeneralNamesAux
    by_cases hemp : bs.isEmpty = true
    · simp [hemp]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      cases hD : derGetTlv24 bs (bs.getD 0 0) with
      | none => rfl
      | some p =>
        rcases p with ⟨gn, rest⟩; dsimp only
        have hlt : rest.length < bs.length := by
          have ⟨hh, hs, _, _⟩ := derGetTlv24_some_slice hD; omega
        rw [parseGeneralNamesAux_fuel f1 f2 rest (by omega) (by omega)]

private theorem parseGeneralNamesAux_cons_isSome {tag : UInt8} {rest0 gn rest : List UInt8}
    (hD : derGetTlv24 (tag :: rest0) tag = some (gn, rest)) :
    (parseGeneralNamesAux (tag :: rest0).length (tag :: rest0)).isSome = true ↔
      sanItemOk tag gn ∧ (parseGeneralNamesAux rest.length rest).isSome = true := by
  have hlt : rest.length < (tag :: rest0).length := by
    have ⟨hh, hs, _, _⟩ := derGetTlv24_some_slice hD; omega
  have hFuel := parseGeneralNamesAux_fuel rest0.length rest.length rest
    (by simp at hlt; omega) (Nat.le_refl _)
  conv => lhs; unfold parseGeneralNamesAux
  simp only [List.length_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.getD_cons_zero, hD, hFuel]
  unfold sanItemOk
  by_cases h0 : tag = 0xa0
  · subst h0; simp
  simp only [h0, ↓reduceIte, beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true]
  by_cases h1 : tag = 0x81
  · subst h1; simp only [beq_self_eq_true, ↓reduceIte]; cases isAllAscii gn <;> simp
  simp only [h1, ↓reduceIte, beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true]
  by_cases h2 : tag = 0x82
  · subst h2; simp only [beq_self_eq_true, ↓reduceIte]; cases isAllAscii gn <;> simp
  simp only [h2, ↓reduceIte, beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true]
  by_cases h3 : tag = 0xa3
  · subst h3; simp
  simp only [h3, ↓reduceIte, beq_eq_false_iff_ne.mpr h3, Bool.false_eq_true]
  by_cases h4 : tag = 0xa4
  · subst h4; simp only [beq_self_eq_true, ↓reduceIte]
    cases derGetTlv24 gn 0x30 with
    | none => simp
    | some p =>
      rcases p with ⟨dn, dr⟩; cases dr with
      | cons _ _ => simp
      | nil => cases hNm : (parseDerNameRdns dn).isSome <;> simp [hNm]
  simp only [h4, ↓reduceIte, beq_eq_false_iff_ne.mpr h4, Bool.false_eq_true]
  by_cases h5 : tag = 0xa5
  · subst h5; simp
  simp only [h5, ↓reduceIte, beq_eq_false_iff_ne.mpr h5, Bool.false_eq_true]
  by_cases h6 : tag = 0x86
  · subst h6; simp only [beq_self_eq_true, ↓reduceIte]; cases isAllAscii gn <;> simp
  simp only [h6, ↓reduceIte, beq_eq_false_iff_ne.mpr h6, Bool.false_eq_true]
  by_cases h7 : tag = 0x87
  · subst h7; simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hl : gn.length = 4 ∨ gn.length = 16
    · have hb : (gn.length == 4 || gn.length == 16) = true := by rcases hl with h | h <;> simp [h]
      simp [hl, hb]
    · have hb : (gn.length == 4 || gn.length == 16) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact not_or.mp hl
      simp [hl, hb]
  simp only [h7, ↓reduceIte, beq_eq_false_iff_ne.mpr h7, Bool.false_eq_true]
  by_cases h8 : tag = 0x88
  · subst h8; simp only [beq_self_eq_true, ↓reduceIte]; cases gn <;> simp
  simp [h8]

private theorem isAllAscii_drop_iff (gn : List UInt8) (i : Nat) (hi : i < gn.length) :
    (gn.drop i).all (fun b => decide (b.toNat ≤ 0x7f)) =
      (decide ((gn[i]'hi).toNat ≤ 0x7f) &&
       (gn.drop (i + 1)).all (fun b => decide (b.toNat ≤ 0x7f))) := by
  rw [List.drop_eq_getElem_cons hi, List.all_cons]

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

private theorem san_validate_item_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q' : Post [i32]} {X' : XPost} {dGn : Cont [i32, i32]}
    {pGn : BitVec 64} {tag : UInt8} {cGn : CBS} {gn : List UInt8}
    {S : Mem 64 → Prop} {mB : Mem 64}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro))
    (hpGnNe : pGn ≠ 0#64) (hNullB : webPkiNullReserved ro mB)
    (hGnLen : gn.length = cGn.len.toNat)
    (hGnNe : gn ≠ [] → cGn.data ≠ 0#64) (hGnNW : cGn.data.toNat + gn.length < 2 ^ 64)
    (hmB : (Eq (cGn.At pGn) ⋆ S) mB) (hfbGn : WebPkiFrameBytesReadable ro mB S cGn.data gn)
    (hOk : ∀ mF, (region pGn 16 ⋆ S) mF →
      sanItemOk tag gn → dGn (0#32, 0#32, ()) mF)
    (hFail : ∀ mF, (region pGn 16 ⋆ S) mF →
      ¬ sanItemOk tag gn → dGn (1000#32, 0#32, ()) mF) :
    wpRoInd ro Γ Ψ Q' X'
      (.group (sig := [[]])
        (fun _ => .cons (fun _ => .jump dGn (Arg.imm 0, Arg.imm 0, ())) .nil)
        (fun Js =>
          .group (sig := [[]])
            (fun _ => .cons (fun _ =>
              .group (sig := [[i64]])
                (fun Js2 => .cons (fun pI =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pGn, Arg.imm 8, ()) } fun p1 =>
                  .load i64 (Arg.var p1.fst) fun ldL =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                          args := (Arg.var pI.fst, Arg.var ldL, ()) } fun c =>
                  .jnz (Arg.var c.fst)
                    (.load i64 (Arg.var pGn) fun ldD =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var ldD, Arg.var pI.fst, ()) } fun p2 =>
                     .load i8 (Arg.var p2.fst) fun ldB =>
                     .let_ { sig := [i8], code := OpCode.zext 8 32,
                             args := (Arg.var ldB, ()) } fun z =>
                     .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                             args := (Arg.var z.fst, Arg.imm 127, ()) } fun c =>
                     .jnz (Arg.var c.fst)
                       (.jump dGn (Arg.imm 1000, Arg.imm 0, ()))
                       (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pI.fst, Arg.imm 1, ()) } fun nI =>
                        .jump Js2.fst (Arg.var nI.fst, ())))
                    (.jump Js.fst ())) .nil)
                (fun Js2 => .jump Js2.fst (Arg.imm 0, ()))) .nil)
            (fun Js1 =>
              .let_ { sig := [i8], code := OpCode.zext 8 32,
                      args := (Arg.var tag.toBitVec, ()) } fun z =>
              .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var z.fst, Arg.imm 129, ()) } fun c =>
              .jnz (Arg.var c.fst) (.jump Js1.fst ())
                (.let_ { sig := [i8], code := OpCode.zext 8 32,
                         args := (Arg.var tag.toBitVec, ()) } fun z =>
                 .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                         args := (Arg.var z.fst, Arg.imm 130, ()) } fun c =>
                 .jnz (Arg.var c.fst) (.jump Js1.fst ())
                   (.let_ { sig := [i8], code := OpCode.zext 8 32,
                            args := (Arg.var tag.toBitVec, ()) } fun z =>
                    .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                            args := (Arg.var z.fst, Arg.imm 134, ()) } fun c =>
                    .jnz (Arg.var c.fst) (.jump Js1.fst ())
                      (.group (sig := [[]])
                        (fun _ => .cons (fun _ => .jump Js.fst ()) .nil)
                        (fun JsA =>
                          .let_ { sig := [i8], code := OpCode.zext 8 32,
                                  args := (Arg.var tag.toBitVec, ()) } fun z =>
                          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                  args := (Arg.var z.fst, Arg.imm 135, ()) } fun c =>
                          .jnz (Arg.var c.fst)
                            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var pGn, Arg.imm 8, ()) } fun p1 =>
                             .load i64 (Arg.var p1.fst) fun ld =>
                             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                     args := (Arg.var ld, Arg.imm 4, ()) } fun c =>
                             .jnz (Arg.var c.fst)
                               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var pGn, Arg.imm 8, ()) } fun p2 =>
                                .load i64 (Arg.var p2.fst) fun ld =>
                                .let_ { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                        args := (Arg.var ld, Arg.imm 16, ()) } fun c =>
                                .jnz (Arg.var c.fst)
                                  (.jump dGn (Arg.imm 1000, Arg.imm 0, ()))
                                  (.jump JsA.fst ()))
                               (.jump JsA.fst ()))
                            (.group (sig := [[]])
                              (fun _ => .cons (fun _ => .jump JsA.fst ()) .nil)
                              (fun JsB =>
                                .let_ { sig := [i8], code := OpCode.zext 8 32,
                                        args := (Arg.var tag.toBitVec, ()) } fun z =>
                                .let_ { sig := [i32, i32],
                                        code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                        args := (Arg.var z.fst, Arg.imm 164, ()) } fun c =>
                                .jnz (Arg.var c.fst)
                                  (.stackalloc (ts := [i32, i32]) 16 8 (fun pDn done =>
                                    .store (t := i64) (Arg.imm 0) (Arg.var pDn)
                                    (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var pDn, Arg.imm 8, ()) } fun q =>
                                     .store (t := i64) (Arg.imm 0) (Arg.var q.fst)
                                     (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                              args := (Arg.imm 48, ()) } fun tg =>
                                      .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                                        (Arg.var pGn, Arg.var tg.fst, Arg.var pDn, ()) fun r =>
                                      .let_ { sig := [i32, i32],
                                              code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                              args := (Arg.var r.fst, Arg.imm 0, ()) } fun c =>
                                      .jnz (Arg.var c.fst)
                                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                 args := (Arg.var pGn, Arg.imm 8, ()) } fun p1 =>
                                         .load i64 (Arg.var p1.fst) fun ld =>
                                         .let_ { sig := [i64, i64],
                                                 code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                                 args := (Arg.var ld, Arg.imm 0, ()) } fun c =>
                                         .jnz (Arg.var c.fst)
                                           (.jump done (Arg.imm 1000, Arg.imm 0, ()))
                                           (.call (as := [i64]) (bs := [i32]) "asym_check_der_name"
                                             (Arg.var pDn, ()) fun r =>
                                            .let_ { sig := [i32, i32],
                                                    code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                                    args := (Arg.var r.fst, Arg.imm 0, ()) }
                                              fun c =>
                                            .jnz (Arg.var c.fst)
                                              (.jump done (Arg.imm 0, Arg.imm 0, ()))
                                              (.jump done (Arg.imm 1000, Arg.imm 0, ()))))
                                        (.jump done (Arg.imm 1000, Arg.imm 0, ())))))
                                    fun r =>
                                    .let_ { sig := [i32, i32],
                                            code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                            args := (Arg.var r.fst, Arg.imm 0, ()) } fun c =>
                                    .jnz (Arg.var c.fst) (.jump JsB.fst ())
                                      (.jump dGn (Arg.imm 1000, Arg.var r.snd.fst, ())))
                                  (.group (sig := [[]])
                                    (fun _ => .cons (fun _ => .jump JsB.fst ()) .nil)
                                    (fun JsC =>
                                      .let_ { sig := [i8], code := OpCode.zext 8 32,
                                              args := (Arg.var tag.toBitVec, ()) } fun z =>
                                      .let_ { sig := [i32, i32],
                                              code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                              args := (Arg.var z.fst, Arg.imm 136, ()) } fun c =>
                                      .jnz (Arg.var c.fst)
                                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                 args := (Arg.var pGn, Arg.imm 8, ()) } fun p1 =>
                                         .load i64 (Arg.var p1.fst) fun ld =>
                                         .let_ { sig := [i64, i64],
                                                 code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                 args := (Arg.var ld, Arg.imm 0, ()) } fun c =>
                                         .jnz (Arg.var c.fst)
                                           (.jump dGn (Arg.imm 1000, Arg.imm 0, ()))
                                           (.jump JsC.fst ()))
                                        (.let_ { sig := [i8], code := OpCode.zext 8 32,
                                                 args := (Arg.var tag.toBitVec, ()) } fun z =>
                                         .let_ { sig := [i32, i32],
                                                 code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                                 args := (Arg.var z.fst, Arg.imm 160, ()) } fun c =>
                                         .jnz (Arg.var c.fst)
                                           (.let_ { sig := [i8], code := OpCode.zext 8 32,
                                                    args := (Arg.var tag.toBitVec, ()) } fun z =>
                                            .let_ { sig := [i32, i32],
                                                    code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                                    args := (Arg.var z.fst, Arg.imm 163, ()) }
                                              fun c =>
                                            .jnz (Arg.var c.fst)
                                              (.let_ { sig := [i8], code := OpCode.zext 8 32,
                                                       args := (Arg.var tag.toBitVec, ()) } fun z =>
                                               .let_ { sig := [i32, i32],
                                                       code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                                       args := (Arg.var z.fst, Arg.imm 165, ()) }
                                                 fun c =>
                                               .jnz (Arg.var c.fst)
                                                 (.jump dGn (Arg.imm 1000, Arg.imm 0, ()))
                                                 (.jump JsC.fst ()))
                                              (.jump JsC.fst ()))
                                           (.jump JsC.fst ()))))))))))))) mB := by
  have hRegB : (region pGn 16 ⋆ S) mB := cbs_At_to_region hmB
  have hBrGn : BytesReadable ro mB cGn.data gn :=
    webPkiFrameBytesReadable_to_bytesReadable hmB hfbGn
  refine wpRoInd_join_group
    (P := fun () mF => (region pGn 16 ⋆ S) mF ∧ sanItemOk tag gn)
    (fun _ () mF ⟨hmF, hT⟩ => hOk mF hmF hT)
    fun JOk hJOk => ?_
  refine wpRoInd_join_group
    (P := fun () mF => mF = mB ∧ (tag = 0x81 ∨ tag = 0x82 ∨ tag = 0x86))
    ?_ fun JAsc hJAsc => ?_
  · rintro _ ⟨⟩ mF ⟨hmF, hAscTag⟩; subst mF
    have hItemAsc : sanItemOk tag gn ↔ isAllAscii gn = true := by
      rcases hAscTag with rfl | rfl | rfl <;> simp [sanItemOk]
    refine wpRoInd_loop_pure (α := Nat)
      (proj := fun i => (BitVec.ofNat 64 i, ())) (μ := fun i => gn.length - i)
      (Inv := fun i => i ≤ gn.length ∧
        (gn.drop i).all (fun b => decide (b.toNat ≤ 0x7f)) = isAllAscii gn)
      (fun J hJ => hJ 0 ⟨Nat.zero_le _, rfl⟩)
      fun J i ⟨hiLe, hInv⟩ ih => ?_
    dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
      liftCmp, CmpOp.evalBits, i8, i32, i64]
    refine ⟨cGn.len, load_cbs_len_ro (p := pGn) hmB, ?_⟩
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
      liftCmp, CmpOp.evalBits, i8, i32, i64]
    have hFit : gn.length < 2 ^ 64 := hGnLen ▸ cGn.len.isLt
    have hUlt : (BitVec.ofNat 64 i).ult cGn.len = decide (i < gn.length) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        ← hGnLen]
    by_cases hlt : i < gn.length
    · refine ⟨fun _ => ?_, fun hf => absurd (by rw [hUlt, decide_eq_true hlt] at hf; exact hf)
        (by decide)⟩
      refine ⟨cGn.data, load_cbs_data_ro (p := pGn) hmB,
        (gn[i]'hlt).toBitVec, load_byte_of_bytesReadable hBrGn hlt hFit, ?_⟩
      rw [isAllAscii_drop_iff gn i hlt] at hInv
      have hUgt : (127 : BitVec 32).ult (BitVec.setWidth 32 (gn[i]'hlt).toBitVec) =
          decide (127 < (gn[i]'hlt).toNat) := by
        simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
          UInt8.toNat_toBitVec, show (127 : BitVec 32).toNat = 127 from rfl]
      by_cases hbad : 127 < (gn[i]'hlt).toNat
      · refine ⟨fun _ => ?_, fun hf => absurd (by rw [hUgt, decide_eq_true hbad] at hf; exact hf)
          (by decide)⟩
        have hF : ¬ sanItemOk tag gn := by
          rw [hItemAsc, ← hInv, show decide ((gn[i]'hlt).toNat ≤ 0x7f) = false from
            decide_eq_false (by omega)]; simp
        exact hFail mB hRegB hF
      · refine ⟨fun ht => absurd (by rw [hUgt, decide_eq_false hbad] at ht; exact ht) (by decide),
          fun _ => ?_⟩
        rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq i (by omega)]
        rw [show decide ((gn[i]'hlt).toNat ≤ 0x7f) = true from decide_eq_true (by omega),
          Bool.true_and] at hInv
        exact ih (i + 1) (by omega) ⟨by omega, hInv⟩
    · refine ⟨fun ht => absurd (by rw [hUlt, decide_eq_false hlt] at ht; exact ht) (by decide),
        fun _ => ?_⟩
      have hiEq : i = gn.length := by omega
      subst hiEq
      rw [List.drop_length, List.all_nil] at hInv
      exact hJOk () mB ⟨hRegB, hItemAsc.mpr hInv.symm⟩
  · by_cases h81 : tag = 0x81
    · have hEq : (BitVec.setWidth 32 tag.toBitVec == 129#32) = true := by rw [h81]; rfl
      exact ⟨fun _ => hJAsc () mB ⟨rfl, Or.inl h81⟩,
        fun hf => absurd (hEq.symm.trans hf) (by decide)⟩
    have hNe81 : (BitVec.setWidth 32 tag.toBitVec == 129#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact h81 ((bv8_zext32_eq_iff tag 0x81).mp heq)
    refine ⟨fun ht => absurd (hNe81.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases h82 : tag = 0x82
    · have hEq : (BitVec.setWidth 32 tag.toBitVec == 130#32) = true := by rw [h82]; rfl
      exact ⟨fun _ => hJAsc () mB ⟨rfl, Or.inr (Or.inl h82)⟩,
        fun hf => absurd (hEq.symm.trans hf) (by decide)⟩
    have hNe82 : (BitVec.setWidth 32 tag.toBitVec == 130#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact h82 ((bv8_zext32_eq_iff tag 0x82).mp heq)
    refine ⟨fun ht => absurd (hNe82.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases h86 : tag = 0x86
    · have hEq : (BitVec.setWidth 32 tag.toBitVec == 134#32) = true := by rw [h86]; rfl
      exact ⟨fun _ => hJAsc () mB ⟨rfl, Or.inr (Or.inr h86)⟩,
        fun hf => absurd (hEq.symm.trans hf) (by decide)⟩
    have hNe86 : (BitVec.setWidth 32 tag.toBitVec == 134#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact h86 ((bv8_zext32_eq_iff tag 0x86).mp heq)
    refine ⟨fun ht => absurd (hNe86.symm.trans ht) (by decide), fun _ => ?_⟩
    refine wpRoInd_join_group (P := JOk) (fun _ () mF h => h) fun JA hJA => ?_
    by_cases h87 : tag = 0x87
    · have hEq : (BitVec.setWidth 32 tag.toBitVec == 135#32) = true := by rw [h87]; rfl
      refine ⟨fun _ => ?_, fun hf => absurd (hEq.symm.trans hf) (by decide)⟩
      refine ⟨cGn.len, load_cbs_len_ro (p := pGn) hmB, ?_⟩
      by_cases hl4 : cGn.len = 4#64
      · have hNe4 : (cGn.len != 4#64) = false := by rw [hl4]; rfl
        have hgl4 : gn.length = 4 := by rw [hGnLen, hl4]; rfl
        exact ⟨fun ht => absurd (hNe4.symm.trans ht) (by decide), fun _ =>
          hJA () mB (hJOk () mB ⟨hRegB, by rw [h87]; simp [sanItemOk, hgl4]⟩)⟩
      have hNe4 : (cGn.len != 4#64) = true := bne_iff_ne.mpr hl4
      refine ⟨fun _ => ?_, fun hf => absurd (hNe4.symm.trans hf) (by decide)⟩
      refine ⟨cGn.len, load_cbs_len_ro (p := pGn) hmB, ?_⟩
      by_cases hl16 : cGn.len = 16#64
      · have hNe16 : (cGn.len != 16#64) = false := by rw [hl16]; rfl
        have hgl16 : gn.length = 16 := by rw [hGnLen, hl16]; rfl
        exact ⟨fun ht => absurd (hNe16.symm.trans ht) (by decide), fun _ =>
          hJA () mB (hJOk () mB ⟨hRegB, by rw [h87]; simp [sanItemOk, hgl16]⟩)⟩
      have hNe16 : (cGn.len != 16#64) = true := bne_iff_ne.mpr hl16
      have hglNe4 : gn.length ≠ 4 := fun h => hl4 (BitVec.eq_of_toNat_eq (by rw [← hGnLen, h]; rfl))
      have hglNe16 : gn.length ≠ 16 := fun h =>
        hl16 (BitVec.eq_of_toNat_eq (by rw [← hGnLen, h]; rfl))
      exact ⟨fun _ => hFail mB hRegB (by rw [h87]; simp [sanItemOk, hglNe4, hglNe16]),
        fun hf => absurd (hNe16.symm.trans hf) (by decide)⟩
    have hNe87 : (BitVec.setWidth 32 tag.toBitVec == 135#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact h87 ((bv8_zext32_eq_iff tag 0x87).mp heq)
    refine ⟨fun ht => absurd (hNe87.symm.trans ht) (by decide), fun _ => ?_⟩
    refine wpRoInd_join_group (P := JA) (fun _ () mF h => h) fun JB hJB => ?_
    by_cases ha4 : tag = 0xa4
    · have hEq : (BitVec.setWidth 32 tag.toBitVec == 164#32) = true := by rw [ha4]; rfl
      refine ⟨fun _ => ?_, fun hf => absurd (hEq.symm.trans hf) (by decide)⟩
      refine wpRoInd_sa_cbs_zero hmB fun pDn mD hmD hDisjD hNullD dDn hdDn => ?_
      obtain ⟨hNullD', hpDnNe⟩ := hNullD hNullB
      have hFailDn : ∀ mF, (region pDn 16 ⋆ region pGn 16 ⋆ S) mF →
          ¬ sanItemOk tag gn → dDn (1000#32, 0#32, ()) mF := fun mF hmF hF =>
        hdDn (1000#32, 0#32, ()) mF (region pGn 16 ⋆ S) (by fperm hmF) fun m' hm' =>
          ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
           fun _ => hFail m' hm' hF⟩
      by_cases hgnD0 : cGn.data = 0#64
      · have hnil : gn = [] := Classical.byContradiction fun hne => hGnNe hne hgnD0
        subst hnil
        refine wpRoInd_call_has hDer (fun r m' => r.1 = 0#32 ∧ m' = mD) ?_ ?_
        · dsimp only [bsslDerGetTlv24Spec, vals, Arg.val, lift1, i32, i8]
          rw [ite_eq_right (by intro h; rcases h with h | h; exact hpGnNe h; exact hpDnNe h)]
          refine ⟨cGn, region pDn 16 ⋆ S, by fperm hmD, ?_⟩
          rw [ite_eq_left hgnD0]; exact ⟨rfl, rfl⟩
        · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
          refine wpRoInd_jnz_ne0_0 ?_
          have rG := cbs_At_to_region (p := pGn) (by fperm hmD)
          exact hFailDn mD (by fperm rG) (by rw [ha4]; simp [sanItemOk, derGetTlv24])
      have hTag30 : UInt8.ofBitVec ((48 : BitVec 32).setWidth 8) = 0x30 := rfl
      have hfbGnD : WebPkiFrameBytesReadable ro mD S cGn.data gn :=
        frameBytesReadable_ro_inter hfbGn hDisjD
      refine wpRoInd_call_der24_u32_jnz (R := S) hDer hpGnNe hpDnNe hgnD0 hGnLen
        (by fperm hmD) hfbGnD ?_ ?_
      · intro hNone; rw [hTag30] at hNone
        have rG := cbs_At_to_region (p := pGn) (by fperm hmD)
        exact hFailDn mD (by fperm rG) (by rw [ha4]; simp [sanItemOk, hNone])
      · intro dnBs dnRem mE hD30 _ hSum30 _ _ hmE hdomE _ hfbDnE
        rw [hTag30] at hD30
        have hNullE : webPkiNullReserved ro mE := nullReserved_of_same_dom hdomE hNullD'
        refine ⟨BitVec.ofNat 64 dnRem.length, load_cbs_len_ro (p := pGn) (by fperm hmE), ?_⟩
        cases dnRem with
        | cons r0 rs =>
          have hNe0 : (BitVec.ofNat 64 (r0 :: rs).length != 0#64) = true := by
            rw [bne_iff_ne]; intro heq
            have h0 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
              have := cGn.len.isLt; omega : (r0 :: rs).length < 2 ^ 64)] at h0
            simp at h0
          refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
          have r1 := cbs_At_to_region (p := pDn) (by fperm hmE)
          have r2 := cbs_At_to_region (p := pGn) (by fperm r1)
          exact hFailDn mE (by fperm r2) (by rw [ha4]; simp [sanItemOk, hD30])
        | nil =>
          refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
          let hdrDn := gn.length - (dnBs.length + ([] : List UInt8).length)
          let cDn : CBS := ⟨cGn.data + BitVec.ofNat 64 hdrDn, BitVec.ofNat 64 dnBs.length⟩
          have hDnBr : BytesReadable ro mE cDn.data dnBs :=
            webPkiFrameBytesReadable_to_bytesReadable (by fperm hmE) hfbDnE
          have hDnLen : dnBs.length = cDn.len.toNat := by
            dsimp only [cDn]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
              have := cGn.len.isLt; omega)]
          refine wpRoInd_call_has hName
            (fun r m' => r.1 = (if (parseDerNameRdns dnBs).isSome then 1#32 else 0#32) ∧ m' = mE)
            ?_ ?_
          · dsimp only [asymCheckDerNameSpec, vals, Arg.val]
            rw [ite_eq_right hpDnNe]; refine ⟨cDn, _, by fperm hmE, ?_⟩
            cases dnBs with
            | nil =>
              rw [ite_eq_left (show cDn.len = 0#64 from rfl)]; exact ⟨rfl, rfl⟩
            | cons d0 dRest =>
              have hLenNe0 : cDn.len ≠ 0#64 := by
                intro heq; have h0 := congrArg BitVec.toNat heq
                rw [← hDnLen] at h0; simp at h0
              have hDnDataNe : cDn.data ≠ 0#64 := ptr_add_ne_zero hgnD0 hGnNW (by omega)
              rw [ite_eq_right hLenNe0, ite_eq_right hDnDataNe]
              exact ⟨hNullE, d0 :: dRest, hDnLen, ptr_add_no_wrap hGnNW (by omega), hDnBr, rfl, rfl⟩
          · rintro ⟨rcN, ⟨⟩⟩ m' ⟨hrN, hm'⟩; subst hrN; subst m'
            cases hNm : (parseDerNameRdns dnBs).isSome with
            | true =>
              simp only [↓reduceIte]; refine wpRoInd_jnz_ne0_1 ?_
              have r1 := cbs_At_to_region (p := pDn) (by fperm hmE)
              have r2 := cbs_At_to_region (p := pGn) (by fperm r1)
              have hItemT : sanItemOk tag gn := by
                rw [ha4]; simp [sanItemOk, hD30, hNm]
              exact hdDn (0#32, 0#32, ()) mE (region pGn 16 ⋆ S) (by fperm r2) fun m' hm' =>
                ⟨fun _ => hJB () m' (hJA () m' (hJOk () m' ⟨hm', hItemT⟩)),
                 fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]; refine wpRoInd_jnz_ne0_0 ?_
              have r1 := cbs_At_to_region (p := pDn) (by fperm hmE)
              have r2 := cbs_At_to_region (p := pGn) (by fperm r1)
              exact hFailDn mE (by fperm r2) (by rw [ha4]; simp [sanItemOk, hD30, hNm])
    have hNea4 : (BitVec.setWidth 32 tag.toBitVec == 164#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact ha4 ((bv8_zext32_eq_iff tag 0xa4).mp heq)
    refine ⟨fun ht => absurd (hNea4.symm.trans ht) (by decide), fun _ => ?_⟩
    refine wpRoInd_join_group (P := JB) (fun _ () mF h => h) fun JC hJC => ?_
    by_cases h88 : tag = 0x88
    · have hEq : (BitVec.setWidth 32 tag.toBitVec == 136#32) = true := by rw [h88]; rfl
      refine ⟨fun _ => ?_, fun hf => absurd (hEq.symm.trans hf) (by decide)⟩
      refine ⟨cGn.len, load_cbs_len_ro (p := pGn) hmB, ?_⟩
      cases gn with
      | nil =>
        have hl0 : cGn.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hGnLen]; rfl)
        exact ⟨fun _ => hFail mB hRegB (by rw [h88]; simp [sanItemOk]),
          fun hf => absurd (by rw [hl0] at hf; exact hf) (by decide)⟩
      | cons g0 gRest =>
        have hNe0 : (cGn.len == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; have h0 := congrArg BitVec.toNat heq
          rw [← hGnLen] at h0; simp at h0
        exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide), fun _ =>
          hJC () mB (hJB () mB (hJA () mB (hJOk () mB
            ⟨hRegB, by rw [h88]; simp [sanItemOk]⟩)))⟩
    have hNe88 : (BitVec.setWidth 32 tag.toBitVec == 136#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact h88 ((bv8_zext32_eq_iff tag 0x88).mp heq)
    refine ⟨fun ht => absurd (hNe88.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases ha0 : tag = 0xa0
    · have hNe : (BitVec.setWidth 32 tag.toBitVec != 160#32) = false := by rw [ha0]; rfl
      exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide), fun _ =>
        hJC () mB (hJB () mB (hJA () mB (hJOk () mB ⟨hRegB, by rw [ha0]; simp [sanItemOk]⟩)))⟩
    have hNea0 : (BitVec.setWidth 32 tag.toBitVec != 160#32) = true := by
      rw [bne_iff_ne]; intro heq; exact ha0 ((bv8_zext32_eq_iff tag 0xa0).mp heq)
    refine ⟨fun _ => ?_, fun hf => absurd (hNea0.symm.trans hf) (by decide)⟩
    by_cases ha3 : tag = 0xa3
    · have hNe : (BitVec.setWidth 32 tag.toBitVec != 163#32) = false := by rw [ha3]; rfl
      exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide), fun _ =>
        hJC () mB (hJB () mB (hJA () mB (hJOk () mB ⟨hRegB, by rw [ha3]; simp [sanItemOk]⟩)))⟩
    have hNea3 : (BitVec.setWidth 32 tag.toBitVec != 163#32) = true := by
      rw [bne_iff_ne]; intro heq; exact ha3 ((bv8_zext32_eq_iff tag 0xa3).mp heq)
    refine ⟨fun _ => ?_, fun hf => absurd (hNea3.symm.trans hf) (by decide)⟩
    by_cases ha5 : tag = 0xa5
    · have hNe : (BitVec.setWidth 32 tag.toBitVec != 165#32) = false := by rw [ha5]; rfl
      exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide), fun _ =>
        hJC () mB (hJB () mB (hJA () mB (hJOk () mB ⟨hRegB, by rw [ha5]; simp [sanItemOk]⟩)))⟩
    have hNea5 : (BitVec.setWidth 32 tag.toBitVec != 165#32) = true := by
      rw [bne_iff_ne]; intro heq; exact ha5 ((bv8_zext32_eq_iff tag 0xa5).mp heq)
    refine ⟨fun _ => ?_, fun hf => absurd (hNea5.symm.trans hf) (by decide)⟩
    have hItemF : ¬ sanItemOk tag gn := by
      unfold sanItemOk
      simp only [ha0, h81, h82, ha3, ha4, ha5, h86, h87, h88, ↓reduceIte]; exact id
    exact hFail mB hRegB hItemF

/-- Canonical FrameCalc V2.9 WP proof for `asym_validate_san_ext`. -/
public theorem asym_validate_san_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro)) :
    ∀ a m Q X, asymValidateSanExtSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_validate_san_ext_body a m Q X := by
  rintro ⟨valPtr, outSanPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_validate_san_ext_body
  dsimp only [asymValidateSanExtSpec] at hspec
  by_cases hv0 : valPtr = 0#64
  · subst hv0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hv0 ?_
  by_cases ho0 : outSanPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne ho0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hv0 h; exact ho0 h)] at hspec
  obtain ⟨hNull0, valCbs, bs, R, hbsLen, hValDataNe, hValNW, hm0, hfb0, hMatch⟩ := hspec
  obtain ⟨mR, hmR_sp, hR⟩ := sep_exists_split (by fperm hm0 :
    (R ⋆ (Eq (valCbs.At valPtr) ⋆ region outSanPtr 16)) m)
  have hm0Eq : (Eq (valCbs.At valPtr) ⋆ region outSanPtr 16 ⋆ Eq mR) m := by fperm hmR_sp
  refine wpRoInd_sa_cbs_copy_ro (by fperm hm0 : (Eq (valCbs.At valPtr) ⋆ _) m)
    fun pVal m1 hm1 hDisj1 hRegValRo hNull1 dVal hdVal => ?_
  obtain ⟨hNull1', hpValNe⟩ := hNull1 hNull0
  refine wpRoInd_sa_cbs_init (dArg := Arg.imm 0#64) (lArg := Arg.imm 0#64) hm1
    fun pSeq m2 hm2 hDisj2 hRegSeqRo hNull2 dSeq hdSeq => ?_
  obtain ⟨hNull2', hpSeqNe⟩ := hNull2 hNull1'
  have hUnwFail0 : ∀ mF, (region pSeq 16 ⋆ region pVal 16 ⋆ Eq m) mF →
      parseSanExt bs = none → dSeq (0#32, ()) mF := fun mF hmF hNone => by
    rw [hNone] at hMatch
    exact hdSeq (0#32, ()) mF (region pVal 16 ⋆ Eq m) (by fperm hmF) fun _ h1 =>
      hdVal (0#32, ()) _ (Eq m) (by fperm h1) fun _ heq => heq ▸ hMatch m hm0
  by_cases hd0 : valCbs.data = 0#64
  · have hnil : bs = [] := Classical.byContradiction fun hne => hValDataNe hne hd0
    subst hnil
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
      exact hUnwFail0 m2 (by fperm r2) rfl
  have hTag30 : UInt8.ofBitVec ((48 : BitVec 32).setWidth 8) = 0x30 := rfl
  have hfb2 : WebPkiFrameBytesReadable ro m2 (Eq m) valCbs.data bs := by
    have hbr := webPkiFrameBytesReadable_to_bytesReadable (by fperm hm0) hfb0
    exact fbr_of_br_eq hbr fun hd => hDisj2 (hDisj1 hd)
  have hm2R : (Eq (valCbs.At pVal) ⋆ region pSeq 16 ⋆ Eq m) m2 := by
    have r := cbs_At_to_region (p := pSeq) hm2; fperm r
  refine wpRoInd_call_der24_u32_jnz (R := Eq m) hDer hpValNe hpSeqNe hd0 hbsLen hm2R hfb2 ?_ ?_
  · intro hNone; rw [hTag30] at hNone
    have r := cbs_At_to_region (p := pVal) (by fperm hm2R)
    exact hUnwFail0 m2 (by fperm r) (by unfold parseSanExt; simp [hNone])
  · intro seqBs rem0 m3 hD30 _ hSum30 _ _ hm3 hdom3 _ hfbSeq3
    rw [hTag30] at hD30
    refine ⟨BitVec.ofNat 64 rem0.length, load_cbs_len_ro (p := pVal) (by fperm hm3), ?_⟩
    cases rem0 with
    | cons r0 rs =>
      have hNe0 : (BitVec.ofNat 64 (r0 :: rs).length != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have h0 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := valCbs.len.isLt; omega : (r0 :: rs).length < 2 ^ 64)] at h0
        simp at h0
      refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
      have r1 := cbs_At_to_region (p := pSeq) (by fperm hm3)
      have r2 := cbs_At_to_region (p := pVal) (by fperm r1)
      exact hUnwFail0 m3 (by fperm r2) (by unfold parseSanExt; simp [hD30])
    | nil =>
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      refine ⟨BitVec.ofNat 64 seqBs.length, load_cbs_len_ro (p := pSeq) (by fperm hm3), ?_⟩
      cases seqBs with
      | nil =>
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        have r1 := cbs_At_to_region (p := pSeq) (by fperm hm3)
        have r2 := cbs_At_to_region (p := pVal) (by fperm r1)
        exact hUnwFail0 m3 (by fperm r2) (by unfold parseSanExt; simp [hD30])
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
        refine ⟨cSeq3.data, load_cbs_data_ro (p := pSeq) (by fperm hm3),
          cSeq3.len, load_cbs_len_ro (p := pSeq) (by fperm hm3), ?_⟩
        have hm3Exp : (Eq (cSeq3.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆
            Eq (valCbs.At valPtr) ⋆ region outSanPtr 16 ⋆ Eq mR) m3 := by
          have h1 := sep_subst_eq_l (by fperm hm3) hm0Eq; fperm h1
        obtain ⟨cOutOld, hm3Out⟩ :=
          region_to_cbs_At (by fperm hm3Exp : (region outSanPtr 16 ⋆ _) m3)
        rw [cbs_At_eq_sep] at hm3Out
        obtain ⟨hs1, hm4a⟩ := store_cell64 cSeq3.data
          (by fperm hm3Out : (cell64 outSanPtr cOutOld.data ⋆ _) m3)
        refine ⟨hs1, ?_⟩
        obtain ⟨hs2, hm4b⟩ := store_cell64 cSeq3.len
          (by fperm hm4a : (cell64 (outSanPtr + 8#64) cOutOld.len ⋆ _) _)
        refine ⟨hs2, ?_⟩
        let m4 := storeMem (storeMem m3 i64 outSanPtr cSeq3.data) i64 (outSanPtr + 8#64) cSeq3.len
        have hm4C : (Eq (cSeq3.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆
            (Eq (valCbs.At valPtr) ⋆ Eq (cSeq3.At outSanPtr) ⋆ Eq mR)) m4 := by
          have h1 : (Eq (cSeq3.At outSanPtr) ⋆ Eq (cSeq3.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆
              Eq (valCbs.At valPtr) ⋆ Eq mR) m4 := by rw [cbs_At_eq_sep]; fperm hm4b
          fperm h1
        obtain ⟨mOut, hm4OutSp, hmOut⟩ := sep_exists_split (by fperm hm4C :
          ((Eq (valCbs.At valPtr) ⋆ Eq (cSeq3.At outSanPtr) ⋆ Eq mR) ⋆
            (Eq (cSeq3.At pSeq) ⋆ Eq (cVal3.At pVal))) m4)
        have hdomOut : ∀ k, k ∈ m ↔ k ∈ mOut :=
          sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
            (fun _ _ => cbs_region_same_dom)) hm0Eq hmOut
        have hNullOut : webPkiNullReserved ro mOut := nullReserved_of_same_dom hdomOut hNull0
        have hmOutR : (Eq (valCbs.At valPtr) ⋆ Eq (cSeq3.At outSanPtr) ⋆ R) mOut := by
          have h1 := sep_subst_eq_l (by fperm hmOut) hR; fperm h1
        have hm4Sep : (Eq (cSeq3.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆ Eq mOut) m4 := by fperm hm4OutSp
        have hDisjOut : m.inter ro.mem = ∅ → mOut.inter ro.mem = ∅ :=
          mem_inter_ro_of_same_dom hdomOut
        have hDisj4 : m.inter ro.mem = ∅ → m4.inter ro.mem = ∅ :=
          fun hd => sep_inter_ro_2reg hRegSeqRo hRegValRo hm4Sep (hDisjOut hd)
        have hfbSeq4 : WebPkiFrameBytesReadable ro m4 (Eq mOut) cSeq3.data (s0 :: sRest) := by
          have hfb0Eq : WebPkiFrameBytesReadable ro m (Eq mR) valCbs.data bs := by
            rcases hfb0 with hram | hro
            · exact Or.inl fun mr hmr => hmr ▸ hram mR hR
            · exact Or.inr hro
          have hfbOutBs : WebPkiFrameBytesReadable ro m4 (Eq mOut) valCbs.data bs :=
            frameBytesReadable_weaken_R (frameBytesReadable_ro_inter hfb0Eq hDisj4)
              fun mr hmr => by rw [← hmr]; exact ⟨Eq (valCbs.At valPtr) ⋆ Eq (cSeq3.At outSanPtr),
                by fperm hmOut⟩
          have h1 := frameBytesReadable_slice hfbOutBs (off := hdr0) (len := (s0 :: sRest).length)
            (by omega) (hbsLen ▸ Nat.le_of_lt valCbs.len.isLt)
          exact (derGetTlv24_some_slice hD30).2.2.1.symm ▸ h1
        have hParseEq : (parseSanExt bs).isSome =
            (parseGeneralNamesAux (s0 :: sRest).length (s0 :: sRest)).isSome := by
          unfold parseSanExt; simp [hD30]
        have hRetFail : ∀ mF, (region pSeq 16 ⋆ region pVal 16 ⋆ Eq mOut) mF →
            (parseGeneralNamesAux (s0 :: sRest).length (s0 :: sRest)).isSome = false →
            dSeq (0#32, ()) mF := fun mF hmF hNone => by
          have hP : parseSanExt bs = none :=
            Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (hParseEq ▸ hNone))
          rw [hP] at hMatch
          exact hdSeq (0#32, ()) mF (region pVal 16 ⋆ Eq mOut) (by fperm hmF) fun _ h1 =>
            hdVal (0#32, ()) _ (Eq mOut) (by fperm h1) fun _ heq => by
              subst heq
              have rOut := cbs_At_to_region (p := outSanPtr) (by fperm hmOutR)
              exact hMatch mOut (by fperm rOut)
        have hRetOk : ∀ mF, (region pSeq 16 ⋆ region pVal 16 ⋆ Eq mOut) mF →
            (parseGeneralNamesAux (s0 :: sRest).length (s0 :: sRest)).isSome = true →
            dSeq (1#32, ()) mF := fun mF hmF hSome => by
          obtain ⟨sans, hSans⟩ := Option.isSome_iff_exists.mp (hParseEq ▸ hSome)
          rw [hSans, hD30] at hMatch; dsimp only at hMatch
          exact hdSeq (1#32, ()) mF (region pVal 16 ⋆ Eq mOut) (by fperm hmF) fun _ h1 =>
            hdVal (1#32, ()) _ (Eq mOut) (by fperm h1) fun _ heq => by
              subst heq; exact hMatch mOut hmOutR
        refine wpRoInd_loop_group (fun remL () mL =>
            ∃ (cSeq : CBS) (curBs : List UInt8),
              remL = curBs.length ∧ curBs.length = cSeq.len.toNat ∧
              (curBs ≠ [] → cSeq.data ≠ 0#64) ∧ cSeq.data.toNat + curBs.length < 2 ^ 64 ∧
              webPkiNullReserved ro mL ∧ (m.inter ro.mem = ∅ → mL.inter ro.mem = ∅) ∧
              (Eq (cSeq.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆ Eq mOut) mL ∧
              WebPkiFrameBytesReadable ro mL (Eq mOut) cSeq.data curBs ∧
              (parseGeneralNamesAux curBs.length curBs).isSome =
                (parseGeneralNamesAux (s0 :: sRest).length (s0 :: sRest)).isSome)
          ?_ fun J hJ =>
            hJ (s0 :: sRest).length () m4
              ⟨cSeq3, s0 :: sRest, rfl,
                by dsimp only [cSeq3]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                  have := valCbs.len.isLt; omega)],
                fun _ => ptr_add_ne_zero hd0 hValNW (by omega),
                ptr_add_no_wrap hValNW (by omega),
                nullReserved_of_sep_eq hNullOut
                  (by fperm hm4Sep : (Eq mOut ⋆ (Eq (cSeq3.At pSeq) ⋆ Eq (cVal3.At pVal))) m4),
                hDisj4, hm4Sep, hfbSeq4, rfl⟩
        rintro J _ ⟨⟩ mL ih ⟨cSeq, curBs, hRem, hcurLen, hDataNe, hNW, hNullL, hDisjL,
          hmL, hfbL, hInv⟩
        subst hRem; dsimp only [Blocks.get]
        refine ⟨cSeq.len, load_cbs_len_ro (p := pSeq) (by fperm hmL), ?_⟩
        cases curBs with
        | nil =>
          have hl0 : cSeq.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hcurLen]; rfl)
          have hgt : (0#64 : BitVec 64).ult cSeq.len = false := by rw [hl0]; rfl
          refine ⟨fun ht => absurd (hgt.symm.trans ht) (by decide), fun _ => ?_⟩
          have r1 := cbs_At_to_region (p := pSeq) (by fperm hmL)
          have r2 := cbs_At_to_region (p := pVal) (by fperm r1)
          exact hRetOk mL (by fperm r2) (by rw [← hInv]; rfl)
        | cons tag rest0 =>
          have hgt : (0#64 : BitVec 64).ult cSeq.len = true := by
            simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
            rw [← hcurLen]; simp
          refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
          have hDataNe' : cSeq.data ≠ 0#64 := hDataNe (List.cons_ne_nil _ _)
          have hBrCur : BytesReadable ro mL cSeq.data (tag :: rest0) :=
            webPkiFrameBytesReadable_to_bytesReadable (by fperm hmL) hfbL
          have hLd0 := load_byte_of_bytesReadable hBrCur (i := 0) (by simp)
            (hcurLen ▸ cSeq.len.isLt)
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLd0
          refine ⟨cSeq.data, load_cbs_data_ro (p := pSeq) (by fperm hmL), tag.toBitVec, by
            dsimp only [Arg.val, lift2, i64]
            rw [show BitVec.signExtend 64 0 = 0#64 by decide, BitVec.add_zero]; exact hLd0, ?_⟩
          refine wpRoInd_sa_cbs_zero (H := Eq mL) rfl fun pGn mA hmA hDisjA hNullA dGn hdGn => ?_
          obtain ⟨hNullA', hpGnNe⟩ := hNullA hNullL
          have hmAS : (Eq (cSeq.At pSeq) ⋆ region pGn 16 ⋆ Eq (cVal3.At pVal) ⋆ Eq mOut) mA := by
            have h1 := sep_subst_eq_l (by fperm hmA) hmL; fperm h1
          have hfbA : WebPkiFrameBytesReadable ro mA (Eq (cVal3.At pVal) ⋆ Eq mOut)
              cSeq.data (tag :: rest0) :=
            frameBytesReadable_weaken_R (frameBytesReadable_ro_inter hfbL hDisjA)
              fun _ hmr => ⟨Eq (cVal3.At pVal), by fperm hmr⟩
          have hFailGn : ∀ mF,
              (region pGn 16 ⋆ region pSeq 16 ⋆ region pVal 16 ⋆ Eq mOut) mF →
              (parseGeneralNamesAux (s0 :: sRest).length (s0 :: sRest)).isSome = false →
              dGn (1000#32, 0#32, ()) mF := fun mF hmF hNone =>
            hdGn (1000#32, 0#32, ()) mF (region pSeq 16 ⋆ region pVal 16 ⋆ Eq mOut) (by fperm hmF)
              fun m' hm' =>
                ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
                 fun _ => hRetFail m' hm' hNone⟩
          refine wpRoInd_call_der24_get_tlv (R := Eq (cVal3.At pVal) ⋆ Eq mOut)
            hDer hpSeqNe hpGnNe hDataNe' hcurLen (by fperm hmAS) hfbA ?_ ?_
          · intro hNone; dsimp only [Arg.val] at hNone
            rw [show UInt8.ofBitVec tag.toBitVec = tag from rfl] at hNone
            refine wpRoInd_jnz_ne0_0 ?_
            have hF : (parseGeneralNamesAux (s0 :: sRest).length (s0 :: sRest)).isSome = false := by
              rw [← hInv]; simp [parseGeneralNamesAux, hNone]
            have r1 := cbs_At_to_region (p := pSeq) (by fperm hmAS)
            have r2 := cbs_At_to_region (p := pVal) (by fperm r1)
            exact hFailGn mA (by fperm r2) hF
          · intro gn rest mB hD _ hSum _ _ hmB hdomB _ hfbGnB
            dsimp only [Arg.val] at hD
            rw [show UInt8.ofBitVec tag.toBitVec = tag from rfl] at hD
            refine wpRoInd_jnz_ne0_1 ?_
            have hNullB : webPkiNullReserved ro mB := nullReserved_of_same_dom hdomB hNullA'
            let hdr := (tag :: rest0).length - (gn.length + rest.length)
            let cSeq' : CBS := ⟨cSeq.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 gn.length,
              BitVec.ofNat 64 rest.length⟩
            let cGn : CBS := ⟨cSeq.data + BitVec.ofNat 64 hdr, BitVec.ofNat 64 gn.length⟩
            have hGnLen : gn.length = cGn.len.toNat := by
              dsimp only [cGn]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                have := cSeq.len.isLt; omega)]
            have hRestLen : rest.length = cSeq'.len.toNat := by
              dsimp only [cSeq']; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                have := cSeq.len.isLt; omega)]
            have hSeq'Data : cSeq'.data = cSeq.data + BitVec.ofNat 64 (hdr + gn.length) := by
              simp only [cSeq', BitVec.ofNat_add, BitVec.add_assoc]
            have hfbGnW : WebPkiFrameBytesReadable ro mB
                (Eq (cSeq'.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆ Eq mOut) cGn.data gn :=
              frameBytesReadable_weaken_R hfbGnB fun _ hmr => ⟨Eq (cSeq'.At pSeq), by fperm hmr⟩
            have hfbRestM : WebPkiFrameBytesReadable ro mB (Eq mOut) cSeq'.data rest := by
              have h1 := frameBytesReadable_slice
                (frameBytesReadable_ro_inter hfbL fun hd =>
                  mem_inter_ro_of_same_dom hdomB (hDisjA hd))
                (off := hdr + gn.length) (len := rest.length)
                (by omega) (hcurLen ▸ Nat.le_of_lt cSeq.len.isLt)
              rw [← hSeq'Data,
                List.take_of_length_le (by simp [List.length_drop, hdr]; omega)] at h1
              exact (derGetTlv24_some_slice hD).2.2.2.symm ▸ h1
            have hStepInv := parseGeneralNamesAux_cons_isSome hD
            refine san_validate_item_stage (S := Eq (cSeq'.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆ Eq mOut)
              hDer hName hpGnNe hNullB hGnLen
              (fun _ => ptr_add_ne_zero hDataNe' hNW (by omega))
              (ptr_add_no_wrap hNW (by omega)) (by fperm hmB) hfbGnW ?_ ?_
            · intro mF hmF hItemT
              refine hdGn (0#32, 0#32, ()) mF
                (Eq (cSeq'.At pSeq) ⋆ Eq (cVal3.At pVal) ⋆ Eq mOut) (by fperm hmF) fun m' hm' =>
                  ⟨fun _ => ?_,
                   fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
              have hDisj' : m.inter ro.mem = ∅ → m'.inter ro.mem = ∅ :=
                fun hd => sep_inter_ro_2reg hRegSeqRo hRegValRo hm' (hDisjOut hd)
              have hNull' : webPkiNullReserved ro m' :=
                nullReserved_of_sep_eq hNullOut (by fperm hm' : (Eq mOut ⋆ _) m')
              have hfbRest' : WebPkiFrameBytesReadable ro m' (Eq mOut) cSeq'.data rest :=
                frameBytesReadable_ro_inter hfbRestM fun hdB =>
                  hDisj' (mem_inter_ro_of_sub (fun k hk =>
                    (hdomB k).mp (mem_of_sep_eq_l
                      (by fperm hmAS : (Eq mOut ⋆
                        (Eq (cSeq.At pSeq) ⋆ region pGn 16 ⋆ Eq (cVal3.At pVal))) mA)
                      ((hdomOut k).mp hk))) hdB)
              have hInv' : (parseGeneralNamesAux rest.length rest).isSome =
                  (parseGeneralNamesAux (s0 :: sRest).length (s0 :: sRest)).isSome := by
                rw [← hInv]; apply Bool.eq_iff_iff.mpr
                rw [hStepInv]; exact ⟨fun h => ⟨hItemT, h⟩, fun h => h.2⟩
              exact ih rest.length () m' (by omega)
                ⟨cSeq', rest, rfl, hRestLen,
                  fun _ => hSeq'Data ▸ ptr_add_ne_zero hDataNe' hNW (by omega),
                  by rw [hSeq'Data]; exact ptr_add_no_wrap hNW (by omega),
                  hNull', hDisj', hm', hfbRest', hInv'⟩
            · intro mF hmF hItemF
              have r1 := cbs_At_to_region (p := pSeq) (by fperm hmF)
              have r2 := cbs_At_to_region (p := pVal) (by fperm r1)
              have hFalse : (parseGeneralNamesAux (s0 :: sRest).length (s0 :: sRest)).isSome =
                  false := by
                rw [← hInv]; apply Bool.eq_false_iff.mpr; intro ht
                exact hItemF (hStepInv.mp ht).1
              exact hFailGn mF (by fperm r2) hFalse

#assert_std3 asym_validate_san_ext_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
