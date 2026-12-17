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
# FrameCalc V2.9 WP Proof for `bssl_x509_name_eq_canon`

Proves `bssl_x509_name_eq_canon_wp` against `bsslX509NameEqCanonSpec ro` (RFC 5280 §7.1
canonicalized X.509 `Name` equality matching `Ref.WebPki.namesMatchCanon`).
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
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem parseNameRdnsAux_fuel_indep_local :
    ∀ (f1 f2 : Nat) (bs : List UInt8), bs.length ≤ f1 → bs.length ≤ f2 →
      parseNameRdnsAux f1 bs = parseNameRdnsAux f2 bs
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, bs, h1, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | _ + 1, 0, bs, _, h2 => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | f1 + 1, f2 + 1, bs, h1, h2 => by
    unfold parseNameRdnsAux
    cases bs with
    | nil => rfl
    | cons b0 tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases h31 : derGetTlv24 (b0 :: tl) 0x31 with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨rdn, rest⟩
        obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv24_some_slice h31
        dsimp only; split
        · rfl
        · cases parseRdnAtvsAux rdn.length rdn with
          | none => rfl
          | some _ =>
            have hbl : (b0 :: tl).length = tl.length + 1 := rfl
            rw [parseNameRdnsAux_fuel_indep_local f1 f2 rest (by omega) (by omega)]

private theorem parseRdnAtvsAux_ne_nil_of_ne_nil {bs : List UInt8} {ra : List NameAtv}
    (hne : bs ≠ []) (hp : parseRdnAtvsAux bs.length bs = some ra) : ra ≠ [] := by
  rcases bs with _ | ⟨b0, tl⟩
  · exact absurd rfl hne
  · simp only [List.length_cons, parseRdnAtvsAux, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte] at hp
    cases h30 : derGetTlv24 (b0 :: tl) 0x30 with
    | none => rw [h30] at hp; cases hp
    | some p1 =>
      rcases p1 with ⟨atv, rest⟩; rw [h30] at hp; dsimp only at hp
      cases h06 : derGetTlv24 atv 0x06 with
      | none => rw [h06] at hp; cases hp
      | some p2 =>
        rcases p2 with ⟨oid, atv1⟩; rw [h06] at hp; dsimp only at hp
        split at hp; · cases hp
        split at hp; · cases hp
        cases hvt : derGetTlv24 atv1 (atv1.getD 0 0) with
        | none => rw [hvt] at hp; cases hp
        | some p3 =>
          rcases p3 with ⟨val, r3⟩; rw [hvt] at hp
          cases r3 with
          | cons _ _ => cases hp
          | nil =>
            cases hr : parseRdnAtvsAux tl.length rest with
            | none => rw [hr] at hp; cases hp
            | some tl' =>
              rw [hr] at hp; simp only [Option.map_some, Option.some.injEq] at hp
              subst hp; simp

private theorem parseDerNameRdns_unfold_ne_nil {bs : List UInt8} (hne : bs ≠ []) :
    parseDerNameRdns bs =
      match derGetTlv24 bs 0x31 with
      | none => none
      | some (rdn, rest) =>
        if rdn.isEmpty then none
        else match parseRdnAtvsAux rdn.length rdn with
        | none => none
        | some atvs => (parseDerNameRdns rest).map (atvs :: ·) := by
  rcases bs with _ | ⟨b0, tl⟩
  · exact absurd rfl hne
  · unfold parseDerNameRdns
    simp only [List.length_cons, parseNameRdnsAux, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte]
    cases h31 : derGetTlv24 (b0 :: tl) 0x31 with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨rdn, rest⟩
      obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv24_some_slice h31
      dsimp only; split
      · rfl
      · cases parseRdnAtvsAux rdn.length rdn with
        | none => rfl
        | some _ =>
          have hbl : (b0 :: tl).length = tl.length + 1 := rfl
          rw [parseNameRdnsAux_fuel_indep_local tl.length rest.length rest (by omega)
            (Nat.le_refl _)]

private theorem namesMatchCanon_nil_left {b : List UInt8} (hne : b ≠ []) :
    namesMatchCanon [] b = false := by
  unfold namesMatchCanon
  rw [parseDerNameRdns_unfold_ne_nil hne]
  cases derGetTlv24 b 0x31 with
  | none => rfl
  | some p =>
    rcases p with ⟨rdn, rest⟩; dsimp only
    cases rdn.isEmpty with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases parseRdnAtvsAux rdn.length rdn with
      | none => rfl
      | some atvs =>
        cases parseDerNameRdns rest with
        | none => rfl
        | some tl => rfl

private theorem namesMatchCanon_nil_right {a : List UInt8} (hne : a ≠ []) :
    namesMatchCanon a [] = false := by
  unfold namesMatchCanon
  rw [parseDerNameRdns_unfold_ne_nil hne]
  cases derGetTlv24 a 0x31 with
  | none => rfl
  | some p =>
    rcases p with ⟨rdn, rest⟩; dsimp only
    cases rdn.isEmpty with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases parseRdnAtvsAux rdn.length rdn with
      | none => rfl
      | some atvs =>
        cases parseDerNameRdns rest with
        | none => rfl
        | some tl => rfl

private theorem namesMatchCanon_unfold_ne_nil {a b : List UInt8} (ha : a ≠ []) (hb : b ≠ []) :
    namesMatchCanon a b =
      match derGetTlv24 a 0x31 with
      | none => false
      | some (rdnA, restA) =>
        if rdnA.isEmpty then false
        else match derGetTlv24 b 0x31 with
        | none => false
        | some (rdnB, restB) =>
          if rdnB.isEmpty then false
          else
            let ok := match parseRdnAtvsAux rdnA.length rdnA, parseRdnAtvsAux rdnB.length rdnB with
              | some ra, some rb =>
                !ra.isEmpty && ra.length == rb.length && decide (ra.length ≤ 64) &&
                  rdnListBijects ra rb
              | _, _ => false
            if ok then namesMatchCanon restA restB else false := by
  unfold namesMatchCanon
  rw [parseDerNameRdns_unfold_ne_nil ha, parseDerNameRdns_unfold_ne_nil hb]
  cases h31a : derGetTlv24 a 0x31 with
  | none => rfl
  | some pa =>
    rcases pa with ⟨rdnA, restA⟩; dsimp only
    cases hEa : rdnA.isEmpty with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h31b : derGetTlv24 b 0x31 with
      | none =>
        cases parseRdnAtvsAux rdnA.length rdnA with
        | none => rfl
        | some _ => cases parseDerNameRdns restA <;> rfl
      | some pb =>
        rcases pb with ⟨rdnB, restB⟩; dsimp only
        cases hEb : rdnB.isEmpty with
        | true =>
          simp only [↓reduceIte]
          cases parseRdnAtvsAux rdnA.length rdnA with
          | none => rfl
          | some _ => cases parseDerNameRdns restA <;> rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hRdnANe : rdnA ≠ [] := by intro heq; subst heq; cases hEa
          cases hPa : parseRdnAtvsAux rdnA.length rdnA with
          | none => rfl
          | some ra =>
            cases hPb : parseRdnAtvsAux rdnB.length rdnB with
            | none => cases parseDerNameRdns restA <;> rfl
            | some rb =>
              have hraNe : ra ≠ [] := parseRdnAtvsAux_ne_nil_of_ne_nil hRdnANe hPa
              have hraEmptyF : ra.isEmpty = false := by cases ra <;> simp_all
              simp only [hraEmptyF, Bool.not_false, Bool.true_and]
              cases hRa : parseDerNameRdns restA with
              | none =>
                cases (ra.length == rb.length && decide (ra.length ≤ 64) && rdnListBijects ra rb)
                · rfl
                · rfl
              | some tla =>
                cases hRb : parseDerNameRdns restB with
                | none =>
                  cases (ra.length == rb.length && decide (ra.length ≤ 64) && rdnListBijects ra rb)
                  · rfl
                  · rfl
                | some tlb =>
                  simp only [Option.map_some]
                  cases hOk : (ra.length == rb.length && decide (ra.length ≤ 64) &&
                      rdnListBijects ra rb) with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, rdnSeqMatchesCanon]
                    simp only [Bool.and_eq_false_iff] at hOk
                    rcases hOk with (h11 | h12) | h2
                    · simp [h11]
                    · simp [h12]
                    · simp [h2]
                  | true =>
                    simp only [↓reduceIte, rdnSeqMatchesCanon]
                    simp only [Bool.and_eq_true] at hOk
                    simp [hOk.1.1, hOk.1.2, hOk.2]

private theorem der24_slice_cbs_props_local {ro : RoState} {m mPrev mNext : Mem 64}
    {c : CBS} {bs val rem : List UInt8} {tag : UInt8}
    (hD : derGetTlv24 bs tag = some (val, rem))
    (hcLen : bs.length = c.len.toNat) (hcNe : c.data ≠ 0#64)
    (hcWrap : c.data.toNat + bs.length < 2 ^ 64)
    (hdom : ∀ a, a ∈ mPrev ↔ a ∈ mNext)
    (hFb : WebPkiFrameBytesReadable ro mPrev (Eq m) c.data bs) :
    let hdr := bs.length - (val.length + rem.length)
    let cRem : CBS :=
      { data := c.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length
        len := BitVec.ofNat 64 rem.length }
    let cVal : CBS :=
      { data := c.data + BitVec.ofNat 64 hdr
        len := BitVec.ofNat 64 val.length }
    val.length = cVal.len.toNat ∧ rem.length = cRem.len.toNat ∧
    cVal.data ≠ 0#64 ∧ cVal.data.toNat + val.length < 2 ^ 64 ∧
    cRem.data ≠ 0#64 ∧ cRem.data.toNat + rem.length < 2 ^ 64 ∧
    WebPkiFrameBytesReadable ro mNext (Eq m) cVal.data val ∧
    WebPkiFrameBytesReadable ro mNext (Eq m) cRem.data rem := by
  obtain ⟨hhdr, hsum, hval, hrem⟩ := derGetTlv24_some_slice hD
  have hfit : bs.length < 2 ^ 64 := hcLen ▸ c.len.isLt
  let hdr := bs.length - (val.length + rem.length)
  have hRemData : c.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length =
      c.data + BitVec.ofNat 64 (hdr + val.length) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have hFbNext := frameBytesReadable_ro_inter hFb (mem_inter_ro_of_same_dom hdom)
  refine ⟨by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : val.length < 2 ^ 64)],
    by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem.length < 2 ^ 64)],
    ptr_add_ne_zero hcNe hcWrap (by omega), ptr_add_no_wrap hcWrap (by omega),
    hRemData ▸ ptr_add_ne_zero hcNe hcWrap (by omega),
    hRemData ▸ ptr_add_no_wrap hcWrap (by omega), ?_, ?_⟩
  · have hs := frameBytesReadable_slice hFbNext (off := hdr) (len := val.length)
      (by omega) (by omega)
    have hval' : (bs.drop hdr).take val.length = val := hval.symm
    rw [hval'] at hs; exact hs
  · have hs := frameBytesReadable_slice hFbNext (off := hdr + val.length) (len := rem.length)
      (by omega) (by omega)
    rw [List.take_of_length_le (by simp [List.length_drop]; omega), ← hRemData] at hs
    have hrem' : bs.drop (hdr + val.length) = rem := hrem.symm
    rw [hrem'] at hs; exact hs

private theorem wpRoInd_sa_cbs_copy_frame {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {H R : Mem 64 → Prop} {m m0 : Mem 64}
    {srcPtr : BitVec 64} {cbs : CBS}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : (H ⋆ Eq m0) m) (hsrc : (Eq (cbs.At srcPtr) ⋆ R) m0)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (Eq (cbs.At p) ⋆ H ⋆ Eq m0) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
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
  refine wpRoInd_sa_cbs_init (dArg := Arg.imm 0#64) (lArg := Arg.imm 0#64) hm
    fun p m1 hm1 hDisj1 _ hNull1 done hdone => ?_
  have hm1S := sep_subst_eq_l (by fperm hm1 : (Eq m0 ⋆ _) m1) hsrc
  refine ⟨cbs.data, load_cbs_data_ro (p := srcPtr) (by fperm hm1S), ?_⟩
  rw [cbs_At_eq_sep (p := p)] at hm1
  obtain ⟨hs1, hm2⟩ := store_cell64 cbs.data
    (by fperm hm1 : (cell64 p 0#64 ⋆ (cell64 (p + 8#64) 0#64 ⋆ (H ⋆ Eq m0))) m1)
  refine ⟨hs1, ?_⟩
  have hm2S := sep_subst_eq_l (by fperm hm2 : (Eq m0 ⋆ _) _) hsrc
  have hLdL : loadVal (roLoadMem ro.mem _) i64 (srcPtr + 8#64) = some cbs.len :=
    load_cbs_len_ro (p := srcPtr) (by fperm hm2S)
  refine ⟨cbs.len, hLdL, ?_⟩
  obtain ⟨hs2, hm3⟩ := store_cell64 cbs.len
    (by fperm hm2 : (cell64 (p + 8#64) 0#64 ⋆ (cell64 p cbs.data ⋆ (H ⋆ Eq m0))) _)
  refine ⟨hs2, ?_⟩
  have hm3c : (Eq (cbs.At p) ⋆ H ⋆ Eq m0)
      (storeMem (storeMem m1 i64 p cbs.data) i64 (p + 8#64) cbs.len) := by
    rw [cbs_At_eq_sep (p := p)]; fperm hm3
  exact hbody p _ hm3c
    (fun hd => storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint (hDisj1 hd) hs1) hs2)
    (fun hn => let ⟨hn1, hp⟩ := hNull1 hn
      ⟨nullReserved_of_store (nullReserved_of_store hn1), hp⟩)
    done hdone

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_name_eq_canon`. -/
public theorem bssl_x509_name_eq_canon_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hRdn : Γ.Has "asym_rdn_eq_canon" (asymRdnEqCanonSpec ro)) :
    ∀ a m Q X, bsslX509NameEqCanonSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_name_eq_canon_body a m Q X := by
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_name_eq_canon_body
  dsimp only [bsslX509NameEqCanonSpec] at hspec
  by_cases ha0 : aPtr = 0#64
  · subst ha0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne ha0 ?_
  by_cases hb0 : bPtr = 0#64
  · subst hb0; rw [ite_eq_left (Or.inr rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hb0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h; exact ha0 h; exact hb0 h)] at hspec
  obtain ⟨hNull, ca, cb, Ra, Rb, aBs, bBs, hmA, hmB, haLen, hbLen, haDataNe, haWrap, hbDataNe,
    hbWrap, hBrA, hBrB, hQ⟩ := hspec
  refine wpRoInd_sa_cbs_copy hmA fun pA m1 hm1 hDisj1 hNull1 dA hdA => ?_
  obtain ⟨hNull1', hpANe⟩ := hNull1 hNull
  refine wpRoInd_sa_cbs_copy_frame hm1 hmB fun pB m2 hm2 hDisj2 hNull2 dB hdB => ?_
  obtain ⟨hNull2', hpBNe⟩ := hNull2 hNull1'
  have hRet : ∀ (rc : BitVec 32) (cA cB : CBS) (mOut : Mem 64),
      (Eq (cA.At pA) ⋆ Eq (cB.At pB) ⋆ Eq m) mOut → Q (rc, ()) m → dB (rc, ()) mOut :=
    fun rc cA cB mOut hSep hq =>
      hdB (rc, ()) mOut (Eq (cA.At pA) ⋆ Eq m)
        (by have r := cbs_At_to_region (p := pB) (by fperm hSep); fperm r) fun m1' h1' =>
      hdA (rc, ()) m1' (Eq m)
        (by have r := cbs_At_to_region (p := pA) (by fperm h1'); fperm r) fun m0' h0' => h0' ▸ hq
  have hFbA2 : WebPkiFrameBytesReadable ro m2 (Eq m) ca.data aBs :=
    fbr_of_br_eq hBrA (fun hd => hDisj2 (hDisj1 hd))
  have hFbB2 : WebPkiFrameBytesReadable ro m2 (Eq m) cb.data bBs :=
    fbr_of_br_eq hBrB (fun hd => hDisj2 (hDisj1 hd))
  let LoopInv : Nat → Tup Val [] → Mem 64 → Prop := fun n () ml =>
    ∃ (cA cB : CBS) (bA bB : List UInt8),
      bA.length = n ∧ bA.length = cA.len.toNat ∧ bB.length = cB.len.toNat ∧
      (bA ≠ [] → cA.data ≠ 0#64) ∧ cA.data.toNat + bA.length < 2 ^ 64 ∧
      (bB ≠ [] → cB.data ≠ 0#64) ∧ cB.data.toNat + bB.length < 2 ^ 64 ∧
      (Eq (cA.At pA) ⋆ Eq (cB.At pB) ⋆ Eq m) ml ∧
      WebPkiFrameBytesReadable ro ml (Eq m) cA.data bA ∧
      WebPkiFrameBytesReadable ro ml (Eq m) cB.data bB ∧
      webPkiNullReserved ro ml ∧
      namesMatchCanon bA bB = namesMatchCanon aBs bBs
  refine wpRoInd_loop_group LoopInv ?_ fun Jl hJl =>
    hJl aBs.length () m2 ⟨ca, cb, aBs, bBs, rfl, haLen, hbLen, haDataNe, haWrap, hbDataNe, hbWrap,
      by fperm hm2, hFbA2, hFbB2, hNull2', rfl⟩
  intro Jl n () ml ih ⟨cA, cB, bA, bB, hbAlen, hcAlen, hcBlen, hcAdNe, hcAwrap, hcBdNe, hcBwrap,
    hmL, hFbAL, hFbBL, hNullL, hMatchEq⟩
  -- Join block `JExit`: exit when `!(a.len > 0 && b.len > 0)`
  refine wpRoInd_join_group (fun () me => me = ml ∧ (bA = [] ∨ bB = [])) ?_ ?_
  · rintro _ ⟨⟩ me ⟨rfl, hDone⟩
    refine wpRoInd_join_group (fun r me' => me' = me ∧
        r.1 = (if bA = [] ∧ bB = [] then 1#32 else 0#32)) ?_ ?_
    · rintro _ ⟨rc, ⟨⟩⟩ me' ⟨rfl, rfl⟩
      have hRes : namesMatchCanon aBs bBs = decide (bA = [] ∧ bB = []) := by
        rw [← hMatchEq]
        rcases hDone with rfl | rfl
        · cases bB with
          | nil => rfl
          | cons b0 bt => simp [namesMatchCanon_nil_left]
        · cases bA with
          | nil => rfl
          | cons a0 at' => simp [namesMatchCanon_nil_right]
      rw [hRes] at hQ
      have hQ' : Q (if bA = [] ∧ bB = [] then 1#32 else 0#32, ()) m := by
        by_cases h : bA = [] ∧ bB = [] <;> simpa [h] using hQ
      exact hRet _ cA cB me' hmL hQ'
    · intro Jret hJret
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      refine ⟨cA.len, load_cbs_len_ro (p := pA) (by fperm hmL), ?_⟩
      by_cases hA0 : bA = []
      · subst hA0
        have hcA0 : cA.len = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hcAlen.symm)
        rw [hcA0]; refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        refine ⟨cB.len, load_cbs_len_ro (p := pB) (by fperm hmL), ?_⟩
        by_cases hB0 : bB = []
        · subst hB0
          have hcB0 : cB.len = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hcBlen.symm)
          rw [hcB0]
          exact ⟨fun _ => hJret (1#32, ()) me ⟨rfl, rfl⟩, fun hf => absurd hf (by decide)⟩
        · have hcBne : (cB.len == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro hz
            exact hB0 (List.eq_nil_of_length_eq_zero (by rw [hcBlen, hz]; rfl))
          exact ⟨fun ht => absurd (hcBne.symm.trans ht) (by decide),
            fun _ => hJret (0#32, ()) me ⟨rfl, by simp [hB0]⟩⟩
      · have hcAne : (cA.len == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro hz
          exact hA0 (List.eq_nil_of_length_eq_zero (by rw [hcAlen, hz]; rfl))
        exact ⟨fun ht => absurd (hcAne.symm.trans ht) (by decide),
          fun _ => hJret (0#32, ()) me ⟨rfl, by simp [hA0]⟩⟩
  · intro JExit hJExit
    refine ⟨cA.len, load_cbs_len_ro (p := pA) (by fperm hmL), ?_⟩
    by_cases hA0 : bA = []
    · subst hA0
      have hcA0 : cA.len = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hcAlen.symm)
      rw [hcA0]
      exact ⟨fun ht => absurd ht (by decide), fun _ => hJExit () ml ⟨rfl, Or.inl rfl⟩⟩
    have hAgt : (0#64 : BitVec 64).ult cA.len = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
      have : 0 < bA.length := by cases bA with | nil => exact absurd rfl hA0 | cons _ _ => simp
      omega
    refine ⟨fun _ => ?_, fun hf => absurd (hAgt.symm.trans hf) (by decide)⟩
    refine ⟨cB.len, load_cbs_len_ro (p := pB) (by fperm hmL), ?_⟩
    by_cases hB0 : bB = []
    · subst hB0
      have hcB0 : cB.len = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hcBlen.symm)
      rw [hcB0]
      exact ⟨fun ht => absurd ht (by decide), fun _ => hJExit () ml ⟨rfl, Or.inr rfl⟩⟩
    have hBgt : (0#64 : BitVec 64).ult cB.len = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
      have : 0 < bB.length := by cases bB with | nil => exact absurd rfl hB0 | cons _ _ => simp
      omega
    refine ⟨fun _ => ?_, fun hf => absurd (hBgt.symm.trans hf) (by decide)⟩
    -- Body: stackalloc `rdn_a`, `rdn_b`
    refine wpRoInd_sa_cbs_zero hmL fun pRA mA hmRA hDisjA hNullA dRA hdRA => ?_
    obtain ⟨hNullA', hpRANe⟩ := hNullA hNullL
    refine wpRoInd_sa_cbs_zero hmRA fun pRB mB hmRB hDisjB hNullB dRB hdRB => ?_
    obtain ⟨hNullB', hpRBNe⟩ := hNullB hNullA'
    have hFbAB : WebPkiFrameBytesReadable ro mB (Eq m) cA.data bA :=
      frameBytesReadable_ro_inter (frameBytesReadable_ro_inter hFbAL hDisjA) hDisjB
    have hFbBB : WebPkiFrameBytesReadable ro mB (Eq m) cB.data bB :=
      frameBytesReadable_ro_inter (frameBytesReadable_ro_inter hFbBL hDisjA) hDisjB
    have hFailRB : ∀ (cA' cB' : CBS) (mOut : Mem 64),
        (Eq (cA'.At pA) ⋆ Eq (cB'.At pB) ⋆ region pRA 16 ⋆ region pRB 16 ⋆ Eq m) mOut →
        namesMatchCanon aBs bBs = false → dRB (1000#32, 0#32, ()) mOut :=
      fun cA' cB' mOut hmO hF => by
      rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      refine hdRB (1000#32, 0#32, ()) mOut (Eq (cA'.At pA) ⋆ Eq (cB'.At pB) ⋆ region pRA 16 ⋆ Eq m)
        (by fperm hmO) fun m1' h1' => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      refine hdRA (1000#32, 0#32, ()) m1' (Eq (cA'.At pA) ⋆ Eq (cB'.At pB) ⋆ Eq m) (by fperm h1')
        fun m2' h2' => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      exact ⟨fun ht => absurd ht (by decide), fun _ => hRet 0#32 cA' cB' m2' h2' hQ⟩
    -- 1) `bssl_der_get_tlv(&a, 0x31, &rdn_a)`
    refine wpRoInd_call_der24_u32_jnz hDer hpANe hpRANe (hcAdNe hA0) hcAlen
      (by fperm hmRB)
      (frameBytesReadable_weaken_R hFbAB
        (fun _ hmr => ⟨Eq (cB.At pB) ⋆ region pRB 16, by fperm hmr⟩)) ?_ ?_
    · intro hNone
      have hF : namesMatchCanon aBs bBs = false := by
        rw [← hMatchEq, namesMatchCanon_unfold_ne_nil hA0 hB0]
        have h31 : derGetTlv24 bA 0x31 = none := hNone; rw [h31]
      exact hFailRB cA cB mB (by fperm hmRB) hF
    · intro rdnA restA m3 hD31A hhdrA hsumA _ _ hm3 hdom3 _ _
      let hdrA := bA.length - (rdnA.length + restA.length)
      let cA' : CBS := { data := cA.data + BitVec.ofNat 64 hdrA + BitVec.ofNat 64 rdnA.length,
                         len := BitVec.ofNat 64 restA.length }
      let cRA : CBS := { data := cA.data + BitVec.ofNat 64 hdrA,
                         len := BitVec.ofNat 64 rdnA.length }
      obtain ⟨hRALen, hRestALen, hRANe, hRAWrap, hRestANe, hRestAWrap, hFbRA3, hFbRestA3⟩ :=
        der24_slice_cbs_props_local hD31A hcAlen (hcAdNe hA0) hcAwrap hdom3 hFbAB
      have hFbB3 : WebPkiFrameBytesReadable ro m3 (Eq m) cB.data bB :=
        frameBytesReadable_ro_inter hFbBB (mem_inter_ro_of_same_dom hdom3)
      have hNull3 : webPkiNullReserved ro m3 := nullReserved_of_same_dom hdom3 hNullB'
      refine ⟨cRA.len, load_cbs_len_ro (p := pRA) (by fperm hm3), ?_⟩
      by_cases hRA0 : rdnA.length = 0
      · have hnilRA : rdnA = [] := List.eq_nil_of_length_eq_zero hRA0
        have hEq0 : (cRA.len == 0#64) = true := by simp [cRA, hRA0]
        have hF : namesMatchCanon aBs bBs = false := by
          rw [← hMatchEq, namesMatchCanon_unfold_ne_nil hA0 hB0,
            show derGetTlv24 bA 0x31 = some (rdnA, restA) from hD31A, hnilRA]; rfl
        exact ⟨fun _ => hFailRB cA' cB m3
          (by have r := cbs_At_to_region (p := pRA) (by fperm hm3); fperm r) hF,
          fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
      have hRANe0 : (cRA.len == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro hz; have := congrArg BitVec.toNat hz
        rw [← hRALen] at this; exact hRA0 this
      have hRAEmptyF : rdnA.isEmpty = false := by
        rcases rdnA with _ | _
        · exact absurd rfl hRA0
        · rfl
      refine ⟨fun ht => absurd (hRANe0.symm.trans ht) (by decide), fun _ => ?_⟩
      -- 2) `bssl_der_get_tlv(&b, 0x31, &rdn_b)`
      refine wpRoInd_call_der24_u32_jnz hDer hpBNe hpRBNe (hcBdNe hB0) hcBlen
        (by fperm hm3)
        (frameBytesReadable_weaken_R hFbB3
          (fun _ hmr => ⟨Eq (cA'.At pA) ⋆ Eq (cRA.At pRA), by fperm hmr⟩)) ?_ ?_
      · intro hNone
        have hF : namesMatchCanon aBs bBs = false := by
          rw [← hMatchEq, namesMatchCanon_unfold_ne_nil hA0 hB0,
            show derGetTlv24 bA 0x31 = some (rdnA, restA) from hD31A]
          dsimp only; rw [hRAEmptyF]
          have h31 : derGetTlv24 bB 0x31 = none := hNone; simp [h31]
        exact hFailRB cA' cB m3
          (by have r := cbs_At_to_region (p := pRA) (by fperm hm3); fperm r) hF
      · intro rdnB restB m4 hD31B hhdrB hsumB _ _ hm4 hdom4 _ _
        let hdrB := bB.length - (rdnB.length + restB.length)
        let cB' : CBS := { data := cB.data + BitVec.ofNat 64 hdrB + BitVec.ofNat 64 rdnB.length,
                           len := BitVec.ofNat 64 restB.length }
        let cRB : CBS := { data := cB.data + BitVec.ofNat 64 hdrB,
                           len := BitVec.ofNat 64 rdnB.length }
        obtain ⟨hRBLen, hRestBLen, hRBNe, hRBWrap, hRestBNe, hRestBWrap, hFbRB4, hFbRestB4⟩ :=
          der24_slice_cbs_props_local hD31B hcBlen (hcBdNe hB0) hcBwrap hdom4 hFbB3
        have hFbRA4 : WebPkiFrameBytesReadable ro m4 (Eq m) cRA.data rdnA :=
          frameBytesReadable_ro_inter hFbRA3 (mem_inter_ro_of_same_dom hdom4)
        have hFbRestA4 : WebPkiFrameBytesReadable ro m4 (Eq m) cA'.data restA :=
          frameBytesReadable_ro_inter hFbRestA3 (mem_inter_ro_of_same_dom hdom4)
        have hNull4 : webPkiNullReserved ro m4 := nullReserved_of_same_dom hdom4 hNull3
        refine ⟨cRB.len, load_cbs_len_ro (p := pRB) (by fperm hm4), ?_⟩
        by_cases hRB0 : rdnB.length = 0
        · have hnilRB : rdnB = [] := List.eq_nil_of_length_eq_zero hRB0
          have hEq0 : (cRB.len == 0#64) = true := by simp [cRB, hRB0]
          have hF : namesMatchCanon aBs bBs = false := by
            rw [← hMatchEq, namesMatchCanon_unfold_ne_nil hA0 hB0,
              show derGetTlv24 bA 0x31 = some (rdnA, restA) from hD31A]
            dsimp only; rw [hRAEmptyF]
            simp only [Bool.false_eq_true, ↓reduceIte,
              show derGetTlv24 bB 0x31 = some (rdnB, restB) from hD31B, hnilRB]; rfl
          exact ⟨fun _ => hFailRB cA' cB' m4
            (by have r1 := cbs_At_to_region (p := pRA) (by fperm hm4)
                have r2 := cbs_At_to_region (p := pRB) (by fperm r1); fperm r2) hF,
            fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
        have hRBNe0 : (cRB.len == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro hz; have := congrArg BitVec.toNat hz
          rw [← hRBLen] at this; exact hRB0 this
        have hRBEmptyF : rdnB.isEmpty = false := by
          rcases rdnB with _ | _
          · exact absurd rfl hRB0
          · rfl
        refine ⟨fun ht => absurd (hRBNe0.symm.trans ht) (by decide), fun _ => ?_⟩
        -- 3) `asym_rdn_eq_canon(&rdn_a, &rdn_b)`
        let okRdn :=
          match parseRdnAtvsAux rdnA.length rdnA, parseRdnAtvsAux rdnB.length rdnB with
          | some ra, some rb =>
            !ra.isEmpty && ra.length == rb.length && decide (ra.length ≤ 64) && rdnListBijects ra rb
          | _, _ => false
        have hUnf : namesMatchCanon aBs bBs =
            if okRdn then namesMatchCanon restA restB else false := by
          rw [← hMatchEq, namesMatchCanon_unfold_ne_nil hA0 hB0,
            show derGetTlv24 bA 0x31 = some (rdnA, restA) from hD31A]
          dsimp only; rw [hRAEmptyF]
          simp only [Bool.false_eq_true, ↓reduceIte,
            show derGetTlv24 bB 0x31 = some (rdnB, restB) from hD31B, hRBEmptyF]; rfl
        refine wpRoInd_call_has hRdn (fun r m' => r.1 = (if okRdn then 1#32 else 0#32) ∧ m' = m4)
          ?_ ?_
        · dsimp only [asymRdnEqCanonSpec, vals, Arg.val]
          refine ⟨hNull4, cRA, cRB, _, _, rdnA, rdnB, by fperm hm4, by fperm hm4, hRALen, hRBLen,
            fun _ => hRANe, hRAWrap, fun _ => hRBNe, hRBWrap,
            bytesReadable_of_frame (by fperm hm4 : (_ ⋆ Eq m) m4) hFbRA4,
            bytesReadable_of_frame (by fperm hm4 : (_ ⋆ Eq m) m4) hFbRB4, rfl, rfl⟩
        · rintro ⟨rc, ⟨⟩⟩ m' ⟨hrc, hm'⟩; subst hrc; subst m'
          have hm4R : (Eq (cA'.At pA) ⋆ Eq (cB'.At pB) ⋆ region pRA 16 ⋆ region pRB 16 ⋆ Eq m) m4 :=
            by
              have r1 := cbs_At_to_region (p := pRA) (by fperm hm4)
              have r2 := cbs_At_to_region (p := pRB) (by fperm r1); fperm r2
          cases hOk : okRdn with
          | false =>
            refine wpRoInd_jnz_ne0_0 (hFailRB cA' cB' m4 hm4R (by rw [hUnf, hOk]; rfl))
          | true =>
            refine wpRoInd_jnz_ne0_1 ?_
            refine hdRB (0#32, 0#32, ()) m4
              (Eq (cA'.At pA) ⋆ Eq (cB'.At pB) ⋆ region pRA 16 ⋆ Eq m) (by fperm hm4R)
              fun m5 h5 => ?_
            dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
              CmpOp.evalBits, i32]
            refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
            refine hdRA (0#32, 0#32, ()) m5 (Eq (cA'.At pA) ⋆ Eq (cB'.At pB) ⋆ Eq m) (by fperm h5)
              fun m6 h6 => ?_
            dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
              CmpOp.evalBits, i32]
            refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
            have hm4AB : ((Eq (cA'.At pA) ⋆ Eq (cB'.At pB) ⋆ Eq m) ⋆
                (region pRA 16 ⋆ region pRB 16)) m4 := by fperm hm4R
            have hSub6 : ∀ a, a ∈ m6 → a ∈ m4 := by
              refine sep_eq_sub_dom ?_ h6 hm4AB
              exact same_dom_sep_2
                (same_dom_sep_2 (fun _ _ => cbs_At_same_dom) (fun _ _ => cbs_At_same_dom))
                (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl)
            have hNull6 : webPkiNullReserved ro m6 :=
              nullReserved_of_sep_eq hNull (by fperm h6 : (Eq m ⋆ _) m6)
            exact ih restA.length () m6 (by omega)
              ⟨cA', cB', restA, restB, rfl, hRestALen, hRestBLen, fun _ => hRestANe, hRestAWrap,
                fun _ => hRestBNe, hRestBWrap, h6,
                frameBytesReadable_ro_inter hFbRestA4 (mem_inter_ro_of_sub hSub6),
                frameBytesReadable_ro_inter hFbRestB4 (mem_inter_ro_of_sub hSub6),
                hNull6, by rw [hUnf, hOk]; rfl⟩

#assert_std3 bssl_x509_name_eq_canon_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
