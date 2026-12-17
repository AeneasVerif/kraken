/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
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
# FrameCalc WP Proof for `bssl_ecdsa_sig_der_decode`

Proves `bssl_ecdsa_sig_der_decode_wp` against `bsslEcdsaSigDerDecodeSpec ro`, refining
`Ref.ecdsaDerDecodeSig` (strict canonical `8..72` B ASN.1 DER `SEQUENCE { INTEGER r, INTEGER s }`
with `1 ≤ r, s < n256`, leaving memory untouched on every failure path).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem cbs_At_eq_cells' (p : BitVec 64) (cbs : CBS) :
    Eq (cbs.At p) = (cell64 p cbs.data ⋆ cell64 (p + 8#64) cbs.len) := by
  have hbytes : cbs.toBytes = Int.toBytes 8 cbs.data.toInt ++ Int.toBytes 8 cbs.len.toInt := rfl
  have hAt : cbs.At p = (Int.toBytes 8 cbs.data.toInt ++ Int.toBytes 8 cbs.len.toInt).At p := by
    change cbs.toBytes.At p = _; rw [hbytes]
  rw [hAt, Mem.At_append_sep _ _ p (by simp [Int.toBytes_length])]
  simp only [Int.toBytes_length, cell64]

private theorem cbs_to_region16 {p : BitVec 64} {cbs : CBS} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (cbs.At p) ⋆ F) m) : (region p 16 ⋆ F) m := by
  have hlen : cbs.toBytes.length = 16 := by
    change (Int.toBytes 8 cbs.data.toInt ++ Int.toBytes 8 cbs.len.toInt).length = 16
    simp [Int.toBytes_length]
  exact eq_At_to_region_sep (bs := cbs.toBytes) (n := 16) hlen hm

private theorem ecdsaDerParseInt32_02' (len0 : UInt8) (rest : List UInt8) :
    ecdsaDerParseInt32 (0x02 :: len0 :: rest) =
      let ilen := len0.toNat
      if ilen == 0 || ilen ≥ 0x80 || ilen > 33 || rest.length < ilen then none
      else
        let val := rest.take ilen
        let rem := rest.drop ilen
        match val with
        | [] => none
        | [0x00] => none
        | b0 :: tl =>
          if (b0 &&& 0x80) != 0 then none
          else if b0 == 0x00 then
            match tl with
            | b1 :: _ =>
              if (b1 &&& 0x80) == 0 || tl.length > 32 then none
              else some (List.replicate (32 - tl.length) 0 ++ tl, rem)
            | [] => none
          else if val.length > 32 then none
          else some (List.replicate (32 - val.length) 0 ++ val, rem) := rfl

private theorem parseInt32_some_bounds {bs be32 rem : List UInt8}
    (h : ecdsaDerParseInt32 bs = some (be32, rem)) :
    be32.length = 32 ∧ rem.length ≤ bs.length ∧ bs.drop (bs.length - rem.length) = rem := by
  cases bs with
  | nil => simp [ecdsaDerParseInt32] at h
  | cons t0 tl0 =>
    cases tl0 with
    | nil =>
      unfold ecdsaDerParseInt32 at h; split at h
      · rename_i he; cases he
      · simp at h
    | cons len0 rest =>
      by_cases ht : t0 = 0x02
      · subst ht; rw [ecdsaDerParseInt32_02'] at h; dsimp only at h
        split at h
        · simp at h
        · rename_i hok
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
          rcases hok with ⟨⟨⟨_, _⟩, _⟩, hle⟩
          have hge : len0.toNat ≤ rest.length := by omega
          cases hval : rest.take len0.toNat with
          | nil => rw [hval] at h; simp at h
          | cons b0 tl =>
            rw [hval] at h
            have hvl : (b0 :: tl).length = len0.toNat := by
              rw [← hval, List.length_take]; omega
            cases tl with
            | nil =>
              by_cases hb0 : b0 = 0
              · subst hb0; simp at h
              · split at h
                · simp at h
                · simp at h
                · rename_i b0' tl' he; injection he with hb' htl'; subst hb'; subst htl'
                  split at h
                  · simp at h
                  · split at h
                    · simp at h
                    · split at h
                      · simp at h
                      · injection h with hp; injection hp with hbe hrem
                        subst hbe; subst hrem
                        refine ⟨by simp, by simp; omega, ?_⟩
                        have hsub : (0x02 :: len0 :: rest).length - (rest.drop len0.toNat).length =
                            2 + len0.toNat := by simp; omega
                        rw [hsub, ← List.drop_drop, List.drop_succ_cons, List.drop_succ_cons,
                          List.drop_zero]
            | cons b1 tl1 =>
              split at h
              · simp at h
              · simp at h
              · rename_i b0' tl' _ he; injection he with hb0' htl'; subst hb0'; subst htl'
                split at h
                · simp at h
                · split at h
                  · split at h
                    · split at h
                      · simp at h
                      · injection h with hp; injection hp with hbe hrem
                        subst hbe; subst hrem
                        have htlL : (b1 :: tl1).length ≤ 32 := by
                          rename_i hcond
                          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
                            not_or] at hcond
                          omega
                        simp only [List.length_cons] at htlL
                        refine ⟨by simp; omega, by simp; omega, ?_⟩
                        have hsub : (0x02 :: len0 :: rest).length - (rest.drop len0.toNat).length =
                            2 + len0.toNat := by simp; omega
                        rw [hsub, ← List.drop_drop, List.drop_succ_cons, List.drop_succ_cons,
                          List.drop_zero]
                    · simp at h
                  · split at h
                    · simp at h
                    · injection h with hp; injection hp with hbe hrem
                      subst hbe; subst hrem
                      have hvl32 : (b0 :: b1 :: tl1).length ≤ 32 := by
                        rename_i hcond; omega
                      simp only [List.length_cons] at hvl32
                      refine ⟨by simp; omega, by simp; omega, ?_⟩
                      have hsub : (0x02 :: len0 :: rest).length - (rest.drop len0.toNat).length =
                          2 + len0.toNat := by simp; omega
                      rw [hsub, ← List.drop_drop, List.drop_succ_cons, List.drop_succ_cons,
                        List.drop_zero]
      · unfold ecdsaDerParseInt32 at h; split at h
        · rename_i he; injection he with h1; exact absurd h1 ht
        · simp at h

private theorem der_decode_sa_gen {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {sz al cnt : Nat} {Q' : Post [i32]} {X' : XPost} {H : Mem 64 → Prop}
    {mx : Mem 64} {k1 : Val i64 → Cont [i32] → Expr Val Cont [i32]}
    {k2 : Tup Val [i32] → Expr Val Cont [i32]}
    (hok : StackAllocOk sz al) (hfit : 8 + 8 * cnt ≤ sz) (hsz : sz ≤ 2 ^ 64) (hmx : H mx)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → (mx.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      ∀ d : Cont [i32],
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wpRoInd ro Γ Ψ Q' X' (k2 res) m') → d res m_out) →
      wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q' r m')
        (fun g cs xs m_out => (X' g cs xs ⋆ region p sz) m_out) (k1 p d) m1) :
    wpRoInd ro Γ Ψ Q' X' (.stackalloc sz al (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p)
        (ecdsaZeroU64From p 8 cnt (k1 p d))) k2) mx := by
  refine ⟨hok, fun p bs _ hbsL hroD mA hmA d hd => ?_⟩
  have hmReg : (region p sz ⋆ H) mA :=
    bytes_to_region_sep hbsL (by have h := sep_subst_eq_l hmA hmx; fperm h)
  have hdmA : mx.inter ro.mem = ∅ → mA.inter ro.mem = ∅ := by
    intro hmd; obtain ⟨a, b, hu, _, ha, hb'⟩ := sep_iff.mp hmA
    apply Std.ExtHashMap.ext_getElem?; intro kk
    have h1 : (mx.inter ro.mem)[kk]? = none := by rw [hmd]; simp
    have h2 : ((bs.At p).inter ro.mem)[kk]? = none := by rw [hroD]; simp
    by_cases hkr : kk ∈ ro.mem
    · simp [Std.ExtHashMap.getElem?_inter, hkr] at h1 h2 ⊢
      intro hkA; rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkA
      rcases hkA with hka | hkb
      · exact h1 (ha ▸ hka)
      · exact h2 (hb' ▸ hkb)
    · simp [hkr]
  have hst0 := store_region_off_u64 (off := 0) (by omega) hsz 0#64 hmReg
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst0
  refine ⟨hst0.1, ?_⟩
  have hzero : ∀ (off c : Nat) (mc : Mem 64), (region p sz ⋆ H) mc →
      (mx.inter ro.mem = ∅ → mc.inter ro.mem = ∅) → off + 8 * c ≤ sz →
      wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q' r m')
        (fun g cs xs m_out => (X' g cs xs ⋆ region p sz) m_out)
        (ecdsaZeroU64From p off c (k1 p d)) mc := by
    intro off c; induction c generalizing off with
    | zero =>
      intro mc hmc hdmc _
      exact hb p mc hmc hdmc d fun res m_out H' hsep hk =>
        hd res m_out (let ⟨m', h1, h2⟩ := sep_exists_split hsep; ⟨m', h1, hk m' h2⟩)
    | succ c ih =>
      intro mc hmc hdmc hle
      dsimp only [ecdsaZeroU64From, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val,
        lift2, i64]
      have hst := store_region_off_u64 (off := off) (by omega) hsz 0#64 hmc
      exact ⟨hst.1, ih (off + 8) _ hst.2
        (fun hmd => storeMem_inter_eq_empty_of_disjoint (hdmc hmd) hst.1) (by omega)⟩
  exact hzero 8 cnt _ hst0.2
    (fun hmd => storeMem_inter_eq_empty_of_disjoint (hdmA hmd) hst0.1) (by omega)

private theorem der_decode_parse_disj {ro : RoState} {pS pO : BitVec 64} {c0 c1 : CBS}
    {b0 b1 : List UInt8} {mK ma mb : Mem 64}
    (hbl : b0.length = b1.length) (hdma : ma.inter ro.mem = ∅)
    (hma : (Eq (c0.At pS) ⋆ Eq (b0.At pO) ⋆ Eq mK) ma)
    (hmb : (Eq (c1.At pS) ⋆ Eq (b1.At pO) ⋆ Eq mK) mb) : mb.inter ro.mem = ∅ := by
  obtain ⟨a1, k1, hu1, _, ha1, hk1⟩ := sep_iff.mp (by fperm hma :
    ((Eq (c0.At pS) ⋆ Eq (b0.At pO)) ⋆ Eq mK) ma)
  obtain ⟨a2, k2, hu2, _, ha2, hk2⟩ := sep_iff.mp (by fperm hmb :
    ((Eq (c1.At pS) ⋆ Eq (b1.At pO)) ⋆ Eq mK) mb)
  obtain ⟨s1, o1, hua1, _, hs1, ho1⟩ := sep_iff.mp ha1
  obtain ⟨s2, o2, hua2, _, hs2, ho2⟩ := sep_iff.mp ha2
  have hcL : ∀ c : CBS, c.toBytes.length = 16 := fun c => by
    change (Int.toBytes 8 c.data.toInt ++ Int.toBytes 8 c.len.toInt).length = 16
    simp [Int.toBytes_length]
  apply Std.ExtHashMap.ext_getElem?; intro kk
  have hn : (ma.inter ro.mem)[kk]? = none := by rw [hdma]; simp
  by_cases hkr : kk ∈ ro.mem
  · simp [Std.ExtHashMap.getElem?_inter, hkr] at hn ⊢
    intro hkb
    rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkb
    apply hn; rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases hkb with hka | hkk
    · left
      rw [← hua2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hka
      rw [← hua1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
      rcases hka with hks | hko
      · left; rw [← hs2] at hks; rw [← hs1]
        obtain ⟨j, hj, rfl⟩ := (mem_At_iff c1.toBytes pS kk).mp hks
        exact (mem_At_iff c0.toBytes pS _).mpr ⟨j, by rw [hcL c0]; rw [hcL c1] at hj; exact hj, rfl⟩
      · right; rw [← ho2] at hko; rw [← ho1]
        obtain ⟨j, hj, rfl⟩ := (mem_At_iff b1 pO kk).mp hko
        exact (mem_At_iff b0 pO _).mpr ⟨j, by omega, rfl⟩
    · exact Or.inr (hk1 ▸ hk2 ▸ hkk)
  · simp [hkr]

private theorem der_decode_fr_slice {ro : RoState} {outRsPtr derPtr : BitVec 64}
    {slen : UInt8} {body : List UInt8} {R P : Mem 64 → Prop} {m mx : Mem 64}
    {off : Nat} (hderLe : (0x30 :: slen :: body).length ≤ 2 ^ 64)
    (hm0 : (region outRsPtr 64 ⋆ R) m)
    (hfr : EcdsaFrameReadable ro m R derPtr (0x30 :: slen :: body))
    (hoff : off ≤ body.length) (hdmx : m.inter ro.mem = ∅ → mx.inter ro.mem = ∅)
    (hPm : ∀ mr, P mr → (Eq m ⋆ fun _ => True) mr) :
    EcdsaFrameReadable ro mx P (derPtr + BitVec.ofNat 64 (2 + off)) (body.drop off) := by
  have hdropEq : ((0x30 :: slen :: body).drop (2 + off)).take (body.length - off) =
      body.drop off := by
    rw [← List.drop_drop, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
    exact List.take_of_length_le (by simp)
  rcases hfr with hram | ⟨hdisj, R_ro, hro⟩
  · left; intro mr hmr
    obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hm0 : (R ⋆ region outRsPtr 64) m)
    obtain ⟨R0, hR0⟩ := hram mR hmRP
    obtain ⟨R1, hR1⟩ := ecdsaRamReadable_slice ⟨R0, hR0⟩
      (off := 2 + off) (len := body.length - off) (by simp; omega) hderLe
    rw [hdropEq] at hR1
    have h1 := sep_subst_eq_l hmREq hR1
    have h2 := sep_subst_eq_l (hPm mr hmr) (by fperm h1)
    exact ⟨R1 ⋆ _, by fperm h2⟩
  · right; refine ⟨hdmx hdisj, ?_⟩
    obtain ⟨R1, hR1⟩ := ecdsaRamReadable_slice ⟨R_ro, hro⟩
      (off := 2 + off) (len := body.length - off) (by simp; omega) hderLe
    rw [hdropEq] at hR1; exact ⟨R1, hR1⟩

private theorem der_decode_reclaim_rs_seq {pRs pSeq : BitVec 64} {cbs2 : CBS}
    {rBe sBe : List UInt8} {F : Mem 64 → Prop} {mf : Mem 64}
    (hrL : rBe.length = 32) (hsL : sBe.length = 32)
    (hmf : (Eq (cbs2.At pSeq) ⋆ Eq (rBe.At pRs) ⋆ Eq (sBe.At (pRs + 32#64)) ⋆ F) mf) :
    (region pRs 64 ⋆ region pSeq 16 ⋆ F) mf := by
  have h1 := cbs_to_region16 (by fperm hmf : (Eq (cbs2.At pSeq) ⋆ _) mf)
  have h2 := eq_At_to_region_sep (n := 32) hrL (by fperm h1 : (Eq (rBe.At pRs) ⋆ _) mf)
  have h3 := eq_At_to_region_sep (n := 32) hsL (by fperm h2 : (Eq (sBe.At (pRs + 32#64)) ⋆ _) mf)
  have hsp : region pRs 64 = (region pRs 32 ⋆ region (pRs + 32#64) 32) :=
    region_split (a := pRs) (n1 := 32) (n2 := 32) (by decide)
  rw [hsp]; fperm h3

private theorem der_decode_unfold_sig {slen : UInt8} {body : List UInt8}
    (hge8 : ¬ (0x30 :: slen :: body).length < 8) (hle72 : ¬ 72 < (0x30 :: slen :: body).length)
    (hslenGe : ¬ 128 ≤ slen.toNat) (hlenEq : body.length = slen.toNat) :
    ecdsaDerDecodeSig (0x30 :: slen :: body) =
      match ecdsaDerParseInt32 body with
      | none => none
      | some (rBe32, afterR) =>
        match ecdsaDerParseInt32 afterR with
        | some (sBe32, []) =>
          if ordScalarValid (ecdsaBeToNat rBe32) && ordScalarValid (ecdsaBeToNat sBe32) then
            some (rBe32 ++ sBe32)
          else none
        | _ => none := by
  unfold ecdsaDerDecodeSig ecdsaP256MaxDerLen
  have h1 : decide ((0x30 :: slen :: body).length < 8) = false := by simp at hge8 ⊢; omega
  have h2 : decide ((0x30 :: slen :: body).length > 72) = false := by simp at hle72 ⊢; omega
  have h3 : decide (slen.toNat ≥ 128) = false := by simp [hslenGe]
  have h4 : (body.length != slen.toNat) = false := bne_eq_false_iff_eq.mpr hlenEq
  simp only [h1, h2, h3, h4, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem der_decode_bad_len_none {slen : UInt8} {body : List UInt8}
    (hge8 : ¬ (0x30 :: slen :: body).length < 8) (hle72 : ¬ 72 < (0x30 :: slen :: body).length)
    (hlenNe : body.length ≠ slen.toNat) : ecdsaDerDecodeSig (0x30 :: slen :: body) = none := by
  unfold ecdsaDerDecodeSig ecdsaP256MaxDerLen
  have h1 : decide ((0x30 :: slen :: body).length < 8) = false := by simp at hge8 ⊢; omega
  have h2 : decide ((0x30 :: slen :: body).length > 72) = false := by simp at hle72 ⊢; omega
  have h4 : (body.length != slen.toNat) = true := bne_iff_ne.mpr hlenNe
  simp only [h1, h2, h4, Bool.or_self, Bool.or_true, Bool.false_eq_true, ↓reduceIte]

private theorem der_decode_bad_tag_none {t0 slen : UInt8} {body : List UInt8}
    (hge8 : ¬ (t0 :: slen :: body).length < 8) (hle72 : ¬ 72 < (t0 :: slen :: body).length)
    (ht30 : t0 ≠ 0x30) : ecdsaDerDecodeSig (t0 :: slen :: body) = none := by
  unfold ecdsaDerDecodeSig ecdsaP256MaxDerLen
  have h1 : decide ((t0 :: slen :: body).length < 8) = false := by simp at hge8 ⊢; omega
  have h2 : decide ((t0 :: slen :: body).length > 72) = false := by simp at hle72 ⊢; omega
  simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i sl b he; exact absurd (List.cons.inj he).1 ht30
  · rfl

private theorem der_decode_fin_reclaim {pSle pRle pRs pSeq : BitVec 64} {cbs2 : CBS}
    {rLs sLs : List (BitVec 64)} {rBe sBe : List UInt8} {Out : Mem 64 → Prop} {m10 : Mem 64}
    (hrLsL : rLs.length = 4) (hsLsL : sLs.length = 4) (hrBeL : rBe.length = 32)
    (hsBeL : sBe.length = 32)
    (hm10 : (Out ⋆ Eq ((rBe ++ sBe).At pRs) ⋆ array64 pSle sLs ⋆ array64 pRle rLs ⋆
        Eq (cbs2.At pSeq)) m10) :
    (region pSle 32 ⋆ region pRle 32 ⋆ region pRs 64 ⋆ region pSeq 16 ⋆ Out) m10 := by
  have h1 := array64_to_region_sep (xs := sLs) (by rw [hsLsL]) (by decide)
    (by fperm hm10 : (array64 pSle sLs ⋆ _) m10)
  have h2 := array64_to_region_sep (xs := rLs) (by rw [hrLsL]) (by decide)
    (by fperm h1 : (array64 pRle rLs ⋆ _) m10)
  have h3 := eq_At_to_region_sep (bs := rBe ++ sBe) (n := 64)
    (by simp [hrBeL, hsBeL]) (by fperm h2 : (Eq ((rBe ++ sBe).At pRs) ⋆ _) m10)
  have h4 := cbs_to_region16 (by fperm h3 : (Eq (cbs2.At pSeq) ⋆ _) m10)
  fperm h4

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_sig_der_decode`. -/
public theorem bssl_ecdsa_sig_der_decode_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCbs : Γ.Has "bssl_cbs_init" bsslCbsInitSpec)
    (hParse : Γ.Has "ecdsa_der_parse_int32" (ecdsaDerParseInt32Spec ro))
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hSVal : Γ.Has "p256_scalar_valid" p256ScalarValidSpec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslEcdsaSigDerDecodeSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_sig_der_decode_body a m Q X := by
  rintro ⟨derPtr, derLen, outRsPtr, ⟨⟩⟩ m Q X hspec
  unfold bsslEcdsaSigDerDecodeSpec at hspec; dsimp only at hspec
  unfold Func.wpRoInd bssl_ecdsa_sig_der_decode_body
  by_cases hNull : derPtr = 0#64 ∨ outRsPtr = 0#64
  · rw [ite_eq_left hNull] at hspec
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
    by_cases hd0 : derPtr = 0#64
    · subst hd0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
    · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hd0, fun _ => ?_⟩
      have ho0 : outRsPtr = 0#64 := hNull.resolve_left hd0; subst ho0
      exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
  · rw [ite_eq_right hNull] at hspec
    obtain ⟨derBs, R, hderL, hm0, hfr, hQ⟩ := hspec
    have hdNe : derPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hoNe : outRsPtr ≠ 0#64 := fun h => hNull (Or.inr h)
    have hbrDer : BytesReadable ro m derPtr derBs := ecdsaFrameReadable_to_bytesReadable hm0 hfr
    have hderLt : derBs.length < 2 ^ 64 := hderL ▸ derLen.isLt
    have hderLe : derBs.length ≤ 2 ^ 64 := Nat.le_of_lt hderLt
    have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
    have hse32 : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
    -- Step null & header guards with single-head `rw [wpRoInd.eq_def]` so `.stackalloc` stays
    -- folded!
    iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2,
      liftCmp,
      CmpOp.evalBits, i64])
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hdNe, fun _ => ?_⟩
    iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2,
      liftCmp,
      CmpOp.evalBits, i64])
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hoNe, fun _ => ?_⟩
    iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2,
      liftCmp,
      CmpOp.evalBits, i64])
    by_cases hlt8 : derBs.length < 8
    · have hUlt : derLen.ult (8 : BitVec 64) = true := by
        simp only [BitVec.ult, ← hderL, show (8 : BitVec 64).toNat = 8 from rfl, decide_eq_true_eq]
        exact hlt8
      have hnone : ecdsaDerDecodeSig derBs = none := by unfold ecdsaDerDecodeSig; simp [hlt8]
      rw [hnone] at hQ
      exact ⟨fun _ => by rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]; exact hQ,
        fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
    · have hUltF : derLen.ult (8 : BitVec 64) = false := by
        simp only [BitVec.ult, ← hderL, show (8 : BitVec 64).toNat = 8 from rfl,
          decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
      iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2,
        liftCmp, CmpOp.evalBits, i64])
      by_cases hgt72 : 72 < derBs.length
      · have hGtT : (72 : BitVec 64).ult derLen = true := by
          simp only [BitVec.ult, ← hderL, show (72 : BitVec 64).toNat = 72 from rfl,
            decide_eq_true_eq]; exact hgt72
        have hnone : ecdsaDerDecodeSig derBs = none := by
          unfold ecdsaDerDecodeSig ecdsaP256MaxDerLen; simp [hgt72]
        rw [hnone] at hQ
        exact ⟨fun _ => by rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]; exact hQ,
          fun hf => absurd (hGtT.symm.trans hf) (by decide)⟩
      · have hGtF : (72 : BitVec 64).ult derLen = false := by
          simp only [BitVec.ult, ← hderL, show (72 : BitVec 64).toNat = 72 from rfl,
            decide_eq_false_iff_not]; omega
        refine ⟨fun ht => absurd (hGtF.symm.trans ht) (by decide), fun _ => ?_⟩
        rcases derBs with _ | ⟨t0, _ | ⟨slen, body⟩⟩ <;> try (simp at hlt8; done)
        have hbodyL_ge6 : 6 ≤ body.length := by simp at hlt8; omega
        have hbodyL_le70 : body.length ≤ 70 := by simp at hgt72; omega
        -- `if (der[0] != 0x30) return 0;`
        iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
          lift1, lift2, i8, i32, i64])
        rw [hse0, BitVec.add_zero]
        have hld0 : loadVal (roLoadMem ro.mem m) i8 derPtr = some t0.toBitVec := by
          have h := load_byte_of_bytesReadable hbrDer (i := 0) (by simp) hderLt; simpa using h
        refine ⟨t0.toBitVec, hld0, ?_⟩
        iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
          lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64])
        by_cases ht30 : t0 = 0x30
        · subst ht30
          have hneF : (BitVec.setWidth 32 (0x30 : UInt8).toBitVec != (48 : BitVec 32)) = false := by
            decide
          refine ⟨fun ht => absurd (hneF.symm.trans ht) (by decide), fun _ => ?_⟩
          -- `u8 slen = der[1]; if (slen >= 0x80 || 2 + slen != der_len) return 0;`
          iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
            lift1, lift2, i8, i32, i64])
          rw [hse1]
          refine ⟨slen.toBitVec, load_byte_of_bytesReadable hbrDer (i := 1) (by simp) hderLt, ?_⟩
          iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
            lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64])
          by_cases hslenGe : 128 ≤ slen.toNat
          · have huleT : (128 : BitVec 32).ule (BitVec.setWidth 32 slen.toBitVec) = true := by
              simp only [BitVec.ule, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (Nat.lt_trans slen.toBitVec.isLt (by decide : 256 < 2 ^ 32)),
                show (128 : BitVec 32).toNat = 128 from rfl, decide_eq_true_eq]; exact hslenGe
            have hnone : ecdsaDerDecodeSig (0x30 :: slen :: body) = none := by
              unfold ecdsaDerDecodeSig ecdsaP256MaxDerLen
              simp [hslenGe]
            rw [hnone] at hQ
            exact ⟨fun _ => by rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]; exact hQ,
              fun hf => absurd (huleT.symm.trans hf) (by decide)⟩
          · have huleF : (128 : BitVec 32).ule (BitVec.setWidth 32 slen.toBitVec) = false := by
              simp only [BitVec.ule, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (Nat.lt_trans slen.toBitVec.isLt (by decide : 256 < 2 ^ 32)),
                show (128 : BitVec 32).toNat = 128 from rfl, decide_eq_false_iff_not]
              exact hslenGe
            refine ⟨fun ht => absurd (huleF.symm.trans ht) (by decide), fun _ => ?_⟩
            iterate 4 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
              lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64])
            let slenBv : BitVec 64 := BitVec.setWidth 64 slen.toBitVec
            have hslenNat : slenBv.toNat = slen.toNat := by
              simp [slenBv, BitVec.toNat_setWidth]
            have h2add : ((2 : BitVec 64) + slenBv).toNat = 2 + slen.toNat := by
              rw [BitVec.toNat_add, hslenNat, show (2 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            by_cases hlenEq : body.length = slen.toNat
            · have hneF2 : ((2 : BitVec 64) + slenBv != derLen) = false := by
                apply bne_eq_false_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
                rw [h2add, ← hderL]; simp; omega
              refine ⟨fun ht => absurd (hneF2.symm.trans ht) (by decide), fun _ => ?_⟩
              -- 1. Stackalloc `CBS seq` (16 B, align 8)
              refine der_decode_sa_gen (sz := 16) (al := 8) (cnt := 1) ⟨by decide, ⟨2, rfl⟩,
                by decide⟩
                (by decide) (by decide) (H := Eq m) rfl fun pSeq m1 hm1 hd1 dSeq hdSeq => ?_
              let X1 : XPost := fun g cs xs mo => (X g cs xs ⋆ region pSeq 16) mo
              -- 2. `bssl_cbs_init(pSeq, derPtr + 2, slen)`
              iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
                Arg.val, lift1, lift2, i32, i64])
              let cbs0 : CBS := { data := derPtr + (2 : BitVec 64), len := slenBv }
              obtain ⟨bsSeq0, hbsSeq0L, hm1At⟩ := sep_region_to_bytes hm1
              refine ⟨fun _ m2 => (Eq (cbs0.At pSeq) ⋆ Eq m) m2 ∧
                  (m.inter ro.mem = ∅ → m2.inter ro.mem = ∅), X1,
                hCbs _ _ _ _ ⟨Eq m, hm1, fun m2 hm2 => ⟨hm2, fun hmd =>
                  sep_inter_empty_replace (by rw [hbsSeq0L]; change 16 =
                    (Int.toBytes 8 cbs0.data.toInt ++
                    Int.toBytes 8 cbs0.len.toInt).length; simp [Int.toBytes_length])
                    (hd1 hmd) hm1At hm2⟩⟩,
                fun ⟨⟩ m2 ⟨hm2, hd2⟩ => ?_, fun _ _ _ _ hx => hx⟩
              -- 3. Stackalloc `rs[64]` (64 B, align 1)
              refine der_decode_sa_gen (sz := 64) (al := 1) (cnt := 7) ⟨by decide, ⟨16, rfl⟩,
                by decide⟩
                (by decide) (by decide) hm2 fun pRs m3 hm3 hd3 dRs hdRs => ?_
              let X2 : XPost := fun g cs xs mo => (X1 g cs xs ⋆ region pRs 64) mo
              have hd3m : m.inter ro.mem = ∅ → m3.inter ro.mem = ∅ := fun hmd => hd3 (hd2 hmd)
              have hRet2 : ∀ mf, (region pRs 64 ⋆ region pSeq 16 ⋆ Eq m) mf →
                  Q (0#32, ()) m → dRs (0#32, ()) mf := fun mf hmf hq =>
                hdRs (0#32, ()) mf (region pSeq 16 ⋆ Eq m) (by fperm hmf) fun mA hmA => by
                  rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
                  exact hdSeq (0#32, ()) mA (Eq m) (by fperm hmA) fun mB hmB => by
                    subst hmB; exact hq
              -- Split `region pRs 64` into `region pRs 32 ⋆ region (pRs + 32) 32`
              have hm3Sp : (Eq (cbs0.At pSeq) ⋆ region pRs 32 ⋆
                  (region (pRs + 32#64) 32 ⋆ Eq m)) m3 := by
                have h := region_split_sep (p := pRs) (a := 32) (b := 32) (by decide) hm3
                fperm h
              -- Frame readability for any slice `body.drop off` of `derBs = 0x30 :: slen :: body`!
              have hfrSlice := fun off mx P hoff hdmx hPm =>
                der_decode_fr_slice hderLe hm0 hfr (off := off) (mx := mx) (P := P) hoff hdmx hPm
              -- 4. `ecdsa_der_parse_int32(pSeq, pRs)`
              iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
                Arg.val, lift1, lift2, i32, i64])
              rw [hse0, BitVec.add_zero]
              have hfrBody0 : EcdsaFrameReadable ro m3 (region (pRs + 32#64) 32 ⋆ Eq m)
                  cbs0.data body := by
                have h := hfrSlice 0 m3 (region (pRs + 32#64) 32 ⋆ Eq m) (Nat.zero_le _) hd3m
                  (fun mr hmr => sep_mono_r (fun _ _ => trivial) (by fperm hmr))
                simpa [cbs0] using h
              rw [der_decode_unfold_sig (by omega) (by omega) hslenGe hlenEq] at hQ
              cases hp1 : ecdsaDerParseInt32 body with
              | none =>
                rw [hp1] at hQ
                refine ⟨fun r m4 => r.1 = 0#32 ∧ m4 = m3, X2,
                  hParse _ _ _ _ ⟨cbs0, body, region (pRs + 32#64) 32 ⋆ Eq m,
                    by rw [hlenEq, hslenNat], hm3Sp, hfrBody0, by rw [hp1]; exact ⟨rfl, rfl⟩⟩,
                  fun ⟨rc1, ⟨⟩⟩ m4 ⟨hrc1, hm4⟩ => ?_, fun _ _ _ _ hx => hx⟩
                subst hrc1; rw [hm4]
                iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val,
                  lift2, liftCmp, CmpOp.evalBits, i32])
                refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
                rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
                have hm3Reg : (region pRs 64 ⋆ region pSeq 16 ⋆ Eq m) m3 := by
                  have h := cbs_to_region16 (by fperm hm3 : (Eq (cbs0.At pSeq) ⋆ _) m3); fperm h
                exact hRet2 m3 hm3Reg hQ
              | some res1 =>
                rcases res1 with ⟨rBe, afterR⟩
                rw [hp1] at hQ; dsimp only at hQ
                obtain ⟨hrBeL, haRLe, haRDrop⟩ := parseInt32_some_bounds hp1
                let adv1Nat := body.length - afterR.length
                let adv1Bv := BitVec.ofNat 64 adv1Nat
                let cbs1 : CBS := { data := cbs0.data + adv1Bv, len := cbs0.len - adv1Bv }
                -- Pass deterministic `Eq mKeep` as the frame to `hParse` so `m4.inter ro.mem = ∅`
                -- follows cleanly!
                obtain ⟨mKeep1, hmK1Eq, hmK1P⟩ := sep_exists_split (by fperm hm3Sp :
                  ((region (pRs + 32#64) 32 ⋆ Eq m) ⋆ (Eq (cbs0.At pSeq) ⋆ region pRs 32)) m3)
                obtain ⟨bsR0, hbsR0L, hm3At⟩ := sep_region_to_bytes (by fperm hmK1Eq :
                  (region pRs 32 ⋆ (Eq (cbs0.At pSeq) ⋆ Eq mKeep1)) m3)
                have hfrBody0' : EcdsaFrameReadable ro m3 (Eq mKeep1) cbs0.data body := by
                  have h := hfrSlice 0 m3 (Eq mKeep1) (Nat.zero_le _) hd3m (fun mr hmr => by
                    subst hmr; exact sep_mono_r (fun _ _ => trivial) (by fperm hmK1P))
                  simpa [cbs0] using h
                refine ⟨fun r m4 => r.1 = 1#32 ∧
                    (Eq (cbs1.At pSeq) ⋆ Eq (rBe.At pRs) ⋆ (region (pRs + 32#64) 32 ⋆ Eq m)) m4 ∧
                    (m.inter ro.mem = ∅ → m4.inter ro.mem = ∅), X2,
                  hParse _ _ _ _ ⟨cbs0, body, Eq mKeep1, by rw [hlenEq, hslenNat], by fperm hmK1Eq,
                    hfrBody0', by
                      rw [hp1]; intro m4 hm4
                      have hm4' := sep_subst_eq_l (by fperm hm4 : (Eq mKeep1 ⋆ _) m4) hmK1P
                      exact ⟨rfl, by fperm hm4', fun hmd =>
                        der_decode_parse_disj (b0 := bsR0) (b1 := rBe) (by rw [hbsR0L,
                          hrBeL]) (hd3m hmd)
                          (by fperm hm3At) (by fperm hm4)⟩⟩,
                  fun ⟨rc1, ⟨⟩⟩ m4 ⟨hrc1, hm4, hd4m⟩ => ?_, fun _ _ _ _ hx => hx⟩
                subst hrc1
                iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val,
                  lift2, liftCmp, CmpOp.evalBits, i32])
                refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
                -- 5. `ecdsa_der_parse_int32(pSeq, pRs + 32)`
                iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals,
                  Arg.val, lift1, lift2, i32, i64])
                rw [hse32]
                have hcbs1Data : cbs1.data = derPtr + BitVec.ofNat 64 (2 + adv1Nat) := by
                  dsimp only [cbs1, cbs0, adv1Bv]; rw [BitVec.add_assoc]; congr 1
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
                have hcbs1Len : afterR.length = cbs1.len.toNat := by
                  dsimp only [cbs1, cbs0, adv1Bv]
                  rw [BitVec.toNat_sub, hslenNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : adv1Nat < 2 ^ 64)]; omega
                obtain ⟨mKeep2, hmK2Eq, hmK2P⟩ := sep_exists_split (by fperm hm4 :
                  ((Eq (rBe.At pRs) ⋆ Eq m) ⋆ (Eq (cbs1.At pSeq) ⋆ region (pRs + 32#64) 32)) m4)
                obtain ⟨bsS0, hbsS0L, hm4At⟩ := sep_region_to_bytes (by fperm hmK2Eq :
                  (region (pRs + 32#64) 32 ⋆ (Eq (cbs1.At pSeq) ⋆ Eq mKeep2)) m4)
                have hfrAfterR : EcdsaFrameReadable ro m4 (Eq mKeep2) cbs1.data afterR := by
                  have h := hfrSlice adv1Nat m4 (Eq mKeep2) (by omega) hd4m (fun mr hmr => by
                    subst hmr; exact sep_mono_r (fun _ _ => trivial) (by fperm hmK2P))
                  rw [← hcbs1Data, haRDrop] at h; exact h
                cases hp2 : ecdsaDerParseInt32 afterR with
                | none =>
                  rw [hp2] at hQ
                  refine ⟨fun r m5 => r.1 = 0#32 ∧ m5 = m4, X2,
                    hParse _ _ _ _ ⟨cbs1, afterR, Eq mKeep2, hcbs1Len, by fperm hmK2Eq, hfrAfterR,
                      by rw [hp2]; exact ⟨rfl, rfl⟩⟩,
                    fun ⟨rc2, ⟨⟩⟩ m5 ⟨hrc2, hm5⟩ => ?_, fun _ _ _ _ hx => hx⟩
                  subst hrc2; rw [hm5]
                  iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val,
                    lift2, liftCmp, CmpOp.evalBits, i32])
                  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
                  rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
                  have hm4Reg : (region pRs 64 ⋆ region pSeq 16 ⋆ Eq m) m4 := by
                    have h1 := cbs_to_region16 (by fperm hm4 : (Eq (cbs1.At pSeq) ⋆ _) m4)
                    have h2 := eq_At_to_region_sep (n := 32) hrBeL (by fperm h1 : (Eq (rBe.At pRs) ⋆
                      _) m4)
                    have hsp : region pRs 64 = (region pRs 32 ⋆ region (pRs + 32#64) 32) :=
                      region_split (a := pRs) (n1 := 32) (n2 := 32) (by decide)
                    rw [hsp]; fperm h2
                  exact hRet2 m4 hm4Reg hQ
                | some res2 =>
                  rcases res2 with ⟨sBe, rem2⟩
                  rw [hp2] at hQ
                  obtain ⟨hsBeL, hrem2Le, _⟩ := parseInt32_some_bounds hp2
                  let adv2Nat := afterR.length - rem2.length
                  let adv2Bv := BitVec.ofNat 64 adv2Nat
                  let cbs2 : CBS := { data := cbs1.data + adv2Bv, len := cbs1.len - adv2Bv }
                  refine ⟨fun r m5 => r.1 = 1#32 ∧
                      (Eq (cbs2.At pSeq) ⋆ Eq (rBe.At pRs) ⋆ Eq (sBe.At (pRs + 32#64)) ⋆ Eq m) m5,
                        X2,
                    hParse _ _ _ _ ⟨cbs1, afterR, Eq mKeep2, hcbs1Len, by fperm hmK2Eq, hfrAfterR,
                      by rw [hp2]; intro m5 hm5
                         have hm5' := sep_subst_eq_l (by fperm hm5 : (Eq mKeep2 ⋆ _) m5) hmK2P
                         exact ⟨rfl, by fperm hm5'⟩⟩,
                    fun ⟨rc2, ⟨⟩⟩ m5 ⟨hrc2, hm5⟩ => ?_, fun _ _ _ _ hx => hx⟩
                  subst hrc2
                  iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val,
                    lift2, liftCmp, CmpOp.evalBits, i32])
                  refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
                  -- 6. `if (seq.len != 0) return 0;`
                  iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val,
                    lift2, liftCmp, CmpOp.evalBits, i64])
                  have hldLen2 : loadVal (roLoadMem ro.mem m5) i64 (pSeq + 8#64) = some cbs2.len :=
                    by
                    have h := hm5; rw [cbs_At_eq_cells'] at h
                    exact load_cell64_ro (by fperm h)
                  refine ⟨cbs2.len, hldLen2, ?_⟩
                  iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val,
                    lift2, liftCmp, CmpOp.evalBits, i64])
                  have hcbs2Len : cbs2.len.toNat = rem2.length := by
                    dsimp only [cbs2, adv2Bv]
                    rw [BitVec.toNat_sub, ← hcbs1Len, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : adv2Nat < 2 ^ 64)]; omega
                  have hm5Reg : ∀ mf, (Eq (cbs2.At pSeq) ⋆ Eq (rBe.At pRs) ⋆
                      Eq (sBe.At (pRs + 32#64)) ⋆ Eq m) mf →
                      (region pRs 64 ⋆ region pSeq 16 ⋆ Eq m) mf := by
                    intro mf hmf
                    have h1 := cbs_to_region16 (by fperm hmf : (Eq (cbs2.At pSeq) ⋆ _) mf)
                    have h2 := eq_At_to_region_sep (n := 32) hrBeL (by fperm h1 : (Eq (rBe.At pRs) ⋆
                      _) mf)
                    have h3 := eq_At_to_region_sep (n := 32) hsBeL
                      (by fperm h2 : (Eq (sBe.At (pRs + 32#64)) ⋆ _) mf)
                    have hsp : region pRs 64 = (region pRs 32 ⋆ region (pRs + 32#64) 32) :=
                      region_split (a := pRs) (n1 := 32) (n2 := 32) (by decide)
                    rw [hsp]; fperm h3
                  cases rem2 with
                  | cons rhd rtl =>
                    have hne0 : (cbs2.len != (0 : BitVec 64)) = true := by
                      apply bne_iff_ne.mpr; intro hz
                      have := congrArg BitVec.toNat hz; rw [hcbs2Len] at this; simp at this
                    refine ⟨fun _ => ?_, fun hf => absurd (hne0.symm.trans hf) (by decide)⟩
                    rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
                    exact hRet2 m5 (hm5Reg m5 hm5) hQ
                  | nil =>
                    have heq0 : cbs2.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [hcbs2Len]; rfl)
                    have hne0F : (cbs2.len != (0 : BitVec 64)) = false := by rw [heq0]; decide
                    refine ⟨fun ht => absurd (hne0F.symm.trans ht) (by decide), fun _ => ?_⟩
                    -- 7. Stackalloc `r_le[32]`, `s_le[32]`
                    refine der_decode_sa_gen (sz := 32) (al := 1) (cnt := 3) ⟨by decide, ⟨16, rfl⟩,
                      by decide⟩
                      (by decide) (by decide) hm5 fun pRle m6 hm6 _ dRle hdRle => ?_
                    refine der_decode_sa_gen (sz := 32) (al := 1) (cnt := 3) ⟨by decide, ⟨16, rfl⟩,
                      by decide⟩
                      (by decide) (by decide) hm6 fun pSle m7 hm7 _ dSle hdSle => ?_
                    let X4 : XPost := fun g cs xs mo => ((X2 g cs xs ⋆ region pRle 32) ⋆
                      region pSle 32) mo
                    have hRet4 : ∀ (rc : BitVec 32) (Hout : Mem 64 → Prop) mf,
                        (region pSle 32 ⋆ region pRle 32 ⋆ region pRs 64 ⋆ region pSeq 16 ⋆
                          Hout) mf →
                        (∀ m', Hout m' → Q (rc, ()) m') → dSle (rc, ()) mf :=
                      fun rc Hout mf hmf hq =>
                        hdSle (rc, ()) mf (region pRle 32 ⋆ region pRs 64 ⋆ region pSeq 16 ⋆ Hout)
                          (by fperm hmf) fun mA hmA => by
                          dsimp only [wpRoInd, vals, Arg.val]
                          exact hdRle (rc, ()) mA (region pRs 64 ⋆ region pSeq 16 ⋆ Hout)
                            (by fperm hmA) fun mB hmB => by
                            dsimp only [wpRoInd, vals, Arg.val]
                            exact hdRs (rc, ()) mB (region pSeq 16 ⋆
                              Hout) (by fperm hmB) fun mC hmC => by
                              dsimp only [wpRoInd, vals, Arg.val]
                              exact hdSeq (rc, ()) mC Hout (by fperm hmC) fun mD hmD => hq mD hmD
                    -- Step everything remaining via `dsimp only [wpRoInd, ...]` (zero
                    -- `.stackalloc`s left!)
                    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                      liftCmp, CmpOp.evalBits, i32, i64]
                    simp only [hse0, hse32, BitVec.add_zero]
                    -- `p256_be32_swap(pRle, pRs)`
                    obtain ⟨oldR, holdRL, hm7AtR⟩ :=
                      sep_region_to_bytes (by fperm hm7 : (region pRle 32 ⋆ _) m7)
                    refine ⟨fun _ m8 => (Eq (rBe.reverse.At pRle) ⋆ Eq (rBe.At pRs) ⋆
                        region pSle 32 ⋆ Eq (cbs2.At pSeq) ⋆ Eq (sBe.At (pRs + 32#64)) ⋆ Eq m) m8,
                          X4,
                      hSwap _ _ _ _ (Or.inl ⟨oldR, rBe, region pSle 32 ⋆ Eq (cbs2.At pSeq) ⋆
                        Eq (sBe.At (pRs + 32#64)) ⋆ Eq m, holdRL, hrBeL, by fperm hm7AtR,
                        fun _ h => by dsimp only; fperm h⟩),
                      fun ⟨⟩ m8 hm8 => ?_, fun _ _ _ _ hx => hx⟩
                    dsimp only at hm8
                    -- `p256_be32_swap(pSle, pRs + 32)`
                    obtain ⟨oldS, holdSL, hm8AtS⟩ :=
                      sep_region_to_bytes (by fperm hm8 : (region pSle 32 ⋆ _) m8)
                    refine ⟨fun _ m9 => (Eq (sBe.reverse.At pSle) ⋆ Eq (sBe.At (pRs + 32#64)) ⋆
                        Eq (rBe.reverse.At pRle) ⋆ Eq (rBe.At pRs) ⋆ Eq (cbs2.At pSeq) ⋆ Eq m) m9,
                          X4,
                      hSwap _ _ _ _ (Or.inl ⟨oldS, sBe, Eq (rBe.reverse.At pRle) ⋆ Eq (rBe.At pRs) ⋆
                        Eq (cbs2.At pSeq) ⋆ Eq m, holdSL, hsBeL, by fperm hm8AtS,
                        fun _ h => by dsimp only; fperm h⟩),
                      fun ⟨⟩ m9 hm9 => ?_, fun _ _ _ _ hx => hx⟩
                    dsimp only at hm9
                    -- `p256_scalar_valid(pRle)` & `p256_scalar_valid(pSle)`
                    obtain ⟨rLs, hrLsL, _, hrLsV, hm9R⟩ := ecdsa_bytes32_to_array64_val
                      (by simp [hrBeL]) (by fperm hm9 : (Eq (rBe.reverse.At pRle) ⋆ _) m9)
                    obtain ⟨sLs, hsLsL, _, hsLsV, hm9RS⟩ := ecdsa_bytes32_to_array64_val
                      (by simp [hsBeL]) (by fperm hm9R : (Eq (sBe.reverse.At pSle) ⋆ _) m9)
                    rw [ecdsa_littleEndian_reverse_eq_beToNat] at hrLsV hsLsV
                    have hm9Back : (region pSle 32 ⋆ region pRle 32 ⋆ region pRs 64 ⋆
                        region pSeq 16 ⋆ Eq m) m9 := by
                      have h1 := array64_to_region_sep (xs := sLs) (by rw [hsLsL]) (by decide) hm9RS
                      have h2 := array64_to_region_sep (xs := rLs) (by rw [hrLsL]) (by decide)
                        (by fperm h1 : (array64 pRle rLs ⋆ _) m9)
                      have h3 := der_decode_reclaim_rs_seq hrBeL hsBeL (by fperm h2)
                      fperm h3
                    refine ⟨fun r m10 => r.1 =
                      (if ordScalarValid (ecdsaBeToNat rBe) then 1#64 else 0#64) ∧
                        m10 = m9, X4,
                      hSVal _ _ _ _ ⟨rLs, _, hrLsL, by fperm hm9RS, by rw [hrLsV]; exact ⟨rfl,
                        rfl⟩⟩,
                      fun ⟨v1, ⟨⟩⟩ m10 ⟨hv1, hm10⟩ => ?_, fun _ _ _ _ hx => hx⟩
                    subst hv1; rw [hm10]
                    by_cases hrv : ordScalarValid (ecdsaBeToNat rBe) = true
                    · simp only [hrv, ↓reduceIte]
                      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
                      refine ⟨fun r m10 => r.1 =
                        (if ordScalarValid (ecdsaBeToNat sBe) then 1#64 else 0#64) ∧
                          m10 = m9, X4,
                        hSVal _ _ _ _ ⟨sLs, _, hsLsL, by fperm hm9RS, by rw [hsLsV]; exact ⟨rfl,
                          rfl⟩⟩,
                        fun ⟨v2, ⟨⟩⟩ m10 ⟨hv2, hm10⟩ => ?_, fun _ _ _ _ hx => hx⟩
                      subst hv2; rw [hm10]
                      by_cases hsv : ordScalarValid (ecdsaBeToNat sBe) = true
                      · simp only [hsv, ↓reduceIte]
                        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
                        -- `bssl_memcpy_u8(outRsPtr, pRs, 64)`!
                        simp only [hrv, hsv, Bool.and_self, ↓reduceIte] at hQ
                        have hm9Rs64 : (region outRsPtr 64 ⋆
                            (Eq ((rBe ++ sBe).At pRs) ⋆ array64 pSle sLs ⋆ array64 pRle rLs ⋆
                              Eq (cbs2.At pSeq) ⋆ R)) m9 := by
                          have h1 := sep_subst_eq_l (by fperm hm9RS : (Eq m ⋆ _) m9) hm0
                          rw [Mem.At_append_sep _ _ pRs (by rw [hrBeL, hsBeL]; decide), hrBeL]
                          fperm h1
                        refine ⟨fun _ m10 => (Eq ((rBe ++ sBe).At outRsPtr) ⋆
                            (Eq ((rBe ++ sBe).At pRs) ⋆ array64 pSle sLs ⋆ array64 pRle rLs ⋆
                              Eq (cbs2.At pSeq) ⋆ R)) m10, X4,
                          hCpy _ _ _ _ (Or.inr (Or.inr ⟨rBe ++ sBe, _, by simp [hrBeL, hsBeL],
                            by rw [show (64 : BitVec 64).toNat = 64 from rfl]; exact hm9Rs64,
                            Or.inl fun mr hmr => ⟨array64 pSle sLs ⋆ array64 pRle rLs ⋆
                              Eq (cbs2.At pSeq) ⋆ R, by fperm hmr⟩, fun _ h => h⟩)),
                          fun ⟨⟩ m10 hm10 => ?_, fun _ _ _ _ hx => hx⟩
                        dsimp only at hm10
                        have hm10Fin := der_decode_fin_reclaim hrLsL hsLsL hrBeL hsBeL
                          (Out := Eq ((rBe ++ sBe).At outRsPtr) ⋆ R) (by fperm hm10)
                        exact hRet4 1#32 (Eq ((rBe ++ sBe).At outRsPtr) ⋆ R) m10 hm10Fin hQ
                      · simp only [Bool.not_eq_true] at hsv
                        simp only [hsv, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at hQ ⊢
                        exact ⟨fun _ => hRet4 0#32 (Eq m) m9 hm9Back fun m' hm' =>
                          by subst hm'; exact hQ,
                          fun hf => absurd hf (by decide)⟩
                    · simp only [Bool.not_eq_true] at hrv
                      simp only [hrv, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hQ ⊢
                      exact ⟨fun _ => hRet4 0#32 (Eq m) m9 hm9Back fun m' hm' =>
                        by subst hm'; exact hQ,
                        fun hf => absurd hf (by decide)⟩
            · have hneT2 : ((2 : BitVec 64) + slenBv != derLen) = true := by
                apply bne_iff_ne.mpr; intro heq; apply hlenEq
                have := congrArg BitVec.toNat heq; rw [h2add, ← hderL] at this; simp at this; omega
              rw [der_decode_bad_len_none (by omega) (by omega) hlenEq] at hQ
              exact ⟨fun _ => by rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]; exact hQ,
                fun hf => absurd (hneT2.symm.trans hf) (by decide)⟩
        · have hneT : (BitVec.setWidth 32 t0.toBitVec != (48 : BitVec 32)) = true := by
            apply bne_iff_ne.mpr; intro heq; apply ht30
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            have := congrArg BitVec.toNat heq
            simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt t0.toBitVec.isLt] using this
          rw [der_decode_bad_tag_none (by omega) (by omega) ht30] at hQ
          exact ⟨fun _ => by rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]; exact hQ,
            fun hf => absurd (hneT.symm.trans hf) (by decide)⟩

#assert_std3 bssl_ecdsa_sig_der_decode_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
