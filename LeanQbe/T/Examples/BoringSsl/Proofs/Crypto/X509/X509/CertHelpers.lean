/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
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
# Compositional Call Wrappers for X.509 Certificate Extractors (`CertHelpers`)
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
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

/-- Load `CBS` at `algPtr`, call `asym_is_ed25519_alg_seq`, and branch on `rc != 0`. -/
public theorem wpRoInd_call_alg_ptr_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {algPtr : BitVec 64}
    {algCbs : CBS} {algBs : List UInt8} {R : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hAlg : Γ.Has "asym_is_ed25519_alg_seq" (asymIsEd25519AlgSeqSpec ro))
    (hdNe : algCbs.data ≠ 0#64) (hNull : x509NullReserved ro m)
    (hlen : algBs.length = algCbs.len.toNat)
    (hm : (Eq (algCbs.At algPtr) ⋆ R) m) (hbr : BytesReadable ro m algCbs.data algBs)
    (ht : isEd25519AlgSeq algBs = true → wpRoInd ro Γ Ψ Q X t m)
    (he : isEd25519AlgSeq algBs = false → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X
      (.load i64 (Arg.var algPtr) fun lo =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var algPtr, Arg.imm 8#64, ()) } fun hp =>
       .load i64 (Arg.var hp.fst) fun hi =>
       .call (as := [i64, i64]) (bs := [i32]) "asym_is_ed25519_alg_seq"
         (Arg.var lo, Arg.var hi, ()) fun rc =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
       .jnz (Arg.var nz.fst) t e) m := by
  refine ⟨algCbs.data, load_cbs_data_ro (p := algPtr) hm,
    algCbs.len, load_cbs_len_ro (p := algPtr) hm, ?_⟩
  refine wpRoInd_call_is_ed25519_alg_seq hAlg hdNe hNull hlen hbr ?_
  cases h : isEd25519AlgSeq algBs
  · exact wpRoInd_jnz_ne0_0 (he h)
  · exact wpRoInd_jnz_ne0_1 (ht h)

/-- Call `asym_check_der_name` on a `CBS` at `namePtr` and branch on `rc != 0`. -/
public theorem wpRoInd_call_check_der_name_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {namePtr : BitVec 64}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro))
    (hpNe : namePtr ≠ 0#64) (hdNe : cbs.data ≠ 0#64) (hNull : x509NullReserved ro m)
    (hlen : bs.length = cbs.len.toNat) (hNW : cbs.data.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (cbs.At namePtr) ⋆ R) m) (hbr : BytesReadable ro m cbs.data bs)
    (ht : checkDerName bs = true → wpRoInd ro Γ Ψ Q X t m)
    (he : checkDerName bs = false → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64]) (bs := [i32]) "asym_check_der_name" (Arg.var namePtr, ()) fun rc =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
       .jnz (Arg.var nz.fst) t e) m := by
  refine wpRoInd_call_has hName
    (fun r m' => r.1 = (if checkDerName bs then 1#32 else 0#32) ∧ m' = m) ?_ ?_
  · dsimp only [asymCheckDerNameSpec, vals, Arg.val]
    rw [ite_eq_right hpNe]; refine ⟨cbs, R, hm, ?_⟩
    by_cases hl0 : cbs.len = 0#64
    · rw [ite_eq_left hl0]
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hl0]; rfl)
      subst hnil; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hl0, ite_eq_right hdNe]
      exact ⟨hNull, bs, hlen, hNW, hbr, rfl, rfl⟩
  · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
    cases h : checkDerName bs
    · exact wpRoInd_jnz_ne0_0 (he h)
    · exact wpRoInd_jnz_ne0_1 (ht h)

private abbrev parseTimeRaw (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match bs with
  | 0x17 :: _ =>
    match derGetTlv bs 0x17 with
    | some (t, rest) =>
      if t.length != 13 || t.getD 12 0 != 0x5a then none
      else if !(t.take 12).all (fun b => decide (0x30 ≤ b.toNat) && decide (b.toNat ≤ 0x39)) then
        none
      else
        let pfx : List UInt8 :=
          if decide (t.getD 0 0 ≥ 0x35) then [0x31, 0x39] else [0x32, 0x30]
        some (pfx ++ t.take 12, rest)
    | none => none
  | 0x18 :: _ =>
    match derGetTlv bs 0x18 with
    | some (t, rest) =>
      if t.length != 15 || t.getD 14 0 != 0x5a then none
      else if !(t.take 14).all (fun b => decide (0x30 ≤ b.toNat) && decide (b.toNat ≤ 0x39)) then
        none
      else some (t.take 14, rest)
    | none => none
  | _ => none

private theorem parseDerTime14_imp_raw {bs t14 rem : List UInt8}
    (hP : parseDerTime14 bs = some (t14, rem)) : parseTimeRaw bs = some (t14, rem) := by
  have hDef : parseDerTime14 bs = match parseTimeRaw bs with
      | none => none
      | some (t14, rest) =>
        let yHi := dec2Ascii t14 0; let yLo := dec2Ascii t14 2
        let mon := dec2Ascii t14 4; let day := dec2Ascii t14 6
        let hour := dec2Ascii t14 8; let min := dec2Ascii t14 10; let sec := dec2Ascii t14 12
        let bad := decide (mon < 1) || decide (mon > 12) || decide (day < 1) ||
                   decide (hour > 23) || decide (min > 59) || decide (sec > 59)
        if bad then none
        else
          let maxDay : Nat :=
            if mon == 4 || mon == 6 || mon == 9 || mon == 11 then 30
            else if mon == 2 then
              let leap := if yLo != 0 then (yLo % 4 == 0) else (yHi % 4 == 0)
              if leap then 29 else 28
            else 31
          if decide (day ≤ maxDay) then some (t14, rest) else none := rfl
  rw [hDef] at hP
  cases hR : parseTimeRaw bs with
  | none => rw [hR] at hP; cases hP
  | some p =>
    rcases p with ⟨t', r'⟩; rw [hR] at hP; dsimp only at hP
    let yHi := dec2Ascii t' 0; let yLo := dec2Ascii t' 2
    let mon := dec2Ascii t' 4; let day := dec2Ascii t' 6
    let hour := dec2Ascii t' 8; let min := dec2Ascii t' 10; let sec := dec2Ascii t' 12
    let bad := decide (mon < 1) || decide (mon > 12) || decide (day < 1) ||
               decide (hour > 23) || decide (min > 59) || decide (sec > 59)
    let maxDay : Nat :=
      if mon == 4 || mon == 6 || mon == 9 || mon == 11 then 30
      else if mon == 2 then
        let leap := if yLo != 0 then (yLo % 4 == 0) else (yHi % 4 == 0)
        if leap then 29 else 28
      else 31
    change (if bad = true then none else if decide (day ≤ maxDay) = true then some (t', r')
      else none) = some (t14, rem) at hP
    by_cases hb : bad = true
    · rw [ite_eq_left hb] at hP; cases hP
    · rw [ite_eq_right hb] at hP
      by_cases hd : decide (day ≤ maxDay) = true
      · rw [ite_eq_left hd] at hP; cases hP; rfl
      · rw [ite_eq_right hd] at hP; cases hP

private theorem parseDerTime14_len_bounds {bs t14 rem : List UInt8}
    (hP : parseDerTime14 bs = some (t14, rem)) :
    t14.length = 14 ∧ rem.length ≤ bs.length ∧ rem = bs.drop (bs.length - rem.length) := by
  have hR := parseDerTime14_imp_raw hP
  cases bs with
  | nil => cases hR
  | cons b0 tl =>
    by_cases h17 : b0 = 0x17
    · subst h17; unfold parseTimeRaw at hR
      cases hD : derGetTlv (0x17 :: tl) 0x17 with
      | none => rw [hD] at hR; cases hR
      | some p =>
        rcases p with ⟨tb, r⟩; rw [hD] at hR; dsimp only at hR
        have ⟨_, hs, _, hr⟩ := derGetTlv_some_slice hD
        by_cases hbad : (tb.length != 13 || tb.getD 12 0 != 0x5a) = true
        · rw [ite_eq_left hbad] at hR; cases hR
        · rw [ite_eq_right hbad] at hR
          have h13 : tb.length = 13 := by
            cases h : tb.length == 13
            · exact absurd (by simp [bne, h]) hbad
            · exact beq_iff_eq.mp h
          by_cases hdig : (!(tb.take 12).all (fun b =>
              decide (0x30 ≤ b.toNat) && decide (b.toNat ≤ 0x39))) = true
          · rw [ite_eq_left hdig] at hR; cases hR
          · rw [ite_eq_right hdig] at hR; cases hR
            refine ⟨by split <;> simp [h13], by omega, ?_⟩
            rw [show (0x17 :: tl).length - rem.length =
              ((0x17 :: tl).length - (tb.length + rem.length)) + tb.length by omega]
            exact hr
    · by_cases h18 : b0 = 0x18
      · subst h18; unfold parseTimeRaw at hR
        cases hD : derGetTlv (0x18 :: tl) 0x18 with
        | none => rw [hD] at hR; cases hR
        | some p =>
          rcases p with ⟨tb, r⟩; rw [hD] at hR; dsimp only at hR
          have ⟨_, hs, _, hr⟩ := derGetTlv_some_slice hD
          by_cases hbad : (tb.length != 15 || tb.getD 14 0 != 0x5a) = true
          · rw [ite_eq_left hbad] at hR; cases hR
          · rw [ite_eq_right hbad] at hR
            have h15 : tb.length = 15 := by
              cases h : tb.length == 15
              · exact absurd (by simp [bne, h]) hbad
              · exact beq_iff_eq.mp h
            by_cases hdig : (!(tb.take 14).all (fun b =>
                decide (0x30 ≤ b.toNat) && decide (b.toNat ≤ 0x39))) = true
            · rw [ite_eq_left hdig] at hR; cases hR
            · rw [ite_eq_right hdig] at hR; cases hR
              refine ⟨by simp [h15], by omega, ?_⟩
              rw [show (0x18 :: tl).length - rem.length =
                ((0x18 :: tl).length - (tb.length + rem.length)) + tb.length by omega]
              exact hr
      · unfold parseTimeRaw at hR
        split at hR
        · rename_i heq; exact absurd (List.cons.inj heq).1 h17
        · rename_i heq; exact absurd (List.cons.inj heq).1 h18
        · cases hR

public theorem parseDerTime14_rem_drop {bs t14 rem : List UInt8}
    (hP : parseDerTime14 bs = some (t14, rem)) : rem = bs.drop (bs.length - rem.length) :=
  (parseDerTime14_len_bounds hP).2.2

/-- Call `asym_check_der_time` on `vPtr` / `out14Ptr` and branch on `rc != 0`, preserving
domain (`∀ a, a ∈ m ↔ a ∈ m'`). -/
public theorem wpRoInd_call_check_der_time_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {vPtr out14Ptr : BitVec 64}
    {v : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hTime : Γ.Has "asym_check_der_time" (asymCheckDerTimeSpec ro))
    (hvNe : vPtr ≠ 0#64) (hoNe : out14Ptr ≠ 0#64) (hdNe : v.data ≠ 0#64)
    (hNull : x509NullReserved ro m) (hlen : bs.length = v.len.toNat)
    (hm : (Eq (v.At vPtr) ⋆ region out14Ptr 14 ⋆ R) m)
    (hfb : X509FrameBytesReadable ro m R v.data bs)
    (hkNone : ∀ m', parseDerTime14 bs = none →
      (region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X e m')
    (hkSome : ∀ (t14 rem : List UInt8) (m' : Mem 64),
      parseDerTime14 bs = some (t14, rem) → t14.length = 14 → rem.length ≤ bs.length →
      (Eq (({ data := v.data + BitVec.ofNat 64 (bs.length - rem.length),
              len := BitVec.ofNat 64 rem.length } : CBS).At vPtr) ⋆
       Eq (t14.At out14Ptr) ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X t m') :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := [i32]) "asym_check_der_time"
         (Arg.var vPtr, Arg.var out14Ptr, ()) fun rc =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
       .jnz (Arg.var nz.fst) t e) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split
    (by fperm hm : (R ⋆ (Eq (v.At vPtr) ⋆ region out14Ptr 14)) m)
  have hmEq : (Eq (v.At vPtr) ⋆ region out14Ptr 14 ⋆ Eq mR) m := by fperm hmSplit
  have hfbEq : X509FrameBytesReadable ro m (Eq mR) v.data bs := by
    rcases hfb with hram | hro
    · exact Or.inl fun mr hmr => hmr ▸ hram mR hR
    · exact Or.inr hro
  let PostT : Post [i32] := fun r m' =>
    match parseDerTime14 bs with
    | none => r.1 = 0#32 ∧ (region vPtr 16 ⋆ region out14Ptr 14 ⋆ Eq mR) m'
    | some (t14, rem) =>
      r.1 = 1#32 ∧ t14.length = 14 ∧ rem.length ≤ bs.length ∧
      (Eq (({ data := v.data + BitVec.ofNat 64 (bs.length - rem.length),
              len := BitVec.ofNat 64 rem.length } : CBS).At vPtr) ⋆
       Eq (t14.At out14Ptr) ⋆ Eq mR) m'
  have hLenBnd : ∀ t14 rem, parseDerTime14 bs = some (t14, rem) →
      t14.length = 14 ∧ rem.length ≤ bs.length := fun _ _ h =>
    ⟨(parseDerTime14_len_bounds h).1, (parseDerTime14_len_bounds h).2.1⟩
  refine wpRoInd_call_has hTime PostT ?_ ?_
  · dsimp only [asymCheckDerTimeSpec, vals, Arg.val]
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hvNe h; exact hoNe h)]
    refine ⟨v, region out14Ptr 14 ⋆ R, by fperm hm, ?_⟩
    by_cases hl0 : v.len = 0#64
    · rw [ite_eq_left hl0]
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hl0]; rfl)
      subst hnil; dsimp only [PostT]; simp only [parseDerTime14]
      exact ⟨trivial, by have r := cbs_At_to_region (p := vPtr) (by fperm hmEq); fperm r⟩
    · rw [ite_eq_right hl0]
      refine ⟨hNull, hdNe, bs, Eq mR, hlen, hmEq, hfbEq, ?_⟩
      cases hP : parseDerTime14 bs with
      | none => intro m' hm'; dsimp only [PostT]; rw [hP]; exact ⟨rfl, hm'⟩
      | some p =>
        rcases p with ⟨t14, rem⟩; obtain ⟨h14, hrem⟩ := hLenBnd t14 rem hP
        intro m' hm'; dsimp only [PostT]; rw [hP]; exact ⟨rfl, h14, hrem, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost; dsimp only [PostT] at hPost
    cases hP : parseDerTime14 bs with
    | none =>
      rw [hP] at hPost; obtain ⟨rfl, hm'Eq⟩ := hPost
      have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
        sep_eq_same_dom (same_dom_sep_2
          (fun _ _ h1 h2 k => (cbs_region_same_dom h2 h1 k).symm)
          (fun _ _ => region_same_dom)) (by fperm hmEq) (by fperm hm'Eq)
      exact wpRoInd_jnz_ne0_0 (hkNone m' hP
        (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom)
    | some p =>
      rcases p with ⟨t14, rem⟩; rw [hP] at hPost; obtain ⟨rfl, h14, hrem, hm'Eq⟩ := hPost
      have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
        sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
          (fun _ _ => bytes_region_same_dom h14)) (by fperm hmEq) (by fperm hm'Eq)
      exact wpRoInd_jnz_ne0_1 (hkSome t14 rem m' hP h14 hrem
        (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom)

/-- Call `asym_time14_le` on two 14-byte buffers and branch on `rc != 0`. -/
public theorem wpRoInd_call_time14_le_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {aPtr bPtr : BitVec 64}
    {aBs bBs : List UInt8} {t e : Expr Val Cont rs}
    (hLe : Γ.Has "asym_time14_le" (asymTime14LeSpec ro))
    (haL : aBs.length = 14) (hbL : bBs.length = 14)
    (hbrA : BytesReadable ro m aPtr aBs) (hbrB : BytesReadable ro m bPtr bBs)
    (ht : bytesLexLe aBs bBs = true → wpRoInd ro Γ Ψ Q X t m)
    (he : bytesLexLe aBs bBs = false → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := [i32]) "asym_time14_le"
         (Arg.var aPtr, Arg.var bPtr, ()) fun rc =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
       .jnz (Arg.var nz.fst) t e) m := by
  refine wpRoInd_call_has hLe
    (fun r m' => r.1 = (if bytesLexLe aBs bBs then 1#32 else 0#32) ∧ m' = m)
    ⟨aBs, bBs, haL, hbL, hbrA, hbrB, rfl, rfl⟩ ?_
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
  cases h : bytesLexLe aBs bBs
  · exact wpRoInd_jnz_ne0_0 (he h)
  · exact wpRoInd_jnz_ne0_1 (ht h)

/-- Call `asym_check_v3_extensions` on `tbsPtr` and branch on `rc != 0`. -/
public theorem wpRoInd_call_check_v3_ext_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {tbsPtr : BitVec 64}
    {ver : BitVec 8} {certMode : BitVec 32} {depthBelow : BitVec 64}
    {tbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hExt : Γ.Has "asym_check_v3_extensions" (asymCheckV3ExtensionsSpec ro))
    (hpNe : tbsPtr ≠ 0#64) (hdNe : tbs.data ≠ 0#64) (hNull : x509NullReserved ro m)
    (hlen : bs.length = tbs.len.toNat) (hNW : tbs.data.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (tbs.At tbsPtr) ⋆ R) m) (hbr : BytesReadable ro m tbs.data bs)
    (ht : checkV3ExtensionsFull bs ver.toNat certMode.toNat depthBelow.toNat = true →
      wpRoInd ro Γ Ψ Q X t m)
    (he : checkV3ExtensionsFull bs ver.toNat certMode.toNat depthBelow.toNat = false →
      wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i8, i32, i64]) (bs := [i32]) "asym_check_v3_extensions"
         (Arg.var tbsPtr, Arg.var ver, Arg.var certMode, Arg.var depthBelow, ()) fun rc =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
       .jnz (Arg.var nz.fst) t e) m := by
  refine wpRoInd_call_has hExt
    (fun r m' => r.1 = (if checkV3ExtensionsFull bs ver.toNat certMode.toNat depthBelow.toNat
      then 1#32 else 0#32) ∧ m' = m) ?_ ?_
  · dsimp only [asymCheckV3ExtensionsSpec, vals, Arg.val]
    rw [ite_eq_right hpNe]; refine ⟨tbs, R, hm, ?_⟩
    by_cases hl0 : tbs.len = 0#64
    · rw [ite_eq_left hl0]
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hl0]; rfl)
      subst hnil; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hl0]; exact ⟨hNull, bs, hlen, hdNe, hNW, hbr, rfl, rfl⟩
  · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
    cases h : checkV3ExtensionsFull bs ver.toNat certMode.toNat depthBelow.toNat
    · exact wpRoInd_jnz_ne0_0 (he h)
    · exact wpRoInd_jnz_ne0_1 (ht h)

/-- Storing into an already-mapped `cell64` preserves the memory domain. -/
public theorem store_cell64_same_dom {p v0 v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v0 ⋆ R) m) : ∀ a, a ∈ m ↔ a ∈ storeMem m i64 p v := by
  obtain ⟨mR, hmSplit, _⟩ := sep_exists_split (by fperm hm : (R ⋆ cell64 p v0) m)
  obtain ⟨_, hm'⟩ := store_cell64 v (by fperm hmSplit : (cell64 p v0 ⋆ Eq mR) m)
  exact sep_eq_same_dom (fun _ _ h1 h2 => region_same_dom
    (cell_to_region (b := 8) (by rw [← cell64_eq_cell]; exact h1))
    (cell_to_region (b := 8) (by rw [← cell64_eq_cell]; exact h2))) (by fperm hmSplit) hm'

#assert_std3 parseDerTime14_rem_drop
#assert_std3 store_cell64_same_dom
#assert_std3 wpRoInd_call_alg_ptr_jnz
#assert_std3 wpRoInd_call_check_der_name_jnz
#assert_std3 wpRoInd_call_check_der_time_jnz
#assert_std3 wpRoInd_call_time14_le_jnz
#assert_std3 wpRoInd_call_check_v3_ext_jnz

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
