/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `bssl_x509_parse_ipv4`

Proves `bssl_x509_parse_ipv4_wp` against `bsslX509ParseIpv4Spec ro`:
strict dotted-quad IPv4 ASCII parser (no leading zeros, exact 4-byte output, length `7..15`)
matching `Ref.WebPki.parseIpv4Asc` (BoringSSL `v3_utl.cc:ipv4_from_asc`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem splitByteAux_cons_acc (sep : UInt8) :
    ∀ (bs acc : List UInt8),
      splitByteAux sep bs acc =
        match splitByteAux sep bs [] with
        | [] => [acc.reverse]
        | hd :: tl => (acc.reverse ++ hd) :: tl
  | [], acc => by simp [splitByteAux]
  | b :: rest, acc => by
    unfold splitByteAux
    by_cases hb : b = sep
    · subst hb; simp only [beq_self_eq_true, ↓reduceIte, List.reverse_nil, List.append_nil]
    · have hne : (b == sep) = false := beq_eq_false_iff_ne.mpr hb
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [splitByteAux_cons_acc sep rest (b :: acc), splitByteAux_cons_acc sep rest [b]]
      cases splitByteAux sep rest [] with
      | nil => simp [List.reverse_cons]
      | cons hd tl => simp [List.reverse_cons, List.append_assoc]

private theorem splitByteAux_nonempty (sep : UInt8) :
    ∀ (bs acc : List UInt8), splitByteAux sep bs acc ≠ []
  | [], _ => by simp [splitByteAux]
  | b :: rest, acc => by
    unfold splitByteAux; split
    · simp
    · exact splitByteAux_nonempty sep rest (b :: acc)

private theorem splitByteAux_nonsep_append (sep : UInt8) :
    ∀ (ds tail : List UInt8), (∀ c ∈ ds, c ≠ sep) →
      splitByteAux sep (ds ++ tail) [] =
        match splitByteAux sep tail [] with
        | [] => [ds]
        | hd :: tl => (ds ++ hd) :: tl
  | [], tail, _ => by
    cases h : splitByteAux sep tail [] with
    | nil => exact absurd h (splitByteAux_nonempty sep tail [])
    | cons hd tl => simp [h]
  | d :: ds, tail, hall => by
    have hne : (d == sep) = false := beq_eq_false_iff_ne.mpr (hall d (by simp))
    simp only [List.cons_append, splitByteAux, hne, Bool.false_eq_true, ↓reduceIte]
    rw [splitByteAux_cons_acc sep (ds ++ tail) [d],
      splitByteAux_nonsep_append sep ds tail (fun c hc => hall c (by simp [hc]))]
    cases splitByteAux sep tail [] with
    | nil => simp
    | cons hd tl => simp

private theorem mem_takeWhile_imp {p : UInt8 → Bool} :
    ∀ {l : List UInt8} {x : UInt8}, x ∈ l.takeWhile p → p x = true
  | [], _, hx => by simp at hx
  | a :: rest, x, hx => by
    rw [List.takeWhile_cons] at hx
    cases hpa : p a
    · simp [hpa] at hx
    · simp only [hpa, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact hpa
      · exact mem_takeWhile_imp hmem

private theorem takeWhile_append_drop (p : UInt8 → Bool) :
    ∀ (l : List UInt8), l.takeWhile p ++ l.drop (l.takeWhile p).length = l
  | [] => rfl
  | a :: rest => by
    rw [List.takeWhile_cons]
    cases hpa : p a
    · simp
    · simp only [↓reduceIte, List.length_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (a :: ·) (takeWhile_append_drop p rest)

private theorem foldl_dec_step (bs : List UInt8) (v : Nat) :
    bs.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) v =
      v * 10 ^ bs.length + bs.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0 := by
  induction bs generalizing v with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (v * 10 + (b.toNat - 0x30)), ih (b.toNat - 0x30), Nat.pow_succ]
    have hmul : (v * 10 + (b.toNat - 0x30)) * 10 ^ rest.length =
        v * (10 ^ rest.length * 10) + (b.toNat - 0x30) * 10 ^ rest.length := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ rest.length)]
    omega

/-- Pure step model of the inner `while` loop in `bssl_x509_parse_ipv4`. -/
private def scanOctetAux : Nat → List UInt8 → Nat → Nat → Nat → Option (UInt8 × Nat)
  | 0, _, pos, val, _ => some (UInt8.ofNat val, pos)
  | fuel + 1, bs, pos, val, digits =>
    match bs[pos]? with
    | some c =>
      if isAsciiDigit c then
        if digits > 0 && val == 0 then none
        else
          let val' := val * 10 + (c.toNat - 0x30)
          if val' > 255 then none
          else scanOctetAux fuel bs (pos + 1) val' (digits + 1)
      else some (UInt8.ofNat val, pos)
    | none => some (UInt8.ofNat val, pos)

private theorem scanOctetAux_eq_spec (bs : List UInt8) (pos : Nat) :
    ∀ (fuel : Nat) (_hfl : bs.length - pos ≤ fuel) (val digits : Nat)
      (_hval : val ≤ 255) (_hdig : digits = 0 → val = 0),
      (digits > 0 ∨ (bs.drop pos).takeWhile isAsciiDigit ≠ []) →
        scanOctetAux fuel bs pos val digits =
          if (digits > 0 ∧ val = 0 ∧ (bs.drop pos).takeWhile isAsciiDigit ≠ []) ∨
             (digits = 0 ∧ ((bs.drop pos).takeWhile isAsciiDigit).length > 1 ∧
               ((bs.drop pos).takeWhile isAsciiDigit).getD 0 0 = 0x30) ∨
             ((bs.drop pos).takeWhile isAsciiDigit).foldl
               (fun acc b => acc * 10 + (b.toNat - 0x30)) val > 255 then none
          else some (UInt8.ofNat (((bs.drop pos).takeWhile isAsciiDigit).foldl
            (fun acc b => acc * 10 + (b.toNat - 0x30)) val),
            pos + ((bs.drop pos).takeWhile isAsciiDigit).length) := by
  intro fuel
  induction fuel generalizing pos with
  | zero =>
    intro hfl val digits hval _ _
    have hge : bs.length ≤ pos := by omega
    have hds : (bs.drop pos).takeWhile isAsciiDigit = [] := by
      rw [List.drop_eq_nil_of_le hge]; rfl
    simp only [hds, List.foldl_nil, List.length_nil, Nat.add_zero, ne_eq, not_true_eq_false,
      and_false, Nat.not_lt_zero, false_and, false_or, scanOctetAux]
    have hle : ¬ (val > 255) := by omega
    simp [hle]
  | succ f ih =>
    intro hfl val digits hval hdig _
    by_cases hlt : pos < bs.length
    · let c := bs[pos]'hlt
      have hdrop : bs.drop pos = c :: bs.drop (pos + 1) := List.drop_eq_getElem_cons hlt
      have hget : bs[pos]? = some c := List.getElem?_eq_getElem hlt
      by_cases hcd : isAsciiDigit c = true
      · have hds : (bs.drop pos).takeWhile isAsciiDigit =
            c :: (bs.drop (pos + 1)).takeWhile isAsciiDigit := by
          rw [hdrop, List.takeWhile_cons]; simp [hcd]
        unfold scanOctetAux; rw [hget]; simp only [hcd, ↓reduceIte]
        by_cases hlead : digits > 0 ∧ val = 0
        · have hne : (bs.drop pos).takeWhile isAsciiDigit ≠ [] := by rw [hds]; simp
          simp [hlead.1, hlead.2, hne]
        · have hcond : (decide (digits > 0) && (val == 0)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
            by_cases h1 : digits > 0
            · exact Or.inr fun hv => hlead ⟨h1, hv⟩
            · exact Or.inl h1
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          let val' := val * 10 + (c.toNat - 0x30)
          have hfull : ((bs.drop pos).takeWhile isAsciiDigit).foldl
              (fun acc b => acc * 10 + (b.toNat - 0x30)) val =
              ((bs.drop (pos + 1)).takeWhile isAsciiDigit).foldl
                (fun acc b => acc * 10 + (b.toNat - 0x30)) val' := by
            rw [hds, List.foldl_cons]
          have hvalLe : val' ≤ ((bs.drop (pos + 1)).takeWhile isAsciiDigit).foldl
              (fun acc b => acc * 10 + (b.toNat - 0x30)) val' := by
            rw [foldl_dec_step]
            have hpow : 1 ≤ 10 ^ ((bs.drop (pos + 1)).takeWhile isAsciiDigit).length :=
              Nat.one_le_pow _ _ (by decide)
            have := Nat.mul_le_mul_left val' hpow
            omega
          by_cases hov : val' > 255
          · have hov' : val * 10 + (c.toNat - 0x30) > 255 := hov
            simp only [hov', ↓reduceIte]
            have hbig : ((bs.drop pos).takeWhile isAsciiDigit).foldl
                (fun acc b => acc * 10 + (b.toNat - 0x30)) val > 255 := by omega
            simp [hbig]
          · have hov' : ¬ (val * 10 + (c.toNat - 0x30) > 255) := hov
            simp only [hov', ↓reduceIte]
            have hrec := ih (pos + 1) (by omega) val' (digits + 1) (by omega) (by omega)
              (Or.inl (Nat.succ_pos _))
            rw [hrec, hfull, hds, List.length_cons]
            rw [show pos + 1 + ((bs.drop (pos + 1)).takeWhile isAsciiDigit).length =
                pos + (((bs.drop (pos + 1)).takeWhile isAsciiDigit).length + 1) by omega]
            by_cases hrestNil : (bs.drop (pos + 1)).takeWhile isAsciiDigit = []
            · simp only [hrestNil, List.length_nil, Nat.zero_add, Nat.lt_irrefl, false_and,
                and_false, false_or, ne_eq, not_true_eq_false]
              have hleadF : ¬ (0 < digits ∧ val = 0) := hlead
              simp [hleadF]
            · have hposLen : ((bs.drop (pos + 1)).takeWhile isAsciiDigit).length ≥ 1 := by
                cases h : (bs.drop (pos + 1)).takeWhile isAsciiDigit with
                | nil => exact absurd h hrestNil
                | cons _ _ => simp
              have hcdN : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 := by
                simpa [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] using hcd
              have hv0iff : val' = 0 ↔ digits = 0 ∧ c = 0x30 := by
                constructor
                · intro hv0
                  by_cases hd0 : digits = 0
                  · refine ⟨hd0, UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ?_)⟩
                    simp only [UInt8.toNat_toBitVec, show (0x30 : UInt8).toNat = 48 from rfl]
                    have hvz := hdig hd0; dsimp only [val'] at hv0; omega
                  · have hvpos : val > 0 := by
                      have : val ≠ 0 := fun hz => hlead ⟨by omega, hz⟩; omega
                    dsimp only [val'] at hv0; omega
                · rintro ⟨hd0, hc0⟩
                  have hvz := hdig hd0; dsimp only [val']; rw [hvz, hc0]; rfl
              have hcondIff :
                  ((digits + 1 > 0 ∧ val' = 0 ∧
                      (bs.drop (pos + 1)).takeWhile isAsciiDigit ≠ []) ∨
                    (digits + 1 = 0 ∧
                      ((bs.drop (pos + 1)).takeWhile isAsciiDigit).length > 1 ∧
                      ((bs.drop (pos + 1)).takeWhile isAsciiDigit).getD 0 0 = 0x30) ∨
                    ((bs.drop (pos + 1)).takeWhile isAsciiDigit).foldl
                      (fun acc b => acc * 10 + (b.toNat - 0x30)) val' > 255) ↔
                  ((digits > 0 ∧ val = 0 ∧
                      c :: (bs.drop (pos + 1)).takeWhile isAsciiDigit ≠ []) ∨
                    (digits = 0 ∧
                      ((bs.drop (pos + 1)).takeWhile isAsciiDigit).length + 1 > 1 ∧
                      (c :: (bs.drop (pos + 1)).takeWhile isAsciiDigit).getD 0 0 = 0x30) ∨
                    ((bs.drop (pos + 1)).takeWhile isAsciiDigit).foldl
                      (fun acc b => acc * 10 + (b.toNat - 0x30)) val' > 255) := by
                have hget0 : (c :: (bs.drop (pos + 1)).takeWhile isAsciiDigit).getD 0 0 = c := rfl
                rw [hget0]
                constructor
                · rintro (⟨_, hv0, _⟩ | ⟨h0, _, _⟩ | hbig)
                  · obtain ⟨hd0, hc0⟩ := hv0iff.mp hv0
                    exact Or.inr (Or.inl ⟨hd0, by omega, hc0⟩)
                  · omega
                  · exact Or.inr (Or.inr hbig)
                · rintro (⟨hd, hv, _⟩ | ⟨hd0, _, hc0⟩ | hbig)
                  · exact absurd ⟨hd, hv⟩ hlead
                  · exact Or.inl ⟨Nat.succ_pos _, hv0iff.mpr ⟨hd0, hc0⟩, hrestNil⟩
                  · exact Or.inr (Or.inr hbig)
              by_cases hLHS : (digits + 1 > 0 ∧ val' = 0 ∧
                    (bs.drop (pos + 1)).takeWhile isAsciiDigit ≠ []) ∨
                  (digits + 1 = 0 ∧
                    ((bs.drop (pos + 1)).takeWhile isAsciiDigit).length > 1 ∧
                    ((bs.drop (pos + 1)).takeWhile isAsciiDigit).getD 0 0 = 0x30) ∨
                  ((bs.drop (pos + 1)).takeWhile isAsciiDigit).foldl
                    (fun acc b => acc * 10 + (b.toNat - 0x30)) val' > 255
              · have hRHS := hcondIff.mp hLHS
                simp only [hLHS, hRHS, ↓reduceIte]
              · have hRHS : ¬ _ := fun h => hLHS (hcondIff.mpr h)
                simp only [hLHS, hRHS, ↓reduceIte]
      · have hcdF : isAsciiDigit c = false := Bool.eq_false_iff.mpr hcd
        have hds : (bs.drop pos).takeWhile isAsciiDigit = [] := by
          rw [hdrop, List.takeWhile_cons]; simp [hcdF]
        unfold scanOctetAux; rw [hget]
        simp only [hcdF, Bool.false_eq_true, ↓reduceIte, hds, List.foldl_nil, List.length_nil,
          Nat.add_zero, ne_eq, not_true_eq_false, and_false, Nat.not_lt_zero, false_and,
          false_or]
        have hle : ¬ (val > 255) := by omega
        simp [hle]
    · have hge : bs.length ≤ pos := by omega
      have hget : bs[pos]? = none := List.getElem?_eq_none hge
      have hds : (bs.drop pos).takeWhile isAsciiDigit = [] := by
        rw [List.drop_eq_nil_of_le hge]; rfl
      unfold scanOctetAux; rw [hget]
      simp only [hds, List.foldl_nil, List.length_nil, Nat.add_zero, ne_eq, not_true_eq_false,
        and_false, Nat.not_lt_zero, false_and, false_or]
      have hle : ¬ (val > 255) := by omega
      simp [hle]

private theorem scanOctetAux_eq_parseIpv4Octet (bs : List UInt8) (pos : Nat)
    (hlt : pos < bs.length) (hdig : isAsciiDigit (bs[pos]'hlt) = true) :
    let ds := (bs.drop pos).takeWhile isAsciiDigit
    scanOctetAux (bs.length - pos) bs pos 0 0 =
      (parseIpv4Octet ds).map (fun o => (o, pos + ds.length)) := by
  intro ds
  have hdrop : bs.drop pos = (bs[pos]'hlt) :: bs.drop (pos + 1) := List.drop_eq_getElem_cons hlt
  have hdsCons : ds = (bs[pos]'hlt) :: (bs.drop (pos + 1)).takeWhile isAsciiDigit := by
    dsimp only [ds]; rw [hdrop, List.takeWhile_cons]; simp [hdig]
  have hdsNe : ds ≠ [] := by rw [hdsCons]; simp
  have hdsAll : ds.all isAsciiDigit = true := by
    rw [List.all_eq_true]; intro x hx; exact mem_takeWhile_imp hx
  have hscan := scanOctetAux_eq_spec bs pos (bs.length - pos) (Nat.le_refl _) 0 0
    (by decide) (fun _ => rfl) (Or.inr hdsNe)
  change scanOctetAux (bs.length - pos) bs pos 0 0 = _
  rw [hscan]; unfold parseIpv4Octet
  have hneF : ds.isEmpty = false := by rw [hdsCons]; rfl
  simp only [hneF, hdsAll, Bool.not_true, Bool.false_or, Bool.or_false, Nat.lt_irrefl,
    false_and, false_or, true_and]
  have hgt3 : ds.length > 3 → ¬ (ds.length > 1 ∧ ds.getD 0 0 = 0x30) →
      ds.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0 > 255 := by
    intro hlen hnl
    cases h1 : ds with
    | nil => rw [h1] at hlen; simp at hlen
    | cons d0 r0 =>
      have hd0d : isAsciiDigit d0 = true := List.all_eq_true.mp hdsAll d0 (by rw [h1]; simp)
      have hd0n : 0x30 ≤ d0.toNat ∧ d0.toNat ≤ 0x39 := by
        simpa [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] using hd0d
      have hd0ne : d0 ≠ 0x30 := fun heq => hnl ⟨by omega, by rw [h1]; exact heq⟩
      have hd0ge : d0.toNat - 0x30 ≥ 1 := by
        have : d0.toNat ≠ 0x30 := fun h => hd0ne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
          (by simpa using h)))
        omega
      rw [List.foldl_cons, Nat.zero_mul, Nat.zero_add, foldl_dec_step]
      have hr0 : r0.length ≥ 3 := by rw [h1, List.length_cons] at hlen; omega
      have hpow : 1000 ≤ 10 ^ r0.length := Nat.pow_le_pow_right (n := 10) (by decide) hr0
      have hmul := Nat.mul_le_mul hd0ge hpow
      omega
  change (if (ds.length > 1 ∧ ds.getD 0 0 = 0x30) ∨
      ds.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0 > 255 then none
    else some (UInt8.ofNat (ds.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0),
      pos + ds.length)) = _
  by_cases hlead : ds.length > 1 ∧ ds.getD 0 0 = 0x30
  · have hld : 1 < ds.length ∧ ds[0]?.getD 0 = 0x30 := by
      simpa [List.getD_eq_getElem?_getD] using hlead
    have hdisj : (ds.length > 1 ∧ ds.getD 0 0 = 0x30) ∨
        ds.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0 > 255 := Or.inl hlead
    rw [ite_eq_left hdisj]
    by_cases h3 : ds.length > 3 <;> simp [h3, hld.1, hld.2]
  · have hld : ¬ (1 < ds.length ∧ ds[0]?.getD 0 = 0x30) := by
      simpa [List.getD_eq_getElem?_getD] using hlead
    by_cases hbig : ds.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0 > 255
    · have hdisj : (ds.length > 1 ∧ ds.getD 0 0 = 0x30) ∨
          ds.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0 > 255 := Or.inr hbig
      rw [ite_eq_left hdisj]
      have hleF : decide (ds.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0 ≤ 255) = false :=
        decide_eq_false (by omega)
      by_cases h3 : ds.length > 3 <;> simp [h3, hld, hleF]
    · have h3 : ¬ (ds.length > 3) := fun h => hbig (hgt3 h hlead)
      have hl : ¬ ((ds.length > 1 ∧ ds.getD 0 0 = 0x30) ∨
          ds.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0 > 255) := fun h =>
        h.elim hlead hbig
      rw [ite_eq_right hl]
      have hleT : decide (ds.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0 ≤ 255) = true :=
        decide_eq_true (by omega)
      simp [h3, hld, hleT]

/-- Pure suffix parser matching `k` remaining IPv4 octets starting at `pos` (after any dot). -/
private def parseIpv4Tail : Nat → List UInt8 → Nat → Option (List UInt8)
  | 0, _, _ => none
  | k + 1, bs, pos =>
    match bs[pos]? with
    | some c =>
      if isAsciiDigit c then
        match scanOctetAux (bs.length - pos) bs pos 0 0 with
        | some (o, pos2) =>
          if k == 0 then if pos2 == bs.length then some [o] else none
          else
            match bs[pos2]? with
            | some 0x2e => (parseIpv4Tail k bs (pos2 + 1)).map (fun os => o :: os)
            | _ => none
        | none => none
      else none
    | none => none

private theorem parseIpv4Octet_none_of_not_digit {seg : List UInt8} {x : UInt8}
    (hx : x ∈ seg) (hnd : isAsciiDigit x = false) : parseIpv4Octet seg = none := by
  unfold parseIpv4Octet
  have hallF : seg.all isAsciiDigit = false := by
    rw [List.all_eq_false]; exact ⟨x, hx, by simp [hnd]⟩
  simp [hallF]

private theorem parseIpv4Tail_eq_split :
    ∀ (k : Nat) (bs : List UInt8) (pos : Nat) (_hpos : pos ≤ bs.length),
      parseIpv4Tail (k + 1) bs pos =
        let parts := splitByteAux 0x2e (bs.drop pos) []
        if parts.length = k + 1 then parts.mapM parseIpv4Octet else none := by
  intro k
  induction k with
  | zero =>
    intro bs pos hpos
    unfold parseIpv4Tail
    by_cases hlt : pos < bs.length
    · let c := bs[pos]'hlt
      have hget : bs[pos]? = some c := List.getElem?_eq_getElem hlt
      have hdrop : bs.drop pos = c :: bs.drop (pos + 1) := List.drop_eq_getElem_cons hlt
      rw [hget]
      by_cases hcd : isAsciiDigit c = true
      · simp only [hcd, ↓reduceIte]
        rw [scanOctetAux_eq_parseIpv4Octet bs pos hlt hcd]
        let ds := (bs.drop pos).takeWhile isAsciiDigit
        let tail := (bs.drop pos).drop ds.length
        have hdecomp : bs.drop pos = ds ++ tail := (takeWhile_append_drop _ _).symm
        have hdsNe2e : ∀ b ∈ ds, b ≠ 0x2e := by
          intro b hb heq; subst heq
          have := mem_takeWhile_imp hb; simp [isAsciiDigit] at this
        have hsp := splitByteAux_nonsep_append 0x2e ds tail hdsNe2e
        rw [← hdecomp] at hsp
        cases htail : tail with
        | nil =>
          have hlenEq : pos + ds.length = bs.length := by
            have := congrArg List.length hdecomp
            rw [htail, List.append_nil, List.length_drop] at this; omega
          have hsp1 : splitByteAux 0x2e (bs.drop pos) [] = [ds] := by
            rw [hsp, htail]; simp [splitByteAux]
          rw [hsp1]
          cases ho : parseIpv4Octet ds <;> simp [ho, hlenEq, ds]
        | cons x rest =>
          have hlt2 : pos + ds.length < bs.length := by
            have := congrArg List.length hdecomp
            rw [htail, List.length_append, List.length_cons, List.length_drop] at this; omega
          have hneLen : (pos + ds.length == bs.length) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hLHS : (match (parseIpv4Octet ds).map (fun o => (o, pos + ds.length)) with
              | some (o, pos2) =>
                if (0 == 0) = true then if (pos2 == bs.length) = true then some [o] else none
                else match bs[pos2]? with
                  | some 0x2e => (parseIpv4Tail 0 bs (pos2 + 1)).map (fun os => o :: os)
                  | _ => none
              | none => none) = none := by
            cases parseIpv4Octet ds <;> simp [hneLen]
          dsimp only [ds] at hLHS; rw [hLHS]
          by_cases hx2e : x = 0x2e
          · subst hx2e
            have hsp2 : splitByteAux 0x2e (bs.drop pos) [] = ds :: splitByteAux 0x2e rest [] := by
              rw [hsp, htail]; simp [splitByteAux]
            have hneRest := splitByteAux_nonempty 0x2e rest []
            rw [hsp2]; simp [hneRest]
          · have hnd : isAsciiDigit x = false := by
              have htw : (ds ++ x :: rest).takeWhile isAsciiDigit = ds := by
                rw [← htail, ← hdecomp]
              have h2 := congrArg List.length htw
              have hallD : ∀ b ∈ ds, isAsciiDigit b = true := fun b hb => mem_takeWhile_imp hb
              have hstep : ∀ l : List UInt8, (∀ b ∈ l, isAsciiDigit b = true) →
                  (l ++ x :: rest).takeWhile isAsciiDigit =
                    l ++ (x :: rest).takeWhile isAsciiDigit := by
                intro l; induction l with
                | nil => intro _; simp
                | cons a al ihl =>
                  intro ha; simp only [List.cons_append, List.takeWhile_cons,
                    ha a (by simp), ↓reduceIte, ihl (fun b hb => ha b (by simp [hb]))]
              rw [hstep ds hallD, List.takeWhile_cons] at h2
              cases hcx : isAsciiDigit x
              · rfl
              · simp [hcx] at h2
            have hspX : splitByteAux 0x2e (bs.drop pos) [] =
                match splitByteAux 0x2e rest [] with
                | [] => [ds ++ [x]]
                | hd :: tl => (ds ++ x :: hd) :: tl := by
              rw [hsp, htail, splitByteAux]
              simp only [beq_eq_false_iff_ne.mpr hx2e, Bool.false_eq_true, ↓reduceIte]
              rw [splitByteAux_cons_acc]
              cases splitByteAux 0x2e rest [] <;> simp
            rw [hspX]
            cases splitByteAux 0x2e rest [] with
            | nil =>
              have hnone := parseIpv4Octet_none_of_not_digit (seg := ds ++ [x]) (x := x)
                (by simp) hnd
              simp [hnone]
            | cons hd tl =>
              have hnone := parseIpv4Octet_none_of_not_digit (seg := ds ++ x :: hd) (x := x)
                (by simp) hnd
              by_cases htl : tl = []
              · subst htl; simp [hnone]
              · simp [htl]
      · have hcdF : isAsciiDigit c = false := Bool.eq_false_iff.mpr hcd
        simp only [hcdF, Bool.false_eq_true, ↓reduceIte]
        rw [hdrop]; unfold splitByteAux
        by_cases hc2e : c = 0x2e
        · rw [hc2e]; simp only [beq_self_eq_true, ↓reduceIte, List.reverse_nil]
          have hne := splitByteAux_nonempty 0x2e (bs.drop (pos + 1)) []
          simp [hne]
        · simp only [beq_eq_false_iff_ne.mpr hc2e, Bool.false_eq_true, ↓reduceIte]
          rw [splitByteAux_cons_acc]
          cases splitByteAux 0x2e (bs.drop (pos + 1)) [] with
          | nil =>
            have hnone := parseIpv4Octet_none_of_not_digit (seg := [c]) (x := c) (by simp) hcdF
            simp [hnone]
          | cons hd tl =>
            have hnone := parseIpv4Octet_none_of_not_digit (seg := c :: hd) (x := c) (by simp) hcdF
            by_cases htl : tl = []
            · subst htl; simp [hnone]
            · simp [htl]
    · have hge : bs.length ≤ pos := by omega
      rw [List.getElem?_eq_none hge, List.drop_eq_nil_of_le hge]
      simp [splitByteAux, parseIpv4Octet]
  | succ k ih =>
    intro bs pos hpos
    unfold parseIpv4Tail
    by_cases hlt : pos < bs.length
    · let c := bs[pos]'hlt
      have hget : bs[pos]? = some c := List.getElem?_eq_getElem hlt
      have hdrop : bs.drop pos = c :: bs.drop (pos + 1) := List.drop_eq_getElem_cons hlt
      rw [hget]
      by_cases hcd : isAsciiDigit c = true
      · simp only [hcd, ↓reduceIte]
        rw [scanOctetAux_eq_parseIpv4Octet bs pos hlt hcd]
        let ds := (bs.drop pos).takeWhile isAsciiDigit
        let tail := (bs.drop pos).drop ds.length
        have hdecomp : bs.drop pos = ds ++ tail := (takeWhile_append_drop _ _).symm
        have hdsNe2e : ∀ b ∈ ds, b ≠ 0x2e := by
          intro b hb heq; subst heq
          have := mem_takeWhile_imp hb; simp [isAsciiDigit] at this
        have hsp := splitByteAux_nonsep_append 0x2e ds tail hdsNe2e
        rw [← hdecomp] at hsp
        cases htail : tail with
        | nil =>
          have hlenEq : pos + ds.length = bs.length := by
            have := congrArg List.length hdecomp
            rw [htail, List.append_nil, List.length_drop] at this; omega
          have hsp1 : splitByteAux 0x2e (bs.drop pos) [] = [ds] := by
            rw [hsp, htail]; simp [splitByteAux]
          have hnone2 : bs[pos + ds.length]? = none := List.getElem?_eq_none (by omega)
          rw [hsp1]
          cases parseIpv4Octet ds <;> simp [hnone2, ds]
        | cons x rest =>
          have hlt2 : pos + ds.length < bs.length := by
            have := congrArg List.length hdecomp
            rw [htail, List.length_append, List.length_cons, List.length_drop] at this; omega
          have hdrop2 : bs.drop (pos + ds.length) = x :: rest := by
            rw [← List.drop_drop, ← htail]
          have hget2 : bs[pos + ds.length]? = some x := by
            have h1 := List.drop_eq_getElem_cons hlt2
            rw [hdrop2] at h1; cases h1; exact List.getElem?_eq_getElem hlt2
          by_cases hx2e : x = 0x2e
          · subst hx2e
            have hrestDrop : bs.drop (pos + ds.length + 1) = rest := by
              rw [show pos + ds.length + 1 = (pos + ds.length) + 1 from rfl,
                ← List.drop_drop, hdrop2]; rfl
            have hsp2 : splitByteAux 0x2e (bs.drop pos) [] =
                ds :: splitByteAux 0x2e (bs.drop (pos + ds.length + 1)) [] := by
              rw [hsp, htail, hrestDrop]; simp [splitByteAux]
            rw [hsp2]
            have hrec := ih bs (pos + ds.length + 1) (by omega)
            cases ho : parseIpv4Octet ds with
            | none => simp [ho, ds]
            | some o =>
              dsimp only [ds] at hget2 hrec ho ⊢
              simp only [Option.map_some, hget2, hrec, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
              by_cases hlen : (splitByteAux 0x2e
                  (bs.drop (pos + ((bs.drop pos).takeWhile isAsciiDigit).length + 1)) []).length =
                  k + 1
              · simp only [hlen, ↓reduceIte, List.length_cons, List.mapM_cons, ho,
                  Option.bind_some, bind, pure]
                cases List.mapM parseIpv4Octet (splitByteAux 0x2e
                  (bs.drop (pos + ((bs.drop pos).takeWhile isAsciiDigit).length + 1)) []) <;> rfl
              · simp [hlen]
          · have hnd : isAsciiDigit x = false := by
              have htw : (ds ++ x :: rest).takeWhile isAsciiDigit = ds := by
                rw [← htail, ← hdecomp]
              have h2 := congrArg List.length htw
              have hallD : ∀ b ∈ ds, isAsciiDigit b = true := fun b hb => mem_takeWhile_imp hb
              have hstep : ∀ l : List UInt8, (∀ b ∈ l, isAsciiDigit b = true) →
                  (l ++ x :: rest).takeWhile isAsciiDigit =
                    l ++ (x :: rest).takeWhile isAsciiDigit := by
                intro l; induction l with
                | nil => intro _; simp
                | cons a al ihl =>
                  intro ha; simp only [List.cons_append, List.takeWhile_cons,
                    ha a (by simp), ↓reduceIte, ihl (fun b hb => ha b (by simp [hb]))]
              rw [hstep ds hallD, List.takeWhile_cons] at h2
              cases hcx : isAsciiDigit x
              · rfl
              · simp [hcx] at h2
            have hLHS : (match (parseIpv4Octet ds).map (fun o => (o, pos + ds.length)) with
                | some (o, pos2) =>
                  if (k + 1 == 0) = true then if (pos2 == bs.length) = true then some [o] else none
                  else match bs[pos2]? with
                    | some 0x2e => (parseIpv4Tail (k + 1) bs (pos2 + 1)).map (fun os => o :: os)
                    | _ => none
                | none => none) = none := by
              cases parseIpv4Octet ds with
              | none => rfl
              | some o =>
                simp only [Option.map_some, hget2, beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte]
                split
                · rename_i heq; exact absurd (Option.some.inj heq) hx2e
                · rfl
            dsimp only [ds] at hLHS; rw [hLHS]
            have hspX : splitByteAux 0x2e (bs.drop pos) [] =
                match splitByteAux 0x2e rest [] with
                | [] => [ds ++ [x]]
                | hd :: tl => (ds ++ x :: hd) :: tl := by
              rw [hsp, htail, splitByteAux]
              simp only [beq_eq_false_iff_ne.mpr hx2e, Bool.false_eq_true, ↓reduceIte]
              rw [splitByteAux_cons_acc]
              cases splitByteAux 0x2e rest [] <;> simp
            rw [hspX]
            cases splitByteAux 0x2e rest [] with
            | nil => simp
            | cons hd tl =>
              have hnone := parseIpv4Octet_none_of_not_digit (seg := ds ++ x :: hd) (x := x)
                (by simp) hnd
              by_cases hl : tl.length = k + 1 <;> simp [hl, hnone]
      · have hcdF : isAsciiDigit c = false := Bool.eq_false_iff.mpr hcd
        simp only [hcdF, Bool.false_eq_true, ↓reduceIte]
        rw [hdrop]; unfold splitByteAux
        by_cases hc2e : c = 0x2e
        · rw [hc2e]; simp only [beq_self_eq_true, ↓reduceIte, List.reverse_nil]
          by_cases hl : (splitByteAux 0x2e (bs.drop (pos + 1)) []).length = k + 1
          · simp [hl, parseIpv4Octet]
          · simp [hl]
        · simp only [beq_eq_false_iff_ne.mpr hc2e, Bool.false_eq_true, ↓reduceIte]
          rw [splitByteAux_cons_acc]
          cases splitByteAux 0x2e (bs.drop (pos + 1)) [] with
          | nil => simp
          | cons hd tl =>
            have hnone := parseIpv4Octet_none_of_not_digit (seg := c :: hd) (x := c) (by simp) hcdF
            by_cases hl : tl.length = k + 1 <;> simp [hl, hnone]
    · have hge : bs.length ≤ pos := by omega
      rw [List.getElem?_eq_none hge, List.drop_eq_nil_of_le hge]
      simp [splitByteAux]

private theorem parseIpv4Tail_4_eq_parseIpv4Asc (bs : List UInt8)
    (hlo : 7 ≤ bs.length) (hhi : bs.length ≤ 15) :
    parseIpv4Tail 4 bs 0 = parseIpv4Asc bs := by
  have h := parseIpv4Tail_eq_split 3 bs 0 (Nat.zero_le _)
  rw [List.drop_zero] at h
  rw [h]; unfold parseIpv4Asc
  have hlenF : (decide (bs.length < 7) || decide (bs.length > 15)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hlenF, Bool.false_eq_true, ↓reduceIte]
  cases hsp : splitByteAux 0x2e bs [] with
  | nil => simp
  | cons p0 r0 =>
    cases r0 with
    | nil => simp
    | cons p1 r1 =>
      cases r1 with
      | nil => simp
      | cons p2 r2 =>
        cases r2 with
        | nil => simp
        | cons p3 r3 =>
          cases r3 with
          | nil =>
            simp only [List.length_cons, List.length_nil, ↓reduceIte, List.mapM_cons, List.mapM_nil,
              pure, bind]
            cases parseIpv4Octet p0 <;> cases parseIpv4Octet p1 <;>
              cases parseIpv4Octet p2 <;> cases parseIpv4Octet p3 <;> rfl
          | cons _ _ => simp

private theorem store_out4_byte {out4Ptr : BitVec 64} {prev : List UInt8} {rem : Nat}
    {b : UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : prev.length + (rem + 1) = 4)
    (hm : (Eq (prev.At out4Ptr) ⋆ region (out4Ptr + BitVec.ofNat 64 prev.length) (rem + 1) ⋆ R)
      m) :
    storeOk m i8 (out4Ptr + BitVec.ofNat 64 prev.length) ∧
    (Eq ((prev ++ [b]).At out4Ptr) ⋆
      region (out4Ptr + BitVec.ofNat 64 (prev.length + 1)) rem ⋆ R)
      (storeMem m i8 (out4Ptr + BitVec.ofNat 64 prev.length) b.toBitVec) := by
  have hsplit := region_split (a := out4Ptr + BitVec.ofNat 64 prev.length) (n1 := 1) (n2 := rem)
    (by omega)
  rw [show rem + 1 = 1 + rem by omega, hsplit] at hm
  obtain ⟨old, hm1⟩ := region_to_cell8 (by fperm hm :
    (region (out4Ptr + BitVec.ofNat 64 prev.length) 1 ⋆
      (Eq (prev.At out4Ptr) ⋆ region (out4Ptr + BitVec.ofNat 64 prev.length + 1#64) rem ⋆ R)) m)
  obtain ⟨hs, hm2⟩ := store_cell (t := i8) b.toBitVec (by decide) hm1
  refine ⟨hs, ?_⟩
  have hc8 : cell (t := i8) (out4Ptr + BitVec.ofNat 64 prev.length) b.toBitVec =
      Eq (([b] : List UInt8).At (out4Ptr + BitVec.ofNat 64 prev.length)) :=
    cell8_eq_byte_At (out4Ptr + BitVec.ofNat 64 prev.length) b
  rw [hc8] at hm2
  rw [Mem.At_append_sep prev [b] out4Ptr (by simp; omega)]
  have hadd : out4Ptr + BitVec.ofNat 64 prev.length + 1#64 =
      out4Ptr + BitVec.ofNat 64 (prev.length + 1) := by
    rw [BitVec.add_assoc, bv64_add_one_eq prev.length (by omega)]
  rw [hadd] at hm2
  fperm hm2

private theorem prev_region_to_region4 {out4Ptr : BitVec 64} {prev : List UInt8} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : prev.length + rem = 4)
    (hm : (Eq (prev.At out4Ptr) ⋆ region (out4Ptr + BitVec.ofNat 64 prev.length) rem ⋆ R) m) :
    (region out4Ptr 4 ⋆ R) m := by
  have h1 := bytes_to_region_sep (R := region (out4Ptr + BitVec.ofNat 64 prev.length) rem ⋆ R)
    rfl (by fperm hm)
  rw [← hlen, region_split (a := out4Ptr) (n1 := prev.length) (n2 := rem) (by omega)]
  fperm h1

private theorem parseIpv4Tail_succ_step {bs prev : List UInt8} {r pos1 p val : Nat} {c1 : UInt8}
    (hgs1 : bs[pos1]? = some c1) (hc1Dig : isAsciiDigit c1 = true)
    (hScRes : scanOctetAux (bs.length - pos1) bs pos1 0 0 = some (UInt8.ofNat val, p)) :
    (parseIpv4Tail (r + 1) bs pos1).map (prev ++ ·) =
      if r = 0 then (if p == bs.length then some (prev ++ [UInt8.ofNat val]) else none)
      else if (prev ++ [UInt8.ofNat val]).isEmpty then
        (parseIpv4Tail r bs p).map ((prev ++ [UInt8.ofNat val]) ++ ·)
      else match bs[p]? with
        | some 0x2e => (parseIpv4Tail r bs (p + 1)).map ((prev ++ [UInt8.ofNat val]) ++ ·)
        | _ => none := by
  cases r with
  | zero =>
    simp only [parseIpv4Tail, hgs1, hc1Dig, hScRes, beq_self_eq_true, ↓reduceIte]
    by_cases hpe : p = bs.length
    · simp [hpe]
    · simp [beq_eq_false_iff_ne.mpr hpe]
  | succ r' =>
    have hneApp : (prev ++ [UInt8.ofNat val]).isEmpty = false := by cases prev <;> rfl
    have hstep : parseIpv4Tail (r' + 2) bs pos1 =
        match bs[p]? with
        | some 0x2e => (parseIpv4Tail (r' + 1) bs (p + 1)).map (UInt8.ofNat val :: ·)
        | _ => none := by
      conv => lhs; unfold parseIpv4Tail
      simp only [hgs1, hc1Dig, hScRes, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    rw [hstep]
    simp only [Nat.succ_ne_zero, ↓reduceIte, hneApp, Bool.false_eq_true]
    cases hb : bs[p]? with
    | none => simp
    | some bx =>
      by_cases hbx : bx = 0x2e
      · subst hbx
        cases parseIpv4Tail (r' + 1) bs (p + 1) with
        | none => rfl
        | some _ => simp [List.append_assoc]
      · split
        · rename_i heq; exact absurd (Option.some.inj heq) hbx
        · simp

private theorem bv32_dec_step {val : Nat} {cp : UInt8} (hval : val ≤ 255)
    (hge30 : 0x30 ≤ cp.toNat) (hle39 : cp.toNat ≤ 0x39) :
    BitVec.ofNat 32 val * 10 + (BitVec.setWidth 32 cp.toBitVec - 48) =
      BitVec.ofNat 32 (val * 10 + (cp.toNat - 0x30)) := by
  apply BitVec.eq_of_toNat_eq
  have hsub : (BitVec.setWidth 32 cp.toBitVec - 48).toNat = cp.toNat - 48 := by
    rw [show (48 : BitVec 32) = 48#32 from rfl,
      BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
          UInt8.toNat_toBitVec]; exact hge30),
      Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]; rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, hsub, BitVec.toNat_ofNat,
    show (10 : BitVec 32).toNat = 10 from rfl,
    Nat.mod_eq_of_lt (by omega : val < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : val * 10 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : val * 10 + (cp.toNat - 48) < 2 ^ 32)]

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_parse_ipv4`. -/
public theorem bssl_x509_parse_ipv4_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslX509ParseIpv4Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_parse_ipv4_body a m Q X := by
  rintro ⟨sPtr, len, out4Ptr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_parse_ipv4_body
  dsimp only [bsslX509ParseIpv4Spec] at hspec
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i8, i32, i64]
  by_cases hS : sPtr = 0#64
  · subst hS; simp only [true_or, ↓reduceIte] at hspec
    exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
  · have hSNe : decide (sPtr = 0#64) = false := decide_eq_false hS
    refine ⟨fun ht => absurd (hSNe.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases hO : out4Ptr = 0#64
    · subst hO; simp only [hS, true_or, or_true, ↓reduceIte] at hspec
      exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
    · have hONe : decide (out4Ptr = 0#64) = false := decide_eq_false hO
      refine ⟨fun ht => absurd (hONe.symm.trans ht) (by decide), fun _ => ?_⟩
      by_cases hLo : len.ult 7#64 = true
      · simp only [hS, hO, hLo, true_or, or_true, ↓reduceIte] at hspec
        exact ⟨fun _ => hspec, fun hf => absurd (hLo.symm.trans hf) (by decide)⟩
      · have hLoF : len.ult 7#64 = false := Bool.eq_false_iff.mpr hLo
        refine ⟨fun ht => absurd (hLoF.symm.trans ht) (by decide), fun _ => ?_⟩
        by_cases hHi : (15#64).ult len = true
        · simp only [hS, hO, hLoF, hHi, or_true, ↓reduceIte] at hspec
          exact ⟨fun _ => hspec, fun hf => absurd (hHi.symm.trans hf) (by decide)⟩
        · have hHiF : (15#64).ult len = false := Bool.eq_false_iff.mpr hHi
          refine ⟨fun ht => absurd (hHiF.symm.trans ht) (by decide), fun _ => ?_⟩
          simp only [hS, hO, hLoF, hHiF, Bool.false_eq_true, or_self, ↓reduceIte] at hspec
          obtain ⟨bs, R, hbsLen, hmReg, hFr, hPost⟩ := hspec
          have hLenLo : 7 ≤ bs.length := by
            rw [hbsLen]; simp only [BitVec.ult, decide_eq_false_iff_not] at hLoF
            show 7 ≤ len.toNat; exact Nat.le_of_not_lt hLoF
          have hLenHi : bs.length ≤ 15 := by
            rw [hbsLen]; simp only [BitVec.ult, decide_eq_false_iff_not] at hHiF
            show len.toNat ≤ 15; exact Nat.le_of_not_lt hHiF
          rw [← parseIpv4Tail_4_eq_parseIpv4Asc bs hLenLo hLenHi] at hPost
          rintro ⟨JPart, ⟨⟩⟩ hJPart
          have hPartLoop : ∀ (rem : Nat) (prev : List UInt8) (pos : Nat) (mk : Mem 64),
              prev.length + rem = 4 → pos ≤ bs.length →
              (Eq (prev.At out4Ptr) ⋆
                region (out4Ptr + BitVec.ofNat 64 prev.length) rem ⋆ R) mk →
              WebPkiFrameBytesReadable ro mk R sPtr bs →
              parseIpv4Tail 4 bs 0 =
                (if rem = 0 then (if pos == bs.length then some prev else none)
                 else if prev.isEmpty then (parseIpv4Tail rem bs pos).map (prev ++ ·)
                 else match bs[pos]? with
                   | some 0x2e => (parseIpv4Tail rem bs (pos + 1)).map (prev ++ ·)
                   | _ => none) →
              JPart (BitVec.ofNat 64 pos, BitVec.ofNat 64 prev.length, ()) mk := by
            intro rem
            induction rem with
            | zero =>
              intro prev pos mk hlen hposLe hmK _ hEq
              have hpl4 : prev.length = 4 := by omega
              apply hJPart.1 (BitVec.ofNat 64 pos, BitVec.ofNat 64 prev.length, ()) mk
              dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                liftCmp, CmpOp.evalBits, i8, i32, i64]
              rw [hpl4]
              have hUltF : (BitVec.ofNat 64 4).ult 4#64 = false := by decide
              refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
              rintro ⟨JRet, ⟨⟩⟩ hJRet
              have hEqLen : decide (BitVec.ofNat 64 pos = len) = decide (pos = bs.length) := by
                rw [decide_eq_decide]
                constructor
                · intro h; have ht := congrArg BitVec.toNat h
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
                    ← hbsLen] at ht
                  exact ht
                · intro h; subst h; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbsLen]
              rw [hEqLen]
              simp only [↓reduceIte] at hEq
              by_cases hEnd : pos = bs.length
              · have hp4 : parseIpv4Tail 4 bs 0 = some prev := by simpa [hEnd] using hEq
                rw [hp4] at hPost; dsimp only at hPost
                have hmOut : (Eq (prev.At out4Ptr) ⋆ R) mk := by
                  have hreg0 : region (out4Ptr + BitVec.ofNat 64 prev.length) 0 = emp :=
                    funext fun m0 => propext
                      ⟨region_len0 _ 0 rfl m0, region_zero_of_emp _ 0 rfl m0⟩
                  rw [hreg0] at hmK; fperm hmK
                exact ⟨fun _ => hJRet.1 (1#32, ()) mk
                    (by dsimp only [wpRoInd, vals, Arg.val]; exact hPost mk hmOut),
                  fun hf => absurd ((decide_eq_true hEnd).symm.trans hf) (by decide)⟩
              · have hp4 : parseIpv4Tail 4 bs 0 = none := by
                  simpa [beq_eq_false_iff_ne.mpr hEnd] using hEq
                rw [hp4] at hPost; dsimp only at hPost
                exact ⟨fun ht => absurd ((decide_eq_false hEnd).symm.trans ht) (by decide),
                  fun _ => hJRet.1 (0#32, ()) mk
                    (by dsimp only [wpRoInd, vals, Arg.val]
                        exact hPost mk (prev_region_to_region4 hlen hmK))⟩
            | succ r ih =>
              intro prev pos mk hlen hposLe hmK hFrK hEq
              apply hJPart.1 (BitVec.ofNat 64 pos, BitVec.ofNat 64 prev.length, ()) mk
              dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                liftCmp, CmpOp.evalBits, i8, i32, i64]
              have hUltT : (BitVec.ofNat 64 prev.length).ult 4#64 = true := by
                simp only [BitVec.ult, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : prev.length < 2 ^ 64), decide_eq_true_eq]
                show prev.length < 4; omega
              refine ⟨fun _ => ?_, fun hf => absurd (hUltT.symm.trans hf) (by decide)⟩
              have hbsMemK : BytesReadable ro mk sPtr bs :=
                webPkiFrameBytesReadable_to_bytesReadable (by fperm hmK :
                  ((Eq (prev.At out4Ptr) ⋆
                    region (out4Ptr + BitVec.ofNat 64 prev.length) (r + 1)) ⋆ R) mk) hFrK
              have hLdK : ∀ (i : Nat) (hi : i < bs.length),
                  loadVal (roLoadMem ro.mem mk) i8 (sPtr + BitVec.ofNat 64 i) =
                    some (bs[i]'hi).toBitVec :=
                fun i hi => load_byte_of_bytesReadable hbsMemK hi (by omega)
              have hFailNone : parseIpv4Tail 4 bs 0 = none → Q (0#32, ()) mk := by
                intro hnone; rw [hnone] at hPost; dsimp only at hPost
                exact hPost mk (prev_region_to_region4 hlen hmK)
              -- Join `JDot (pos1)` after optional dot consumption
              rintro ⟨JDot, ⟨⟩⟩ hJDot
              have hAfterDot : ∀ (pos1 : Nat), pos1 ≤ bs.length →
                  parseIpv4Tail 4 bs 0 = (parseIpv4Tail (r + 1) bs pos1).map (prev ++ ·) →
                  JDot (BitVec.ofNat 64 pos1, ()) mk := by
                intro pos1 hp1Le hEq1
                apply hJDot.1 (BitVec.ofNat 64 pos1, ()) mk
                dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                  liftCmp, CmpOp.evalBits, i8, i32, i64]
                have hUge1 : len.ule (BitVec.ofNat 64 pos1) = decide (bs.length ≤ pos1) := by
                  simp only [BitVec.ule, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : pos1 < 2 ^ 64), hbsLen]
                rw [hUge1]
                by_cases hEnd1 : bs.length ≤ pos1
                · refine ⟨fun _ => hFailNone ?_,
                    fun hf => absurd ((decide_eq_true hEnd1).symm.trans hf) (by decide)⟩
                  have hgn : bs[pos1]? = none := List.getElem?_eq_none hEnd1
                  rw [hEq1]; cases r <;> simp [parseIpv4Tail, hgn]
                · have hp1Lt : pos1 < bs.length := by omega
                  refine ⟨fun ht => absurd ((decide_eq_false hEnd1).symm.trans ht) (by decide),
                    fun _ => ?_⟩
                  let c1 := bs[pos1]'hp1Lt
                  refine ⟨c1.toBitVec, hLdK pos1 hp1Lt, ?_⟩
                  have hlt30 : ∀ (b : UInt8), (BitVec.setWidth 32 b.toBitVec).ult (48 : BitVec 32) =
                      decide (b.toNat < 0x30) := fun b => by
                    simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                      UInt8.toNat_toBitVec, show (48 : BitVec 32).toNat = 0x30 from rfl]
                  have hgt39 : ∀ (b : UInt8), (57 : BitVec 32).ult (BitVec.setWidth 32 b.toBitVec) =
                      decide (0x39 < b.toNat) := fun b => by
                    simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                      UInt8.toNat_toBitVec, show (57 : BitVec 32).toNat = 0x39 from rfl]
                  have hBadDig1 : isAsciiDigit c1 = false → Q (0#32, ()) mk := by
                    intro hnd; apply hFailNone
                    have hgs : bs[pos1]? = some c1 := List.getElem?_eq_getElem hp1Lt
                    rw [hEq1]; cases r <;> simp [parseIpv4Tail, hgs, hnd]
                  rw [hlt30 c1]
                  by_cases hlo1 : c1.toNat < 0x30
                  · exact ⟨fun _ => hBadDig1 (by
                        simp only [isAsciiDigit, Bool.and_eq_false_iff,
                          decide_eq_false_iff_not]; omega),
                      fun hf => absurd ((decide_eq_true hlo1).symm.trans hf) (by decide)⟩
                  · refine ⟨fun ht => absurd ((decide_eq_false hlo1).symm.trans ht) (by decide),
                      fun _ => ?_⟩
                    refine ⟨c1.toBitVec, hLdK pos1 hp1Lt, ?_⟩
                    rw [hgt39 c1]
                    by_cases hhi1 : 0x39 < c1.toNat
                    · exact ⟨fun _ => hBadDig1 (by
                          simp only [isAsciiDigit, Bool.and_eq_false_iff,
                            decide_eq_false_iff_not]; omega),
                        fun hf => absurd ((decide_eq_true hhi1).symm.trans hf) (by decide)⟩
                    · refine ⟨fun ht => absurd ((decide_eq_false hhi1).symm.trans ht) (by decide),
                        fun _ => ?_⟩
                      have hc1Dig : isAsciiDigit c1 = true := by
                        simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq]; omega
                      have hgs1 : bs[pos1]? = some c1 := List.getElem?_eq_getElem hp1Lt
                      -- Inner `while` loop scanning digits from `(pos1, 0, 0)`
                      rintro ⟨JWh, ⟨⟩⟩ hJWh
                      have hStoreExit : ∀ (p val : Nat), p ≤ bs.length → val ≤ 255 →
                          scanOctetAux (bs.length - pos1) bs pos1 0 0 =
                            some (UInt8.ofNat val, p) →
                          storeOk mk i8 (out4Ptr + BitVec.ofNat 64 prev.length) ∧
                          JPart (BitVec.ofNat 64 p, BitVec.ofNat 64 prev.length + 1, ())
                            (storeMem mk i8 (out4Ptr + BitVec.ofNat 64 prev.length)
                              (BitVec.setWidth 8 (BitVec.ofNat 32 val))) := by
                        intro p val hpLe hval hScRes
                        have htrunc : BitVec.setWidth 8 (BitVec.ofNat 32 val) =
                            (UInt8.ofNat val).toBitVec := by
                          apply BitVec.eq_of_toNat_eq
                          simp [BitVec.toNat_ofNat, UInt8.toNat_ofNat',
                            Nat.mod_eq_of_lt (by omega : val < 256)]
                        rw [htrunc]
                        obtain ⟨hsB, hmNext⟩ := store_out4_byte (b := UInt8.ofNat val) hlen hmK
                        have hFrNext : WebPkiFrameBytesReadable ro
                            (storeMem mk i8 (out4Ptr + BitVec.ofNat 64 prev.length)
                              (UInt8.ofNat val).toBitVec) R sPtr bs := by
                          rcases hFrK with hRam | ⟨hDisj, R_ro, hRo⟩
                          · exact Or.inl hRam
                          · exact Or.inr ⟨storeMem_inter_eq_empty_of_disjoint hDisj hsB, R_ro,
                              hRo⟩
                        refine ⟨hsB, ?_⟩
                        rw [show (1 : BitVec 64) = 1#64 from rfl,
                          bv64_add_one_eq prev.length (by omega),
                          show prev.length + 1 = (prev ++ [UInt8.ofNat val]).length by simp]
                        refine ih (prev ++ [UInt8.ofNat val]) p _ (by simp; omega)
                          hpLe (by simpa [List.length_append] using hmNext) hFrNext ?_
                        rw [hEq1]; exact parseIpv4Tail_succ_step hgs1 hc1Dig hScRes
                      have hWhLoop : ∀ (fuel : Nat) (p val dig : Nat),
                          p ≤ bs.length → bs.length - p ≤ fuel → val ≤ 255 → dig ≤ p →
                          scanOctetAux (bs.length - p) bs p val dig =
                            scanOctetAux (bs.length - pos1) bs pos1 0 0 →
                          JWh (BitVec.ofNat 64 p, BitVec.ofNat 32 val,
                            BitVec.ofNat 64 dig, ()) mk := by
                        intro fuel
                        induction fuel with
                        | zero =>
                          intro p val dig hpLe hfl hval _ hScEq
                          have hpeq : p = bs.length := by omega
                          subst hpeq
                          apply hJWh.1 (BitVec.ofNat 64 bs.length, BitVec.ofNat 32 val,
                            BitVec.ofNat 64 dig, ()) mk
                          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
                            lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
                          rintro ⟨JWhEx, ⟨⟩⟩ hJWhEx
                          have hUltF : (BitVec.ofNat 64 bs.length).ult len = false := by
                            simp only [BitVec.ult, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
                              decide_eq_false_iff_not]
                            omega
                          refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
                          apply hJWhEx.1 () mk
                          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
                            lift1, lift2, i8, i32, i64]
                          exact hStoreExit bs.length val (Nat.le_refl _) hval
                            (by rw [← hScEq, Nat.sub_self]; rfl)
                        | succ f ihW =>
                          intro p val dig hpLe hfl hval hdigLe hScEq
                          apply hJWh.1 (BitVec.ofNat 64 p, BitVec.ofNat 32 val,
                            BitVec.ofNat 64 dig, ()) mk
                          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
                            lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
                          rintro ⟨JWhEx, ⟨⟩⟩ hJWhEx
                          have hExGo : scanOctetAux (bs.length - pos1) bs pos1 0 0 =
                              some (UInt8.ofNat val, p) → JWhEx () mk := fun hScRes => by
                            apply hJWhEx.1 () mk
                            dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
                              lift1, lift2, i8, i32, i64]
                            exact hStoreExit p val hpLe hval hScRes
                          by_cases hpLt : p < bs.length
                          · have hUltT : (BitVec.ofNat 64 p).ult len = true := by
                              simp only [BitVec.ult, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), decide_eq_true_eq]
                              omega
                            refine ⟨fun _ => ?_, fun hf => absurd (hUltT.symm.trans hf) (by decide)⟩
                            let cp := bs[p]'hpLt
                            have hgp : bs[p]? = some cp := List.getElem?_eq_getElem hpLt
                            refine ⟨cp.toBitVec, hLdK p hpLt, ?_⟩
                            have huge30 : (48 : BitVec 32).ule (BitVec.setWidth 32 cp.toBitVec) =
                                decide (0x30 ≤ cp.toNat) := by
                              simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32)
                                (by decide), UInt8.toNat_toBitVec,
                                show (48 : BitVec 32).toNat = 0x30 from rfl]
                            have hule39 : (BitVec.setWidth 32 cp.toBitVec).ule (57 : BitVec 32) =
                                decide (cp.toNat ≤ 0x39) := by
                              simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32)
                                (by decide), UInt8.toNat_toBitVec,
                                show (57 : BitVec 32).toNat = 0x39 from rfl]
                            have hNotDigEx : isAsciiDigit cp = false → JWhEx () mk := by
                              intro hnd
                              apply hExGo
                              rw [← hScEq, show bs.length - p = (bs.length - (p + 1)) + 1 by omega]
                              simp [scanOctetAux, hgp, hnd]
                            rw [huge30]
                            by_cases hge30 : 0x30 ≤ cp.toNat
                            · refine ⟨fun _ => ?_,
                                fun hf => absurd ((decide_eq_true hge30).symm.trans hf) (by decide)⟩
                              refine ⟨cp.toBitVec, hLdK p hpLt, ?_⟩
                              rw [hule39]
                              by_cases hle39 : cp.toNat ≤ 0x39
                              · refine ⟨fun _ => ?_, fun hf =>
                                    absurd ((decide_eq_true hle39).symm.trans hf) (by decide)⟩
                                have hcpDig : isAsciiDigit cp = true := by
                                  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq]
                                  exact ⟨hge30, hle39⟩
                                have hScUnf : scanOctetAux (bs.length - pos1) bs pos1 0 0 =
                                    if dig > 0 && val == 0 then none
                                    else
                                      let val' := val * 10 + (cp.toNat - 0x30)
                                      if val' > 255 then none
                                      else scanOctetAux (bs.length - (p + 1)) bs (p + 1) val'
                                        (dig + 1) := by
                                  rw [← hScEq,
                                    show bs.length - p = (bs.length - (p + 1)) + 1 by omega]
                                  simp [scanOctetAux, hgp, hcpDig]
                                have hFailSc : scanOctetAux (bs.length - pos1) bs pos1 0 0 = none →
                                    Q (0#32, ()) mk := by
                                  intro hsn; apply hFailNone; rw [hEq1]
                                  cases r <;> simp [parseIpv4Tail, hgs1, hc1Dig, hsn]
                                -- Check `digits > 0 && val == 0`
                                rintro ⟨JNoLead, ⟨⟩⟩ hJNoLead
                                have hNoLeadGo : (dig > 0 && val == 0) = false → JNoLead () mk := by
                                  intro hnl
                                  apply hJNoLead.1 () mk
                                  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
                                    lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
                                  refine ⟨cp.toBitVec, hLdK p hpLt, ?_⟩
                                  let val' := val * 10 + (cp.toNat - 0x30)
                                  rw [bv32_dec_step hval hge30 hle39]
                                  have hGt255 : (255 : BitVec 32).ult (BitVec.ofNat 32 val') =
                                      decide (255 < val') := by
                                    simp only [BitVec.ult, BitVec.toNat_ofNat,
                                      show (255 : BitVec 32).toNat = 255 from rfl,
                                      Nat.mod_eq_of_lt (by omega : val' < 2 ^ 32)]
                                  rw [hGt255]
                                  by_cases hov : 255 < val'
                                  · refine ⟨fun _ => hFailSc ?_,
                                      fun hf => absurd ((decide_eq_true hov).symm.trans hf)
                                        (by decide)⟩
                                    rw [hScUnf]; dsimp only [val'] at hov; simp [hnl, hov]
                                  · refine ⟨fun ht => absurd ((decide_eq_false hov).symm.trans ht)
                                        (by decide), fun _ => ?_⟩
                                    rw [show (1 : BitVec 64) = 1#64 from rfl,
                                      bv64_add_one_eq p (by omega),
                                      bv64_add_one_eq dig (by omega)]
                                    have hScNext : scanOctetAux (bs.length - (p + 1)) bs (p + 1)
                                        val' (dig + 1) =
                                        scanOctetAux (bs.length - pos1) bs pos1 0 0 := by
                                      rw [hScUnf]; dsimp only [val'] at hov ⊢; simp [hnl, hov]
                                    exact ihW (p + 1) val' (dig + 1) (by omega) (by omega)
                                      (by omega) (by omega) hScNext
                                have hDigGt : (0 : BitVec 64).ult (BitVec.ofNat 64 dig) =
                                    decide (0 < dig) := by
                                  simp only [BitVec.ult, BitVec.toNat_ofNat,
                                    show (0 : BitVec 64).toNat = 0 from rfl,
                                    Nat.mod_eq_of_lt (by omega : dig < 2 ^ 64)]
                                rw [hDigGt]
                                by_cases hdPos : 0 < dig
                                · refine ⟨fun _ => ?_,
                                    fun hf => absurd ((decide_eq_true hdPos).symm.trans hf)
                                      (by decide)⟩
                                  have hValZ : decide (BitVec.ofNat 32 val = 0) =
                                      decide (val = 0) := by
                                    rw [decide_eq_decide]
                                    constructor
                                    · intro h; have ht := congrArg BitVec.toNat h
                                      rw [BitVec.toNat_ofNat,
                                        Nat.mod_eq_of_lt (by omega : val < 2 ^ 32)] at ht
                                      exact ht
                                    · intro h; subst h; rfl
                                  rw [hValZ]
                                  by_cases hv0 : val = 0
                                  · refine ⟨fun _ => hFailSc ?_,
                                      fun hf => absurd ((decide_eq_true hv0).symm.trans hf)
                                        (by decide)⟩
                                    rw [hScUnf]; simp [hdPos, hv0]
                                  · exact ⟨fun ht => absurd ((decide_eq_false hv0).symm.trans ht)
                                        (by decide),
                                      fun _ => hNoLeadGo (by simp [hv0])⟩
                                · exact ⟨fun ht => absurd ((decide_eq_false hdPos).symm.trans ht)
                                      (by decide),
                                    fun _ => hNoLeadGo (by simp [hdPos])⟩
                              · exact ⟨fun ht => absurd ((decide_eq_false hle39).symm.trans ht)
                                    (by decide),
                                  fun _ => hNotDigEx (by
                                    simp only [isAsciiDigit, Bool.and_eq_false_iff,
                                      decide_eq_false_iff_not]; omega)⟩
                            · exact ⟨fun ht => absurd ((decide_eq_false hge30).symm.trans ht)
                                  (by decide),
                                fun _ => hNotDigEx (by
                                  simp only [isAsciiDigit, Bool.and_eq_false_iff,
                                    decide_eq_false_iff_not]; omega)⟩
                          · have hUltF : (BitVec.ofNat 64 p).ult len = false := by
                              simp only [BitVec.ult, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), decide_eq_false_iff_not]
                              omega
                            refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide),
                              fun _ => hExGo ?_⟩
                            have hpeq : p = bs.length := by omega
                            subst hpeq; rw [← hScEq, Nat.sub_self]; rfl
                      simpa using hWhLoop (bs.length - pos1) pos1 0 0 hp1Le (Nat.le_refl _)
                        (by decide) (Nat.zero_le _) rfl
              -- Consume optional dot if `part > 0`
              by_cases hPrevEmpty : prev = []
              · subst hPrevEmpty
                have hGtF : (0#64 : BitVec 64).ult (BitVec.ofNat 64 0) = false := by decide
                refine ⟨fun ht => absurd (hGtF.symm.trans ht) (by decide), fun _ => ?_⟩
                exact hAfterDot pos hposLe (by simpa using hEq)
              · have hPrevPos : 0 < prev.length := by
                  cases prev with
                  | nil => exact absurd rfl hPrevEmpty
                  | cons _ _ => exact Nat.succ_pos _
                have hPrevNE : prev.isEmpty = false := by
                  cases prev with
                  | nil => exact absurd rfl hPrevEmpty
                  | cons _ _ => rfl
                have hGtT : (0#64 : BitVec 64).ult (BitVec.ofNat 64 prev.length) = true := by
                  simp only [BitVec.ult, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : prev.length < 2 ^ 64), decide_eq_true_eq]
                  exact hPrevPos
                refine ⟨fun _ => ?_, fun hf => absurd (hGtT.symm.trans hf) (by decide)⟩
                have hUge0 : len.ule (BitVec.ofNat 64 pos) = decide (bs.length ≤ pos) := by
                  simp only [BitVec.ule, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), hbsLen]
                rw [hUge0]
                by_cases hEnd0 : bs.length ≤ pos
                · refine ⟨fun _ => hFailNone ?_,
                    fun hf => absurd ((decide_eq_true hEnd0).symm.trans hf) (by decide)⟩
                  have hgn : bs[pos]? = none := List.getElem?_eq_none hEnd0
                  simpa [hPrevNE, hgn] using hEq
                · have hp0Lt : pos < bs.length := by omega
                  refine ⟨fun ht => absurd ((decide_eq_false hEnd0).symm.trans ht) (by decide),
                    fun _ => ?_⟩
                  let cd := bs[pos]'hp0Lt
                  refine ⟨cd.toBitVec, hLdK pos hp0Lt, ?_⟩
                  by_cases hDot : cd = 0x2e
                  · have hNeF : decide (BitVec.setWidth 32 cd.toBitVec ≠ 46) = false := by
                      rw [hDot]; decide
                    refine ⟨fun ht => absurd (hNeF.symm.trans ht) (by decide), fun _ => ?_⟩
                    rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq pos (by omega)]
                    have hgp : bs[pos]? = some 0x2e := by
                      rw [List.getElem?_eq_getElem hp0Lt]; exact congrArg some hDot
                    exact hAfterDot (pos + 1) (by omega) (by simpa [hPrevNE, hgp] using hEq)
                  · have hNeT : decide (BitVec.setWidth 32 cd.toBitVec ≠ 46) = true := by
                      rw [decide_eq_true_eq]; intro h
                      exact hDot ((bv8_zext32_eq_iff cd 0x2e).mp h)
                    refine ⟨fun _ => hFailNone ?_,
                      fun hf => absurd (hNeT.symm.trans hf) (by decide)⟩
                    have hgp : bs[pos]? = some cd := List.getElem?_eq_getElem hp0Lt
                    rw [hEq]
                    simp only [Nat.succ_ne_zero, ↓reduceIte, hPrevNE, Bool.false_eq_true, hgp]
                    split
                    · rename_i heq; exact absurd (Option.some.inj heq) hDot
                    · rfl
          simpa using hPartLoop 4 [] 0 m rfl (Nat.zero_le _)
            (by rw [show Eq (([] : List UInt8).At out4Ptr) = emp from bytes_nil out4Ptr,
              show out4Ptr + BitVec.ofNat 64 [].length = out4Ptr by simp]; fperm hmReg)
            hFr (by simp)

#assert_std3 bssl_x509_parse_ipv4_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
