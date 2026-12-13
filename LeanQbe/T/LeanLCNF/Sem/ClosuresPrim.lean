/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Sem.PerceusPrims1
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers

/-!
# Higher-Order Closure Erasure & Primitive Un-erasure (`ClosuresPrim`)

Splitter-free commutation of pure primitives with `eraseCloPVal` (`primP_eraseClo`) and
Tier-H primitive WP un-erasure (`hprim_wp_unerase`) used by `PerceusLet`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib



private theorem primUintP_eraseClo_id {f ty op : String} {w ar : Nat}
    {pvs : List PVal} {pv_res : PVal}
    (hsp : splitDot f = [ty, op]) (huw : uintWidth? ty = some w)
    (hg : UIntOpGroup op ar) (hlen : pvs.length = ar)
    (hsafe : primResSafe f pvs) (hpval : primP f pvs = some pv_res) :
    primResSafe f (pvs.map eraseCloPVal) ∧
    primP f (pvs.map eraseCloPVal) = some (eraseCloPVal pv_res) ∧
    noCloRec pv_res = true := by
  have hprim_u : primUintP w op pvs = some pv_res := by
    have hp := hpval; unfold primP classifyPrim at hp; rw [hsp] at hp
    rcases perceusUintWidth?_cases huw with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals exact hp
  have hclose_id : pvs.map eraseCloPVal = pvs → noCloRec pv_res = true →
      primResSafe f (pvs.map eraseCloPVal) ∧
      primP f (pvs.map eraseCloPVal) = some (eraseCloPVal pv_res) ∧
      noCloRec pv_res = true := fun hm hnc => by
    rw [hm, eraseCloPVal_of_noCloRec hnc]; exact ⟨hsafe, hpval, hnc⟩
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, h12⟩ | ⟨rfl, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩
  · rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen
    cases p1 with
    | nat n => cases hprim_u; exact hclose_id rfl rfl
    | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hprim_u
  · rcases h12 with rfl | rfl
    · rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen
      cases p1 with
      | nat n => cases hprim_u; exact hclose_id rfl rfl
      | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hprim_u
    · rcases pvs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen
      cases p1 with
      | nat n =>
        cases hprim_u
        have hsafe' : primResSafe f [PVal.nat n, eraseCloPVal p2] := by
          rcases perceusUintWidth?_cases huw with
            ⟨hty, _⟩ | ⟨hty, _⟩ | ⟨hty, _⟩ | ⟨hty, _⟩ | ⟨hty, _⟩
          · have hn := splitDot_pair_of_eq hsp hty rfl (lit := "UInt8.ofNatLT") rfl
            subst hn; exact hsafe
          · have hn := splitDot_pair_of_eq hsp hty rfl (lit := "UInt16.ofNatLT") rfl
            subst hn; exact hsafe
          · have hn := splitDot_pair_of_eq hsp hty rfl (lit := "UInt32.ofNatLT") rfl
            subst hn; exact hsafe
          · have hn := splitDot_pair_of_eq hsp hty rfl (lit := "UInt64.ofNatLT") rfl
            subst hn; exact hsafe
          · have hn := splitDot_pair_of_eq hsp hty rfl (lit := "USize.ofNatLT") rfl
            subst hn; exact hsafe
        have hpval' : primP f [PVal.nat n, eraseCloPVal p2] =
            some (PVal.bits w (BitVec.ofNat w n)) := by
          unfold primP classifyPrim; rw [hsp]
          rcases perceusUintWidth?_cases huw with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals rfl
        exact ⟨hsafe', hpval', rfl⟩
      | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hprim_u
  · rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen
    cases p1 with
    | nat n => cases hprim_u; exact hclose_id rfl rfl
    | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hprim_u
  · rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen
    rcases hop with rfl | rfl <;> (
      obtain ⟨av, rfl, rfl⟩ := primUintP_un_bits rfl hprim_u
      exact hclose_id rfl rfl)
  · rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      obtain ⟨av, rfl, rfl⟩ := primUintP_un_bits rfl hprim_u
      exact hclose_id rfl rfl)
  · rcases pvs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen
    obtain ⟨av, bv, rfl, rfl⟩ := primUintP_bin_extract hop hprim_u
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (
      change (match PVal.toBits? w (.bits w av), PVal.toBits? w (.bits w bv) with
        | some a, some b => some _ | _, _ => none) = some pv_res at hprim_u
      rw [toBits?_self, toBits?_self] at hprim_u
      cases hprim_u
      first | exact hclose_id rfl rfl | exact hclose_id rfl (noCloRec_bool _))

public theorem primP_eraseClo {f : String} {ar : Nat} {pvs : List PVal} {pv_res : PVal}
    (hpw : perceusPrimWf f ar = true) (hlen : pvs.length = ar)
    (hsafe : primResSafe f pvs) (hpval : primP f pvs = some pv_res) :
    primResSafe f (pvs.map eraseCloPVal) ∧
    primP f (pvs.map eraseCloPVal) = some (eraseCloPVal pv_res) ∧
    (f ≠ "Array.get!InternalBorrowed" →
      (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
        f == "String.propagateMark") = false →
      noCloRec pv_res = true) := by
  have hclose_id : pvs.map eraseCloPVal = pvs → noCloRec pv_res = true →
      primResSafe f (pvs.map eraseCloPVal) ∧
      primP f (pvs.map eraseCloPVal) = some (eraseCloPVal pv_res) ∧
      (f ≠ "Array.get!InternalBorrowed" →
        (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
          f == "String.propagateMark") = false →
        noCloRec pv_res = true) := fun hm hnc => by
    rw [hm, eraseCloPVal_of_noCloRec hnc]; exact ⟨hsafe, hpval, fun _ _ => hnc⟩
  rcases perceusPrimWf_all_cases hpw with
    ⟨op, info, hsp, hbin, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ty, op, w, hsp, huw, hg⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, h12⟩ | ⟨rfl, rfl⟩
  · rcases pvs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen
    have hp_n : primNatP op [p1, p2] = some pv_res := by
      have h := hpval; unfold primP classifyPrim at h; rw [hsp] at h; exact h
    obtain ⟨a, b, rfl, rfl⟩ := primNatP_bin_nat hp_n
    rcases natBinSlowInfo?_cases hbin with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (
      cases hp_n
      first | exact hclose_id rfl rfl | exact hclose_id rfl (noCloRec_bool _))
  · rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen
    cases p1 with
    | nat a => cases hpval; exact hclose_id rfl rfl
    | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hpval
  · obtain ⟨h1, h2, h3⟩ := primUintP_eraseClo_id hsp huw hg hlen hsafe hpval
    exact ⟨h1, h2, fun _ _ => h3⟩
  · rcases pvs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen
    cases p1 with
    | arr xs =>
      cases hpval
      have hsp : splitDot "Array.size" = ["Array", "size"] := rfl
      refine ⟨by
          unfold primResSafe classifyPrim; rw [hsp]; dsimp only [List.map]
          cases eraseCloPVal p0 <;> trivial,
        ?_, fun _ _ => rfl⟩
      unfold primP classifyPrim; rw [hsp]
      change some (PVal.nat (eraseCloPVals xs).length) = some (PVal.nat xs.length)
      rw [eraseCloPVals_length]
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | barr _ | int _ | clo _ _ _ => cases hpval
  · rcases pvs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen
    cases p1 with
    | arr xs =>
      cases hpval
      have hsp : splitDot "Array.usize" = ["Array", "usize"] := rfl
      refine ⟨by
          unfold primResSafe classifyPrim; rw [hsp]; dsimp only [List.map]
          cases eraseCloPVal p0 <;> trivial,
        ?_, fun _ _ => rfl⟩
      unfold primP classifyPrim; rw [hsp]
      change some (PVal.bits 64 (BitVec.ofNat 64 (eraseCloPVals xs).length)) =
        some (PVal.bits 64 (BitVec.ofNat 64 xs.length))
      rw [eraseCloPVals_length]
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | barr _ | int _ | clo _ _ _ => cases hpval
  · rcases pvs with _ | ⟨p0, _ | ⟨dv, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;> simp at hlen
    cases p2 with
    | arr xs =>
      cases p3 with
      | nat idx =>
        cases hpval
        change idx < 2 ^ 63 ∧ idx < xs.length at hsafe
        have hgd : (eraseCloPVals xs).getD idx (eraseCloPVal dv) =
            eraseCloPVal (xs.getD idx dv) := by
          rw [eraseCloPVals_eq_map]
          simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hsafe.2]
        exact ⟨⟨hsafe.1, by rw [eraseCloPVals_length]; exact hsafe.2⟩,
          by change some ((eraseCloPVals xs).getD idx (eraseCloPVal dv)) = _; rw [hgd],
          fun hne _ => absurd rfl hne⟩
      | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hpval
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | barr _ | int _ | clo _ _ _ => cases hpval
  · rcases pvs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨ys, _ | _⟩⟩⟩⟩ <;> simp at hlen
    cases hpval
    have hsp : splitDot "Array.propagateMark" = ["Array", "propagateMark"] := rfl
    exact ⟨by
        unfold primResSafe classifyPrim; rw [hsp]; dsimp only [List.map]
        cases eraseCloPVal p0 <;> trivial,
      rfl, fun _ hpm => by cases hpm⟩
  · rcases pvs with _ | ⟨p0, _ | _⟩ <;> simp at hlen
    cases p0 with
    | barr bs => cases hpval; exact hclose_id rfl rfl
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | arr _ | int _ | clo _ _ _ => cases hpval
  · rcases pvs with _ | ⟨p0, _ | _⟩ <;> simp at hlen
    cases p0 with
    | barr bs => cases hpval; exact hclose_id rfl rfl
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | arr _ | int _ | clo _ _ _ => cases hpval
  · rcases pvs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen
    cases p0 with
    | barr bs =>
      cases p1 with
      | nat i => cases hpval; exact hclose_id rfl rfl
      | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hpval
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | arr _ | int _ | clo _ _ _ => cases hpval
  · rcases pvs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> simp at hlen
    cases p0 with
    | barr bs =>
      cases p1 with
      | nat i => cases hpval; exact ⟨hsafe, rfl, fun _ _ => rfl⟩
      | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hpval
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | arr _ | int _ | clo _ _ _ => cases hpval
  · rcases pvs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen
    cases hpval
    exact ⟨by dsimp only [List.map]; cases eraseCloPVal p0 <;> trivial, rfl,
      fun _ hpm => by cases hpm⟩
  · rcases pvs with _ | ⟨p0, _ | _⟩ <;> simp at hlen
    cases p0 with
    | str s => cases hpval; exact hclose_id rfl rfl
    | erased | nat _ | bits _ _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hpval
  · rcases pvs with _ | ⟨p0, _ | _⟩ <;> simp at hlen
    cases p0 with
    | str s => cases hpval; exact hclose_id rfl rfl
    | erased | nat _ | bits _ _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hpval
  · rcases pvs with _ | ⟨p0, _ | _⟩ <;> simp at hlen
    cases p0 with
    | str s => cases hpval; exact hclose_id rfl rfl
    | erased | nat _ | bits _ _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hpval
  · rcases pvs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen
    cases hpval
    exact ⟨by dsimp only [List.map]; cases eraseCloPVal p0 <;> trivial, rfl,
      fun _ hpm => by cases hpm⟩
  · rcases pvs with _ | _ <;> simp at hlen
    cases hpval; exact ⟨trivial, rfl, fun _ _ => rfl⟩
  · rcases h12 with rfl | rfl
    · rcases pvs with _ | ⟨v, _ | _⟩ <;> simp at hlen
      change Option.map PVal.nat v.tag? = some pv_res at hpval
      obtain ⟨tag, htg, rfl⟩ := Option.map_eq_some_iff.mp hpval
      refine ⟨?_, ?_, fun _ _ => rfl⟩
      · cases v <;> first | exact hsafe | (cases htg)
      · change Option.map PVal.nat (eraseCloPVal v).tag? = some (.nat tag)
        rw [eraseCloPVal_tag?, htg]; rfl
    · rcases pvs with _ | ⟨p0, _ | ⟨v, _ | _⟩⟩ <;> simp at hlen
      change Option.map PVal.nat v.tag? = some pv_res at hpval
      obtain ⟨tag, htg, rfl⟩ := Option.map_eq_some_iff.mp hpval
      refine ⟨?_, ?_, fun _ _ => rfl⟩
      · cases v <;> first | exact hsafe | (cases htg)
      · change Option.map PVal.nat (eraseCloPVal v).tag? = some (.nat tag)
        rw [eraseCloPVal_tag?, htg]; rfl
  · cases hpval

/-! ## 3. `hprim_wp_unerase` -/

private theorem hNatPrimWp_unerase_fast {rt : BitVec 64} {op : String} {a b : BitVec 64}
    {code resW : Nat} {isBits : Bool} {rw : Word} {K_e K : HPost} {Xh : HXPost} {σ : HState}
    (hbin : natBinSlowInfo? op = some (code, resW, isBits))
    (hfast : natBinFast? op a b = some rw)
    (hK : K_e rw (eraseCloState σ) → K rw σ)
    (hwp : HNatPrimWp rt op [Word.i64 a, Word.i64 b] K_e (fun c _ => Xh c σ) (eraseCloState σ)) :
    HNatPrimWp rt op [Word.i64 a, Word.i64 b] K Xh σ := by
  unfold natBinSlowInfo? at hbin; unfold natBinFast? at hfast; unfold HNatPrimWp at hwp ⊢
  cases ht : parseNatOp? op with
  | none => rw [ht] at hbin; cases hbin
  | some tag =>
    rw [ht] at hbin hfast hwp; dsimp only [Option.bind] at hbin hfast hwp ⊢
    unfold HNatPrimOpWp at hwp ⊢; rw [hbin] at hwp ⊢; dsimp only at hwp ⊢
    rw [show (Word.i64 a).toBV64? = some a from rfl,
        show (Word.i64 b).toBV64? = some b from rfl] at hwp ⊢
    dsimp only at hwp ⊢
    by_cases h0 : (((a &&& b) &&& 1#64) == 0#64) = true
    · rw [ite_eq_left h0] at hfast; cases hfast
    · rw [ite_eq_right h0] at hfast hwp ⊢; rw [hfast] at hwp ⊢; exact hK hwp

private theorem natBinFast?_isSome_of_body {op : String} {a b : BitVec 64}
    (body : Option Word)
    (hpair : ((a &&& b) &&& 1#64 == 0#64) = false)
    (hdef : natBinFast? op a b =
      if ((a &&& b) &&& 1#64 == 0#64) = true then none else body)
    (hb : body.isSome = true) : ∃ rw, natBinFast? op a b = some rw := by
  obtain ⟨rw, hrw⟩ := Option.isSome_iff_exists.mp hb
  exact ⟨rw, by rw [hdef, ite_eq_right (by rw [hpair]; decide), hrw]⟩

private theorem natBinFast?_isSome_of_word {op : String} {a b : BitVec 64} {body : Word}
    (hpair : ((a &&& b) &&& 1#64 == 0#64) = false)
    (hdef : natBinFast? op a b =
      if ((a &&& b) &&& 1#64 == 0#64) = true then none else some body) :
    ∃ rw, natBinFast? op a b = some rw :=
  ⟨body, by rw [hdef, ite_eq_right (by rw [hpair]; decide)]⟩

private theorem hnat_bin_wp_unerase {rt : BitVec 64} {σ : HState}
    {f op : String} {info : Nat × Nat × Bool} {as : List LcArg} {pvs : List PVal}
    {ws : List Word} {pv_res : PVal} {K_e K : HPost} {Xh : HXPost}
    (heq : splitDot f = ["Nat", op]) (hbin : natBinSlowInfo? op = some info)
    (hlen_a : as.length = 2) (hlen_p : pvs.length = as.length) (hlen_w : ws.length = as.length)
    (hsafe : primResSafe f pvs) (hprim_ok : primP f pvs = some pv_res)
    (hsmall_nat_word : ∀ {i : Nat} (_hi : i < as.length) {n : Nat}
      (hip : i < pvs.length) (hiw : i < ws.length), pvs[i]'hip = .nat n → n < 2 ^ 63 →
      ws[i]'hiw = Word.i64 (BitVec.ofNat 64 (2 * n + 1)))
    (hK : ∀ rw, K_e rw (eraseCloState σ) → K rw σ)
    (hwp : HPrim.wp rt f ws K_e (fun c _ => Xh c σ) (eraseCloState σ)) :
    HPrim.wp rt f ws K Xh σ := by
  rcases info with ⟨code, resW, isBits⟩
  rcases as with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> simp at hlen_a
  rcases pvs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen_p
  rcases ws with _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩ <;> simp at hlen_w
  have hwp_n : HNatPrimWp rt op [w1, w2] K_e (fun c _ => Xh c σ) (eraseCloState σ) := by
    unfold HPrim.wp at hwp; rw [heq] at hwp; exact hwp
  suffices HNatPrimWp rt op [w1, w2] K Xh σ by unfold HPrim.wp; rw [heq]; exact this
  have hprim_n : primNatP op [p1, p2] = some pv_res := by
    unfold primP classifyPrim at hprim_ok; rw [heq] at hprim_ok; exact hprim_ok
  have hclose : ∀ {n1 n2 : Nat} (hn1 : n1 < 2 ^ 63) (hn2 : n2 < 2 ^ 63)
      (hp1 : p1 = .nat n1) (hp2 : p2 = .nat n2),
      (∃ rw, natBinFast? op (BitVec.ofNat 64 (2 * n1 + 1)) (BitVec.ofNat 64 (2 * n2 + 1)) =
        some rw) →
      HNatPrimWp rt op [w1, w2] K Xh σ := by
    intro n1 n2 hn1 hn2 hp1 hp2 ⟨rw, hrw⟩
    have hw0 := hsmall_nat_word (i := 0) (by simp) (by simp) (by simp) hp1 hn1
    have hw1 := hsmall_nat_word (i := 1) (by simp) (by simp) (by simp) hp2 hn2
    simp only [List.getElem_cons_zero] at hw0
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw1
    subst hw0; subst hw1
    exact hNatPrimWp_unerase_fast hbin hrw (hK rw) hwp_n
  obtain ⟨n1, n2, rfl, rfl⟩ := primNatP_bin_nat hprim_n
  have hclose_pair : n1 < 2 ^ 63 ∧ n2 < 2 ^ 63 →
      (∃ rw, natBinFast? op (BitVec.ofNat 64 (2 * n1 + 1)) (BitVec.ofNat 64 (2 * n2 + 1)) =
        some rw) →
      HNatPrimWp rt op [w1, w2] K Xh σ := fun ⟨hn1, hn2⟩ hrw =>
    hclose hn1 hn2 rfl rfl hrw
  rcases natBinSlowInfo?_cases hbin with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · have hn : f = "Nat.add" := splitDot_inj heq; subst hn
    change n1 + n2 < 2 ^ 63 at hsafe
    refine hclose_pair ⟨by omega, by omega⟩ ?_
    have hadd := (boxNat_add_eq hsafe).2
    let r := BitVec.ofNat 64 (2 * n1 + 1) - 1#64 + BitVec.ofNat 64 (2 * n2 + 1)
    refine natBinFast?_isSome_of_body
      (if !(r < BitVec.ofNat 64 (2 * n2 + 1)) then some (Word.i64 r) else none)
      (boxNat_pair_and1_ne_zero n1 n2) rfl ?_
    dsimp only [r]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not.mpr hadd, ↓reduceIte,
      Option.isSome_some]
  · have hn : f = "Nat.sub" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.mul" := splitDot_inj heq; subst hn
    change n1 < 2 ^ 63 ∧ n2 < 2 ^ 63 ∧ n1 * n2 < 2 ^ 63 at hsafe
    refine hclose_pair ⟨hsafe.1, hsafe.2.1⟩ ?_
    let x := (BitVec.ofNat 64 (2 * n1 + 1) >>> 1).toNat
    let y := (BitVec.ofNat 64 (2 * n2 + 1) >>> 1).toNat
    refine natBinFast?_isSome_of_body
      (if x * y < 2 ^ 63 then some (Word.i64 (BitVec.ofNat 64 (2 * (x * y) + 1))) else none)
      (boxNat_pair_and1_ne_zero n1 n2) rfl ?_
    dsimp only [x, y]
    simp only [boxNat_rshift1_toNat hsafe.1, boxNat_rshift1_toNat hsafe.2.1,
      hsafe.2.2, ↓reduceIte, Option.isSome_some]
  · have hn : f = "Nat.div" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.mod" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.decEq" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.beq" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.decLt" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.blt" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.decLe" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.ble" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.shiftRight" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.land" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.lor" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.xor" := splitDot_inj heq; subst hn
    exact hclose_pair hsafe (natBinFast?_isSome_of_word (boxNat_pair_and1_ne_zero n1 n2) rfl)
  · have hn : f = "Nat.shiftLeft" := splitDot_inj heq; subst hn
    change n1 < 2 ^ 63 ∧ n2 < 63 ∧ n1 <<< n2 < 2 ^ 63 at hsafe
    refine hclose_pair ⟨hsafe.1, by omega⟩ ?_
    let x := (BitVec.ofNat 64 (2 * n1 + 1) >>> 1).toNat
    let y := (BitVec.ofNat 64 (2 * n2 + 1) >>> 1).toNat
    refine natBinFast?_isSome_of_body
      (if y < 63 && x <<< y < 2 ^ 63 then
        some (Word.i64 (BitVec.ofNat 64 (2 * (x <<< y) + 1))) else none)
      (boxNat_pair_and1_ne_zero n1 n2) rfl ?_
    dsimp only [x, y]
    simp only [boxNat_rshift1_toNat hsafe.1, boxNat_rshift1_toNat (by omega : n2 < 2 ^ 63),
      hsafe.2.1, hsafe.2.2, decide_true, Bool.and_self, ↓reduceIte, Option.isSome_some]

private theorem huint_wp_unerase {ct : CloTab} {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    {f ty op : String} {w : Nat} {as : List LcArg} {pvs : List PVal} {ws : List Word}
    {pv_res : PVal} {K_e K : HPost} (hrc : RcInvWith ct rt rf σ) (heq : splitDot f = [ty, op])
    (huw : uintWidth? ty = some w) (hg : UIntOpGroup op as.length)
    (hpaw : perceusPrimArgsWf rf.ctx f as = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws)
    (hsafe : primResSafe f pvs) (hprim_u : primUintP w op pvs = some pv_res)
    (hsmall_nat_word : ∀ {i : Nat} (_hi : i < as.length) {n : Nat}
      (hip : i < pvs.length) (hiw : i < ws.length), pvs[i]'hip = .nat n → n < 2 ^ 63 →
      ws[i]'hiw = Word.i64 (BitVec.ofNat 64 (2 * n + 1)))
    (hK : ∀ rw, K_e rw (eraseCloState σ) → K rw σ)
    (huwp_in : HUintPrimWp rt w op ws K_e (eraseCloState σ)) :
    HUintPrimWp rt w op ws K σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hlen_p : pvs.length = as.length := evalArgs_len_eq hpvs
  have hlen_w : ws.length = as.length := evalArgsOwn_len_eq hws
  unfold HUintPrimWp at huwp_in ⊢
  cases hup : uintPure? w op ws with
  | some r => rw [hup] at huwp_in; exact hK r huwp_in
  | none =>
    rw [hup] at huwp_in; dsimp only at huwp_in ⊢
    have h_of_false : ∀ {n1 : Nat}, n1 < 2 ^ 63 →
        HUintOfNatWp rt w (Word.i64 (BitVec.ofNat 64 (2 * n1 + 1))) false K_e (eraseCloState σ) →
        HUintOfNatWp rt w (Word.i64 (BitVec.ofNat 64 (2 * n1 + 1))) false K σ := by
      intro n1 _ hof_in
      have hodd : ((BitVec.ofNat 64 (2 * n1 + 1) &&& 1#64) != 0#64) = true := by
        rw [boxNat_and1_eq_one]; decide
      unfold HUintOfNatWp at hof_in ⊢
      change (if ((BitVec.ofNat 64 (2 * n1 + 1) &&& 1#64) != 0#64) = true then
          K_e ⟨.bits w, (BitVec.ofNat 64 (2 * n1 + 1) >>> 1).setWidth w⟩ (eraseCloState σ)
        else HNatBitsSlowWp rt 13 (BitVec.ofNat 64 (2 * n1 + 1)) (BitVec.ofNat 64 w) w
          K_e (eraseCloState σ)) at hof_in
      change (if ((BitVec.ofNat 64 (2 * n1 + 1) &&& 1#64) != 0#64) = true then
          K ⟨.bits w, (BitVec.ofNat 64 (2 * n1 + 1) >>> 1).setWidth w⟩ σ
        else HNatBitsSlowWp rt 13 (BitVec.ofNat 64 (2 * n1 + 1)) (BitVec.ofNat 64 w) w K σ)
      rw [ite_eq_left hodd] at hof_in ⊢; exact hK _ hof_in
    rcases hg with ⟨rfl, hlen⟩ | ⟨rfl, h12⟩ | ⟨rfl, hlen⟩ |
      ⟨hop, hlen⟩ | ⟨hop, hlen⟩ | ⟨hop, hlen⟩
    · rcases as with _ | ⟨a1, _ | _⟩ <;> simp at hlen
      rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen_p
      rcases ws with _ | ⟨wa, _ | _⟩ <;> simp at hlen_w
      cases p1 with
      | nat n1 =>
        have hnlt := primResSafe_uint_nat heq huw (Or.inl rfl) (Or.inl rfl) hsafe
        have hw0 := hsmall_nat_word (i := 0) (by simp) (by simp) (by simp) rfl hnlt
        simp only [List.getElem_cons_zero] at hw0; subst hw0
        exact h_of_false hnlt huwp_in
      | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
        cases hprim_u
    · rcases h12 with hlen | hlen
      · rcases as with _ | ⟨a1, _ | _⟩ <;> simp at hlen
        rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen_p
        rcases ws with _ | ⟨wa, _ | _⟩ <;> simp at hlen_w
        cases p1 with
        | nat n1 =>
          have hnlt := primResSafe_uint_nat heq huw (Or.inr (Or.inl rfl)) (Or.inl rfl) hsafe
          have hw0 := hsmall_nat_word (i := 0) (by simp) (by simp) (by simp) rfl hnlt
          simp only [List.getElem_cons_zero] at hw0; subst hw0
          exact h_of_false hnlt huwp_in
        | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
          cases hprim_u
      · rcases as with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> simp at hlen
        rcases pvs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen_p
        rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> simp at hlen_w
        cases p1 with
        | nat n1 =>
          have hnlt :=
            primResSafe_uint_nat heq huw (Or.inr (Or.inl rfl)) (Or.inr ⟨p2, rfl, rfl⟩) hsafe
          have hw0 := hsmall_nat_word (i := 0) (by simp) (by simp) (by simp) rfl hnlt
          simp only [List.getElem_cons_zero] at hw0; subst hw0
          exact h_of_false hnlt huwp_in
        | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
          cases hprim_u
    · rcases as with _ | ⟨a1, _ | _⟩ <;> simp at hlen
      rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen_p
      rcases ws with _ | ⟨wa, _ | _⟩ <;> simp at hlen_w
      cases p1 with
      | nat n1 =>
        have hnlt := primResSafe_uint_nat heq huw (Or.inr (Or.inr rfl)) (Or.inl rfl) hsafe
        have hw0 := hsmall_nat_word (i := 0) (by simp) (by simp) (by simp) rfl hnlt
        simp only [List.getElem_cons_zero] at hw0; subst hw0
        have hodd_ne : (BitVec.ofNat 64 (2 * n1 + 1) &&& 1#64) ≠ 0#64 := by
          rw [boxNat_and1_eq_one]; decide
        have hodd : ((BitVec.ofNat 64 (2 * n1 + 1) &&& 1#64) != 0#64) = true :=
          bne_iff_ne.mpr hodd_ne
        unfold HUintOfNatWp at huwp_in ⊢
        change (if ((BitVec.ofNat 64 (2 * n1 + 1) &&& 1#64) != 0#64) = true then
            HDecN (BitVec.ofNat 64 (2 * n1 + 1)) .tobject true 1
              (K_e ⟨.bits w, (BitVec.ofNat 64 (2 * n1 + 1) >>> 1).setWidth w⟩) (eraseCloState σ)
          else HNatBitsSlowWp rt 13 (BitVec.ofNat 64 (2 * n1 + 1)) (BitVec.ofNat 64 w) w
            (fun r σ' => HDecN (BitVec.ofNat 64 (2 * n1 + 1)) .tobject true 1 (K_e r) σ')
            (eraseCloState σ)) at huwp_in
        change (if ((BitVec.ofNat 64 (2 * n1 + 1) &&& 1#64) != 0#64) = true then
            HDecN (BitVec.ofNat 64 (2 * n1 + 1)) .tobject true 1
              (K ⟨.bits w, (BitVec.ofNat 64 (2 * n1 + 1) >>> 1).setWidth w⟩) σ
          else HNatBitsSlowWp rt 13 (BitVec.ofNat 64 (2 * n1 + 1)) (BitVec.ofNat 64 w) w
            (fun r σ' => HDecN (BitVec.ofNat 64 (2 * n1 + 1)) .tobject true 1 (K r) σ') σ)
        rw [ite_eq_left hodd] at huwp_in ⊢
        have hk_e : K_e ⟨.bits w, (BitVec.ofNat 64 (2 * n1 + 1) >>> 1).setWidth w⟩
            (eraseCloState σ) :=
          huwp_in.2 (eraseCloState σ) (by simp [HDec1Rel, LcTy.needsRc, hodd_ne])
        exact HDecN_one_odd hodd_ne (hK _ hk_e)
      | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
        cases hprim_u
    · rcases as with _ | ⟨a1, _ | _⟩ <;> simp at hlen
      rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen_p
      rcases ws with _ | ⟨wa, _ | _⟩ <;> simp at hlen_w
      have hto_step : ∀ (hop' : op = "toNat" ∨ op = "toBitVec"),
          (match wa.toBits? w with
          | none => False
          | some av =>
            if (decide (w < 64) || ((av.setWidth 64 >>> 63) == 0#64)) = true then
              K_e (Word.i64 ((av.setWidth 64 <<< 1) ||| 1#64)) (eraseCloState σ)
            else
              HNatBitsSlowWp rt 14 (av.setWidth 64) 0#64 64 K_e (eraseCloState σ)) →
          (match wa.toBits? w with
          | none => False
          | some av =>
            if (decide (w < 64) || ((av.setWidth 64 >>> 63) == 0#64)) = true then
              K (Word.i64 ((av.setWidth 64 <<< 1) ||| 1#64)) σ
            else
              HNatBitsSlowWp rt 14 (av.setWidth 64) 0#64 64 K σ) := by
        intro hop' hin
        cases hwb : wa.toBits? w with
        | none => rw [hwb] at hin; exact False.elim hin
        | some av =>
          rw [hwb] at hin; dsimp only at hin ⊢
          obtain ⟨av_p, hp1_eq, _⟩ :
              ∃ av_p : BitVec w, p1 = .bits w av_p ∧ pv_res = .nat av_p.toNat := by
            rcases hop' with rfl | rfl
            · exact primUintP_un_bits rfl hprim_u
            · exact primUintP_un_bits rfl hprim_u
          subst hp1_eq
          obtain ⟨_, _, hep0, hew0⟩ := evalArgs_getElem_pair hpvs hws (i := 0) (by simp)
          simp only [List.getElem_cons_zero] at hep0 hew0
          have hav_eq : av_p = av := by
            rcases hlive a1 List.mem_cons_self with rfl | ⟨z, vz, rfl, hgz, hlz⟩
            · cases hep0
            · obtain ⟨pv0, w0, hP0, hH0, hvr0, _⟩ :=
                (varInvWith_iff.mp (hrc_iff.2.2.2.1 vz (RcCtx.get?_mem hgz).1)) hlz
              rw [(RcCtx.get?_mem hgz).2] at hP0 hH0
              change rf.envP z = some (.bits w av_p) at hep0; rw [hP0] at hep0; cases hep0
              change (rf.envH z).map Prod.snd = some wa at hew0; rw [hH0] at hew0; cases hew0
              have hsc_z : vz.ty.isScalar = true := by
                have ha := hpaw; unfold perceusPrimArgsWf at ha; rw [heq] at ha
                dsimp only at ha; rw [huw] at ha; dsimp only at ha
                have hnot_of : (op == "ofNat" || op == "ofNatLT" || op == "ofBitVec") = false := by
                  rcases hop' with rfl | rfl <;> rfl
                rw [ite_eq_right (by rw [hnot_of]; decide)] at ha
                rw [hgz] at ha; exact (Bool.and_eq_true _ _ |>.mp ha).1
              have hvr := valRepWith_iff.mp hvr0
              rw [ite_eq_left hsc_z] at hvr
              rcases hvr with ⟨bv', heq_t, hwa_e⟩ | ⟨_, hc, _⟩ | ⟨hc, _⟩
              · cases heq_t; rw [hwa_e] at hwb
                rw [show Word.toBits? _ ⟨Ty.bits _, bv'⟩ = some bv' from dite_eq_left rfl] at hwb
                cases hwb; rfl
              · cases hc
              · cases hc
          subst av_p
          have hbound := primResSafe_uint_to heq huw hop' hsafe
          have hfast : (decide (w < 64) || ((av.setWidth 64 >>> 63) == 0#64)) = true := by
            rcases hbound with hlt | hlt63
            · simp [hlt]
            · apply Bool.or_eq_true _ _ |>.mpr; right
              apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
              have hle := uintWidth?_le64 huw
              have hltW := Nat.lt_of_lt_of_le av.isLt (Nat.pow_le_pow_right (by decide) hle)
              rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hltW,
                Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt63]
              rfl
          rw [ite_eq_left hfast] at hin ⊢
          exact hK _ hin
      rcases hop with rfl | rfl
      · exact hto_step (Or.inl rfl) huwp_in
      · exact hto_step (Or.inr rfl) huwp_in
    · rcases as with _ | ⟨a1, _ | _⟩ <;> simp at hlen
      rcases ws with _ | ⟨wa, _ | _⟩ <;> simp at hlen_w
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact False.elim huwp_in
    · rcases as with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> simp at hlen
      rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> simp at hlen_w
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact False.elim huwp_in

private theorem hro_nonarr_1 {σ : HState} {C : LcnfObj → Prop}
    {val : LcnfObj → Word} {K_e K : HPost} {w0 : Word}
    (hne : ∀ o, C o → o.tag ≠ arrayTag)
    (hK : ∀ rw, K_e rw (eraseCloState σ) → K rw σ)
    (hwp : match w0.toBV64? with
      | some a => ∃ o ∈ (eraseCloState σ).objs, o.addr = a ∧ C o ∧ K_e (val o) (eraseCloState σ)
      | none => False) :
    match w0.toBV64? with
    | some a => ∃ o ∈ σ.objs, o.addr = a ∧ C o ∧ K (val o) σ
    | none => False := by
  cases hw : w0.toBV64? with
  | none => rw [hw] at hwp; exact False.elim hwp
  | some a =>
    rw [hw] at hwp; rcases hwp with ⟨o, hm, ha, hc, hk⟩
    exact ⟨o, eraseCloObj_mem_of_tag_ne_array hm (hne o hc), ha, hc, hK _ hk⟩

private theorem hro_nonarr_2 {σ : HState} {C : LcnfObj → Prop}
    {val : LcnfObj → BitVec 64 → Word} {K_e K : HPost} {w0 w1 : Word}
    (hne : ∀ o, C o → o.tag ≠ arrayTag)
    (hK : ∀ rw, K_e rw (eraseCloState σ) → K rw σ)
    (hwp : match w0.toBV64?, w1.toBV64? with
      | some a, some b =>
        ∃ o ∈ (eraseCloState σ).objs, o.addr = a ∧ C o ∧ K_e (val o b) (eraseCloState σ)
      | _, _ => False) :
    match w0.toBV64?, w1.toBV64? with
    | some a, some b => ∃ o ∈ σ.objs, o.addr = a ∧ C o ∧ K (val o b) σ
    | _, _ => False := by
  cases h1 : w0.toBV64? <;> cases h2 : w1.toBV64? <;>
    try (rw [h1, h2] at hwp; exact False.elim hwp)
  rw [h1, h2] at hwp; rcases hwp with ⟨o, hm, ha, hc, hk⟩
  exact ⟨o, eraseCloObj_mem_of_tag_ne_array hm (hne o hc), ha, hc, hK _ hk⟩

public theorem hprim_wp_unerase {ct : CloTab} {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    {f : String} {as : List LcArg} {pvs : List PVal} {ws : List Word} {pv_res : PVal}
    {K_e K : HPost} {Xh : HXPost} (hrc : RcInvWith ct rt rf σ)
    (hpw : perceusPrimWf f as.length = true) (hpaw : perceusPrimArgsWf rf.ctx f as = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws)
    (hsafe : primResSafe f pvs)
    (hprim_ok : primP f pvs = some pv_res)
    (hK : ∀ rw, K_e rw (eraseCloState σ) → K rw σ)
    (hwp : HPrim.wp rt f ws K_e (fun c _ => Xh c σ) (eraseCloState σ)) :
    HPrim.wp rt f ws K Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hrc_e := rcInv_erased_of_rcInvWith hrc
  have hlen_p : pvs.length = as.length := evalArgs_len_eq hpvs
  have hlen_w : ws.length = as.length := evalArgsOwn_len_eq hws
  have hsmall_nat_word : ∀ {i : Nat} (hi : i < as.length) {n : Nat}
      (hip : i < pvs.length) (hiw : i < ws.length),
      pvs[i]'hip = .nat n → n < 2 ^ 63 →
      ws[i]'hiw = Word.i64 (BitVec.ofNat 64 (2 * n + 1)) := by
    intro i hi n hip hiw hpn hnlt
    obtain ⟨hip', hiw', hep, hew⟩ := evalArgs_getElem_pair hpvs hws hi
    rw [hpn] at hep
    rcases hlive (as[i]'hi) (List.getElem_mem hi) with ha_er | ⟨z, vz, ha_eq, hgz, hlz⟩
    · rw [ha_er] at hep; simp [PValEnv.evalArg] at hep
    · rw [ha_eq] at hep hew
      obtain ⟨pv0, w0, hP0, hH0, hvr0, _⟩ :=
        (varInvWith_iff.mp (hrc_iff.2.2.2.1 vz (RcCtx.get?_mem hgz).1)) hlz
      rw [(RcCtx.get?_mem hgz).2] at hP0 hH0
      simp only [PValEnv.evalArg] at hep; rw [hep] at hP0; cases hP0
      simp only [HValEnv.evalArgOwn, hH0, Option.map_some, Option.some.injEq] at hew; rw [← hew]
      have hvr := valRepWith_iff.mp hvr0
      by_cases hsc : vz.ty.isScalar = true
      · simp only [hsc, ↓reduceIte, ScalarRep] at hvr
        rcases hvr with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hvr
        rcases hvr with ⟨bv, rfl, hobj, _⟩
        dsimp only [ObjRepWith] at hobj; rw [(natRep_small hnlt).mp hobj]
  have harr_in_orig : ∀ {i : Nat} (hi : i < as.length) (hip : i < pvs.length)
      (hiw : i < ws.length) {xs : List PVal} {arr : BitVec 64} {arrObj : LcnfObj},
      pvs[i]'hip = .arr xs → (ws[i]'hiw).toBV64? = some arr →
      arrObj ∈ (eraseCloState σ).objs → arrObj.addr = arr → arrObj ∈ σ.objs := by
    intro i hi hip hiw xs arr arrObj hpa hwa hm_e haddr
    obtain ⟨_, _, hep, hew⟩ := evalArgs_getElem_pair hpvs hws hi
    rw [hpa] at hep
    have hns_i : argsNonScalar rf.ctx [as[i]'hi] = true := by
      simp only [argsNonScalar, List.all_cons, List.all_nil, Bool.and_true]
      rcases hlive (as[i]'hi) (List.getElem_mem hi) with heq_e | ⟨z, vz, heq_v, hgz, hlz⟩
      · simp [heq_e]
      · simp only [heq_v, hgz]
        rw [heq_v] at hep
        obtain ⟨_, _, hP0, _, hvr0, _⟩ :=
          (varInvWith_iff.mp (hrc_iff.2.2.2.1 vz (RcCtx.get?_mem hgz).1)) hlz
        rw [(RcCtx.get?_mem hgz).2] at hP0
        simp only [PValEnv.evalArg] at hep; rw [hep] at hP0; cases hP0
        have hvr := valRepWith_iff.mp hvr0
        cases hs : vz.ty.isScalar
        · rfl
        · simp only [hs, ↓reduceIte, ScalarRep] at hvr
          rcases hvr with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    obtain ⟨bv, hwbv, hobj⟩ :=
      evalArg_nonSc_objRepWith hrc (hlive _ (List.getElem_mem hi)) hns_i hep hew
    rw [hwbv] at hwa; injection hwa with hbv_eq; subst hbv_eq
    have hev : (bv &&& 1#64) = 0#64 :=
      haddr ▸ obj_addr_and1_zero (hrc_e.1.1.2.1 arrObj hm_e)
    exact obj_in_orig_of_erased_addr hrc hobj hev (fun _ _ _ h => by cases h) hm_e haddr
  rcases perceusPrimWf_all_cases hpw with
    ⟨op, info, hsp, hbin, hlen⟩ | ⟨rfl, hlen⟩ | ⟨ty, op, w, hsp, huw, hg⟩ |
    ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ |
    ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ |
    ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ |
    ⟨rfl, hlen⟩ | ⟨rfl, h12⟩ | ⟨rfl, _⟩
  · exact hnat_bin_wp_unerase hsp hbin hlen hlen_p hlen_w hsafe hprim_ok hsmall_nat_word hK hwp
  · rcases as with _ | ⟨a1, _ | _⟩ <;> simp at hlen
    rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen_p
    rcases ws with _ | ⟨w1, _ | _⟩ <;> simp at hlen_w
    cases p1 with
    | nat n1 =>
      change n1 < 2 ^ 63 at hsafe
      have hw0 := hsmall_nat_word (i := 0) (by simp) (by simp) (by simp) rfl hsafe
      simp only [List.getElem_cons_zero] at hw0; subst hw0
      have hodd : ((BitVec.ofNat 64 (2 * n1 + 1) &&& 1#64) != 0#64) = true := by
        rw [boxNat_and1_eq_one]; decide
      have hsp : splitDot "Nat.pred" = ["Nat", "pred"] := rfl
      unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
      change (if ((BitVec.ofNat 64 (2 * n1 + 1) &&& 1#64) != 0#64) = true then
          K_e (Word.i64 (if BitVec.ofNat 64 (2 * n1 + 1) = 1#64 then 1#64
            else BitVec.ofNat 64 (2 * n1 + 1) - 2#64)) (eraseCloState σ)
        else HNatArithSlowWp rt 17 (BitVec.ofNat 64 (2 * n1 + 1)) 1#64 64
          K_e (eraseCloState σ)) at hwp
      change (if ((BitVec.ofNat 64 (2 * n1 + 1) &&& 1#64) != 0#64) = true then
          K (Word.i64 (if BitVec.ofNat 64 (2 * n1 + 1) = 1#64 then 1#64
            else BitVec.ofNat 64 (2 * n1 + 1) - 2#64)) σ
        else HNatArithSlowWp rt 17 (BitVec.ofNat 64 (2 * n1 + 1)) 1#64 64 K σ)
      rw [ite_eq_left hodd] at hwp ⊢; exact hK _ hwp
    | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases hprim_ok
  · have hne_repr : (op == "repr") = false := by
      rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rfl
      · rfl
      · rfl
      · rcases h with rfl | rfl <;> rfl
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hprim_u : primUintP w op pvs = some pv_res := by
      unfold primP classifyPrim at hprim_ok; rw [hsp] at hprim_ok
      rcases perceusUintWidth?_cases huw with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals exact hprim_ok
    have huwp_in : HUintPrimWp rt w op ws K_e (eraseCloState σ) := by
      unfold HPrim.wp at hwp; rw [hsp] at hwp
      rcases perceusUintWidth?_cases huw with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        change (if (op == "repr") = true then _ else HUintPrimWp rt _ op ws K_e (eraseCloState σ))
          at hwp
        rw [ite_eq_right (by rw [hne_repr]; decide)] at hwp
        exact hwp
    suffices huwp_out : HUintPrimWp rt w op ws K σ by
      unfold HPrim.wp; rw [hsp]
      rcases perceusUintWidth?_cases huw with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        change (if (op == "repr") = true then _ else HUintPrimWp rt _ op ws K σ)
        rw [ite_eq_right (by rw [hne_repr]; decide)]
        exact huwp_out
    exact huint_wp_unerase hrc hsp huw hg hpaw hlive hpvs hws hsafe hprim_u
      hsmall_nat_word hK huwp_in
  · rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
    rcases pvs with _ | ⟨p0, _ | ⟨pa, _ | _⟩⟩ <;> simp at hlen_p
    rcases ws with _ | ⟨w0, _ | ⟨wa, _ | _⟩⟩ <;> simp at hlen_w
    have hsp : splitDot "Array.size" = ["Array", "size"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    cases pa with
    | arr xs =>
      rcases hwp with hwp | hwp_ext
      · left
        change (match wa.toBV64? with
          | some arr => ∃ arrObj ∈ (eraseCloState σ).objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
              K_e (Word.i64 ((BitVec.ofNat 64 arrObj.fields.length <<< 1) ||| 1#64))
                (eraseCloState σ)
          | none => False) at hwp
        change (match wa.toBV64? with
          | some arr => ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
              K (Word.i64 ((BitVec.ofNat 64 arrObj.fields.length <<< 1) ||| 1#64)) σ
          | none => False)
        cases hwa : wa.toBV64? with
        | none => rw [hwa] at hwp; exact False.elim hwp
        | some arr =>
          rw [hwa] at hwp
          rcases hwp with ⟨arrObj, hm_e, haddr, hcanon, hk_e⟩
          exact ⟨arrObj, harr_in_orig (i := 1) (by simp) (by simp) (by simp) rfl hwa hm_e haddr,
            haddr, hcanon, hK _ hk_e⟩
      · exact False.elim hwp_ext
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | barr _ | int _ | clo _ _ _ => cases hprim_ok
  · rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
    rcases pvs with _ | ⟨p0, _ | ⟨pa, _ | _⟩⟩ <;> simp at hlen_p
    rcases ws with _ | ⟨w0, _ | ⟨wa, _ | _⟩⟩ <;> simp at hlen_w
    have hsp : splitDot "Array.usize" = ["Array", "usize"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    cases pa with
    | arr xs =>
      rcases hwp with hwp | hwp_ext
      · left
        change (match wa.toBV64? with
          | some arr => ∃ arrObj ∈ (eraseCloState σ).objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
              K_e (Word.i64 (BitVec.ofNat 64 arrObj.fields.length)) (eraseCloState σ)
          | none => False) at hwp
        change (match wa.toBV64? with
          | some arr => ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
              K (Word.i64 (BitVec.ofNat 64 arrObj.fields.length)) σ
          | none => False)
        cases hwa : wa.toBV64? with
        | none => rw [hwa] at hwp; exact False.elim hwp
        | some arr =>
          rw [hwa] at hwp
          rcases hwp with ⟨arrObj, hm_e, haddr, hcanon, hk_e⟩
          exact ⟨arrObj, harr_in_orig (i := 1) (by simp) (by simp) (by simp) rfl hwa hm_e haddr,
            haddr, hcanon, hK _ hk_e⟩
      · exact False.elim hwp_ext
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | barr _ | int _ | clo _ _ _ => cases hprim_ok
  · rcases as with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp at hlen
    rcases pvs with _ | ⟨_, _ | ⟨_, _ | ⟨pa, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp at hlen_p
    rcases ws with _ | ⟨_, _ | ⟨wdv, _ | ⟨wa, _ | ⟨wi, _ | _⟩⟩⟩⟩ <;> simp at hlen_w
    have hsp : splitDot "Array.get!InternalBorrowed" = ["Array", "get!InternalBorrowed"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    cases pa with
    | arr xs =>
      rcases hwp with hwp | hwp_ext
      · left
        change (match wdv.toBV64?, wa.toBV64?, wi.toBV64? with
          | some dv, some arr, some idx =>
            ∃ arrObj ∈ (eraseCloState σ).objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
              (∀ o ∈ (eraseCloState σ).objs, o.Wf) ∧
              let ret :=
                if (idx &&& 1#64) ≠ 0#64 then
                  if h : (idx >>> 1).toNat < arrObj.fields.length then
                    arrObj.fields[(idx >>> 1).toNat]'h
                  else dv
                else dv
              K_e (Word.i64 ret) (eraseCloState σ)
          | _, _, _ => False) at hwp
        change (match wdv.toBV64?, wa.toBV64?, wi.toBV64? with
          | some dv, some arr, some idx =>
            ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
              (∀ o ∈ σ.objs, o.Wf) ∧
              let ret :=
                if (idx &&& 1#64) ≠ 0#64 then
                  if h : (idx >>> 1).toNat < arrObj.fields.length then
                    arrObj.fields[(idx >>> 1).toNat]'h
                  else dv
                else dv
              K (Word.i64 ret) σ
          | _, _, _ => False)
        cases h1 : wdv.toBV64? <;> cases h2 : wa.toBV64? <;> cases h3 : wi.toBV64? <;>
          try (rw [h1, h2, h3] at hwp; exact False.elim hwp)
        rw [h1, h2, h3] at hwp
        rcases hwp with ⟨arrObj, hm_e, haddr, hcanon, _, hk_e⟩
        exact ⟨arrObj, harr_in_orig (i := 2) (by simp) (by simp) (by simp) rfl h2 hm_e haddr,
          haddr, hcanon, hrc_iff.1.1.2.1, hK _ hk_e⟩
      · exact False.elim hwp_ext
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | barr _ | int _ | clo _ _ _ => cases hprim_ok
  · rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨ys, _ | _⟩⟩⟩⟩ <;> simp [hlen] at hlen_w
    have hsp : splitDot "Array.propagateMark" = ["Array", "propagateMark"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    rcases hwp with hwp | hwp_ext
    · left; exact ⟨hwp.1, hK _ hwp.2⟩
    · exact False.elim hwp_ext
  · rcases ws with _ | ⟨wba, _ | _⟩ <;> simp [hlen] at hlen_w
    have hsp : splitDot "ByteArray.size" = ["ByteArray", "size"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    rcases hwp with hwp | hwp_ext
    · exact Or.inl (hro_nonarr_1 (C := BaCanon) (fun _ hc => by rw [hc.2.2.2.2.2.1]; decide) hK hwp)
    · exact False.elim hwp_ext
  · rcases ws with _ | ⟨wba, _ | _⟩ <;> simp [hlen] at hlen_w
    have hsp : splitDot "ByteArray.usize" = ["ByteArray", "usize"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    rcases hwp with hwp | hwp_ext
    · exact Or.inl (hro_nonarr_1 (C := BaCanon) (fun _ hc => by rw [hc.2.2.2.2.2.1]; decide) hK hwp)
    · exact False.elim hwp_ext
  · rcases ws with _ | ⟨wba, _ | ⟨wi, _ | _⟩⟩ <;> simp [hlen] at hlen_w
    have hsp : splitDot "ByteArray.get!" = ["ByteArray", "get!"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    rcases hwp with hwp | hwp_ext
    · exact Or.inl (hro_nonarr_2 (C := BaCanon) (fun _ hc => by rw [hc.2.2.2.2.2.1]; decide) hK hwp)
    · exact False.elim hwp_ext
  · rcases ws with _ | ⟨wba, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> simp [hlen] at hlen_w
    have hsp : splitDot "ByteArray.get" = ["ByteArray", "get"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    rcases hwp with hwp | hwp_ext
    · exact Or.inl (hro_nonarr_2 (C := BaCanon) (fun _ hc => by rw [hc.2.2.2.2.2.1]; decide) hK hwp)
    · exact False.elim hwp_ext
  · rcases ws with _ | ⟨_, _ | ⟨b, _ | _⟩⟩ <;> simp [hlen] at hlen_w
    have hsp : splitDot "ByteArray.propagateMark" = ["ByteArray", "propagateMark"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    rcases hwp with hwp | hwp_ext
    · left; exact ⟨hwp.1, hK _ hwp.2⟩
    · exact False.elim hwp_ext
  · rcases ws with _ | ⟨ws0, _ | _⟩ <;> simp [hlen] at hlen_w
    have hsp : splitDot "String.length" = ["String", "length"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    rcases hwp with hwp | hwp_ext
    · exact Or.inl (hro_nonarr_1 (C := StrCanon)
        (fun _ hc => by rw [hc.2.2.2.2.2.1]; decide) hK hwp)
    · exact False.elim hwp_ext
  · rcases ws with _ | ⟨ws0, _ | _⟩ <;> simp [hlen] at hlen_w
    have hsp : splitDot "String.Internal.length" = ["String", "Internal", "length"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    rcases hwp with hwp | hwp_ext
    · exact Or.inl (hro_nonarr_1 (C := StrCanon)
        (fun _ hc => by rw [hc.2.2.2.2.2.1]; decide) hK hwp)
    · exact False.elim hwp_ext
  · rcases ws with _ | ⟨ws0, _ | _⟩ <;> simp [hlen] at hlen_w
    have hsp : splitDot "String.utf8ByteSize" = ["String", "utf8ByteSize"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    rcases hwp with hwp | hwp_ext
    · exact Or.inl (hro_nonarr_1 (C := StrCanon)
        (fun _ hc => by rw [hc.2.2.2.2.2.1]; decide) hK hwp)
    · exact False.elim hwp_ext
  · rcases ws with _ | ⟨_, _ | ⟨b, _ | _⟩⟩ <;> simp [hlen] at hlen_w
    have hsp : splitDot "String.propagateMark" = ["String", "propagateMark"] := rfl
    unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
    rcases hwp with hwp | hwp_ext
    · left; exact ⟨hwp.1, hK _ hwp.2⟩
    · exact False.elim hwp_ext
  · exact hK _ hwp
  · have htag_obj : ∀ {a_t : LcArg} {pv_t : PVal} {w_t : Word},
        a_t ∈ as → rf.envP.evalArg a_t = some pv_t → rf.envH.evalArgOwn a_t = some w_t →
        pv_t.tag?.isSome = true →
        ∀ {x : BitVec 64}, w_t.toBV64? = some x → ¬(x &&& 1#64) ≠ 0#64 →
        ∀ {o_e : LcnfObj}, o_e ∈ (eraseCloState σ).objs → o_e.addr = x →
        o_e ∈ σ.objs ∧ o_e.Wf := by
      intro a_t pv_t w_t hmem hep_t hew_t hts x hwx hnot_odd o_e hm_e hoa
      have hev : (x &&& 1#64) = 0#64 := Classical.not_not.mp hnot_odd
      have hans_all : argsNonScalar rf.ctx as = true := hpaw
      have hans_t := List.all_eq_true.mp hans_all a_t hmem
      obtain ⟨bv, hwbv, hobj⟩ :=
        evalArg_nonSc_objRepWith hrc (hlive a_t hmem) (by simp [argsNonScalar, hans_t])
          hep_t hew_t
      rw [hwbv] at hwx; injection hwx with hbv_x; subst hbv_x
      have ho := obj_in_orig_of_erased_addr hrc hobj hev
        (fun _ _ _ h => by subst h; cases hts) hm_e hoa
      exact ⟨ho, hrc_iff.1.1.2.1 o_e ho⟩
    have htag_step : ∀ {a_t : LcArg} {p1 : PVal} {w1 : Word},
        a_t ∈ as → rf.envP.evalArg a_t = some p1 → rf.envH.evalArgOwn a_t = some w1 →
        Option.map PVal.nat p1.tag? = some pv_res →
        (match w1.toBV64? with
          | some x =>
            if x &&& 1#64 ≠ 0#64 then K_e (Word.i64 x) (eraseCloState σ)
            else ∃ o ∈ (eraseCloState σ).objs, o.addr = x ∧ o.Wf ∧
              K_e (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) (eraseCloState σ)
          | none => False) →
        (match w1.toBV64? with
          | some x =>
            if x &&& 1#64 ≠ 0#64 then K (Word.i64 x) σ
            else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
              K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
          | none => False) := by
      intro a_t p1 w1 ha_mem hep1 hew1 hp_ok hwp_in
      obtain ⟨tg, htg, _⟩ := Option.map_eq_some_iff.mp hp_ok
      cases hw1 : w1.toBV64? with
      | none => rw [hw1] at hwp_in; exact False.elim hwp_in
      | some x =>
        rw [hw1] at hwp_in; dsimp only at hwp_in ⊢
        by_cases hodd : (x &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hodd] at hwp_in ⊢; exact hK _ hwp_in
        · rw [ite_eq_right hodd] at hwp_in ⊢
          rcases hwp_in with ⟨o_e, hm_e, hoa, _, hk_e⟩
          obtain ⟨ho, howf⟩ := htag_obj ha_mem hep1 hew1
            (Option.isSome_iff_exists.mpr ⟨tg, htg⟩) hw1 hodd hm_e hoa
          exact ⟨o_e, ho, hoa, howf, hK _ hk_e⟩
    rcases h12 with h1 | h2
    · rcases as with _ | ⟨a1, _ | _⟩ <;> simp at h1
      rcases pvs with _ | ⟨p1, _ | _⟩ <;> simp at hlen_p
      rcases ws with _ | ⟨w1, _ | _⟩ <;> simp at hlen_w
      obtain ⟨_, _, hep1, hew1⟩ := evalArgs_getElem_pair hpvs hws (i := 0) (by simp)
      simp only [List.getElem_cons_zero] at hep1 hew1
      exact htag_step List.mem_cons_self hep1 hew1 hprim_ok hwp
    · rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at h2
      rcases pvs with _ | ⟨_, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen_p
      rcases ws with _ | ⟨_, _ | ⟨w1, _ | _⟩⟩ <;> simp at hlen_w
      obtain ⟨_, _, hep1, hew1⟩ := evalArgs_getElem_pair hpvs hws (i := 1) (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hep1 hew1
      exact htag_step (by simp) hep1 hew1 hprim_ok hwp
  · cases hprim_ok

end LeanQbe.T.LeanLCNF.Sem
