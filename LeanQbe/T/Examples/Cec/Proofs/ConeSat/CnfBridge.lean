/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Sat.CNF
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
import LeanQbe.T.Examples.Dimacs.RoundTrip

/-!
# Soundness & Clause-Bound Bridge for `coneCnf1` (`Cec.Proofs.ConeSat.CnfBridge`)

Proves `coneCnf1_unsat_sound` (`m3`): from `NewAigInv`, `ConeBufValid`, `ConeAssignedInv`,
`2 ≤ lhs.toNat`, and `(coneCnf1 newW n2l cone lhs rhs nCone).Unsat`, concludes
`∀ ρ : Nat → Bool, ng.evalLit ρ lhs = ng.evalLit ρ rhs` using the canonical 1-based
witness assignment `β v := ng.evalNode ρ (l2n[v - 1]?.getD 0#32).toNat`.

Also exports `ConePartialMap` lookup/round-trip helpers, `coneCnfClauses1` literal/length
bounds shared by `cec_cone_dimacs_bytes` and `KittenBridge`, and byte-count length bridges.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.Sat
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat

/-! ## 1. Pure BitVec / Nat / Gate-Encoding Helpers -/

public theorem cecMaxNodes_add_4out_lt :
    cecMaxNodesNat + 4 * cecMaxOutNat < dimacsBound := by
  decide

public theorem cecMaxNodes_add_4out_3mul_lt :
    3 * (cecMaxNodesNat + 4 * cecMaxOutNat) + 2 < dimacsBound := by
  decide

private theorem testBit_one_succ (k : Nat) : (1 : Nat).testBit (k + 1) = false := by
  have hpow : 1 < 2 ^ (k + 1) :=
    Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k + 1))
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hpow]
  decide

private theorem nat_two_mul_xor_one (v : Nat) : (2 * v) ^^^ 1 = 2 * v + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero, show (1 : Nat) % 2 = 1 by decide,
      show (2 * v) % 2 = 0 by omega, show (2 * v + 1) % 2 = 1 by omega]
    decide
  | succ k =>
    simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit,
      Bool.xor_false, show (2 * v + 1) / 2 = v by omega, show (2 * v) / 2 = v by omega]

private theorem nat_two_mul_add_one_xor_one (v : Nat) : (2 * v + 1) ^^^ 1 = 2 * v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero, show (1 : Nat) % 2 = 1 by decide,
      show (2 * v + 1) % 2 = 1 by omega, show (2 * v) % 2 = 0 by omega]
    decide
  | succ k =>
    simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit,
      Bool.xor_false, show (2 * v + 1) / 2 = v by omega, show (2 * v) / 2 = v by omega]

private theorem nat_two_mul_or_one (v : Nat) : (2 * v) ||| 1 = 2 * v + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero, show (1 : Nat) % 2 = 1 by decide,
      show (2 * v) % 2 = 0 by omega, show (2 * v + 1) % 2 = 1 by omega]
    decide
  | succ k =>
    simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit,
      Bool.or_false, show (2 * v + 1) / 2 = v by omega, show (2 * v) / 2 = v by omega]

public theorem decodeGate64_encodeGate64 (l0 l1 : UInt32) :
    decodeGate64 (encodeGate64 l0 l1) = (l0, l1) := by
  unfold decodeGate64 encodeGate64
  have hlo : ((l0.toBitVec.zeroExtend 64 ||| (l1.toBitVec.zeroExtend 64 <<< 32)).truncate 32) =
      l0.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi32 : i < 32 := hi
    change ((l0.toBitVec.setWidth 64 ||| (l1.toBitVec.setWidth 64 <<< 32)).setWidth 32).getLsbD i =
      l0.toBitVec.getLsbD i
    simp [hi32]
  have hhi :
      (((l0.toBitVec.zeroExtend 64 ||| (l1.toBitVec.zeroExtend 64 <<< 32)) >>> 32).truncate 32) =
        l1.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi32 : i < 32 := hi
    change (((l0.toBitVec.setWidth 64 |||
        (l1.toBitVec.setWidth 64 <<< 32)) >>> 32).setWidth 32).getLsbD i =
      l1.toBitVec.getLsbD i
    simp [hi32, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega]
  rw [hlo, hhi, UInt32.ofBitVec_toBitVec, UInt32.ofBitVec_toBitVec]

private theorem u32_lsr1_toNat (l : UInt32) : (l >>> 1).toNat = l.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by decide : 1 < 32), Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem u32_and1_toNat (l : UInt32) : (l &&& (1 : UInt32)).toNat = l.toNat % 2 := by
  rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem u32_and1_bne0 (l : UInt32) : ((l &&& (1 : UInt32)) != 0) = (l.toNat % 2 == 1) := by
  have h : (l &&& (1 : UInt32)).toNat = l.toNat % 2 := u32_and1_toNat l
  rcases Nat.mod_two_eq_zero_or_one l.toNat with hm | hm
  · have hz : l &&& (1 : UInt32) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 0; omega
    simp [hz, hm]
  · have h1 : l &&& (1 : UInt32) = 1 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 1; omega
    simp [h1, hm]

/-! ## 2. `ConePartialMap` Round-Trip & `mapLocalLit` Properties -/

public theorem conePartialMap_roundtrip {newLen newCap nv : Nat} {n2l l2n : List (BitVec 32)}
    (hpm : ConePartialMap newLen newCap nv n2l l2n)
    (hcap_lt : newCap < 0xFFFFFFFF)
    {nd : Nat} {v : BitVec 32}
    (hn2l : n2l[nd]? = some v) (hv : v.toNat < nv) :
    l2n[v.toNat]? = some (BitVec.ofNat 32 nd) ∧ nd < newLen := by
  rcases hpm with ⟨hn2l_len, hl2n_len, hnv_le, hlen_le, hl2n_ok, _, hnone⟩
  have hnd_cap : nd < newCap := by
    by_cases hlt : nd < newCap
    · exact hlt
    · have hge' : n2l.length ≤ nd := by rw [hn2l_len]; omega
      have hnone_nd : n2l[nd]? = none := List.getElem?_eq_none hge'
      rw [hnone_nd] at hn2l
      cases hn2l
  have hne_none : n2l[nd]? ≠ some cecNone32 := by
    intro hEq
    rw [hEq] at hn2l
    cases hn2l
    have : cecNone32.toNat = 0xFFFFFFFF := rfl
    omega
  have hex : ∃ k, k < nv ∧ l2n[k]? = some (BitVec.ofNat 32 nd) :=
    Classical.byContradiction fun hno =>
      hne_none (hnone nd hnd_cap (fun k hk heq => hno ⟨k, hk, heq⟩))
  obtain ⟨k, hk_lt, hlk⟩ := hex
  obtain ⟨nd', hlk', hnd'_len, hn2l'⟩ := hl2n_ok k hk_lt
  rw [hlk] at hlk'
  have hnd_eq : nd' = BitVec.ofNat 32 nd := Option.some.inj hlk'.symm
  subst hnd_eq
  have hnd_lt32 : nd < 2 ^ 32 := by omega
  have hnd'_eq : (BitVec.ofNat 32 nd).toNat = nd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd_lt32]
  rw [hnd'_eq] at hn2l' hnd'_len
  rw [hn2l'] at hn2l
  have hv_eq : BitVec.ofNat 32 k = v := Option.some.inj hn2l
  rw [← hv_eq]
  have hk_lt32 : k < 2 ^ 32 := by omega
  have hk_eq : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt32]
  rw [hk_eq]
  exact ⟨hlk, hnd'_len⟩

public theorem mapLocalLit_toNat {n2l : List (BitVec 32)} {lit : UInt32} {v : BitVec 32}
    (hn2l : n2l[lit.toNat / 2]? = some v) (hv : v.toNat < 0x80000000) :
    (mapLocalLit n2l lit).toNat = 2 * v.toNat + lit.toNat % 2 := by
  unfold mapLocalLit
  simp only [hn2l, Option.getD_some]
  have hshl : ((UInt32.ofBitVec v <<< (1 : UInt32))).toNat = 2 * v.toNat := by
    rw [UInt32.toNat_shiftLeft, show (1 : UInt32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by decide : 1 < 32), UInt32.toNat_ofBitVec,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hand : (lit &&& (1 : UInt32)).toNat = lit.toNat % 2 := u32_and1_toNat lit
  rw [UInt32.toNat_or, hshl, hand]
  rcases Nat.mod_two_eq_zero_or_one lit.toNat with hm | hm
  · simp [hm]
  · rw [hm, nat_two_mul_or_one]

/-! ## 3. Canonical 1-Based Witness Assignment & Evaluation Lemmas -/

private def coneWitnessAssign (ng : Aig) (l2n : List (BitVec 32)) (ρ : Nat → Bool) :
    Nat → Bool :=
  fun v => ng.evalNode ρ (l2n[v - 1]?.getD 0#32).toNat

private theorem dimacsLitOf0_eval_node {ng : Aig} {l2n : List (BitVec 32)} {ρ : Nat → Bool}
    {nd : Nat} {v : Nat} (hl2n : l2n[v]?.getD 0#32 = BitVec.ofNat 32 nd)
    (hnd : nd < 2 ^ 32) :
    (coneWitnessAssign ng l2n ρ (dimacsLitOf0 (2 * v)).1 == (dimacsLitOf0 (2 * v)).2) =
      ng.evalNode ρ nd := by
  have hm : (2 * v) % 2 = 0 := by omega
  have hd : (2 * v) / 2 = v := by omega
  simp only [dimacsLitOf0, hm, beq_self_eq_true, hd, coneWitnessAssign, Nat.add_sub_cancel,
    hl2n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd, beq_true]

private theorem dimacsLitOf0_xor1_eval_node {ng : Aig} {l2n : List (BitVec 32)} {ρ : Nat → Bool}
    {nd : Nat} {v : Nat} (hl2n : l2n[v]?.getD 0#32 = BitVec.ofNat 32 nd)
    (hnd : nd < 2 ^ 32) :
    (coneWitnessAssign ng l2n ρ (dimacsLitOf0 ((2 * v) ^^^ 1)).1 ==
      (dimacsLitOf0 ((2 * v) ^^^ 1)).2) = !(ng.evalNode ρ nd) := by
  have hm : (2 * v + 1) % 2 = 1 := by omega
  have hd : (2 * v + 1) / 2 = v := by omega
  simp only [dimacsLitOf0, nat_two_mul_xor_one, hm, show (1 == 0) = false by decide, hd,
    coneWitnessAssign, Nat.add_sub_cancel, hl2n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd]
  cases ng.evalNode ρ nd <;> decide

private theorem dimacsLitOf0_eval_lit {ng : Aig} {l2n : List (BitVec 32)} {ρ : Nat → Bool}
    {lit : UInt32} {v : Nat}
    (hl2n : l2n[v]?.getD 0#32 = BitVec.ofNat 32 (lit.toNat / 2))
    (hnd : lit.toNat / 2 < 2 ^ 32) :
    (coneWitnessAssign ng l2n ρ (dimacsLitOf0 (2 * v + lit.toNat % 2)).1 ==
      (dimacsLitOf0 (2 * v + lit.toNat % 2)).2) = ng.evalLit ρ lit := by
  have hd : (2 * v + lit.toNat % 2) / 2 = v := by omega
  have hm : (2 * v + lit.toNat % 2) % 2 = lit.toNat % 2 := by omega
  simp only [dimacsLitOf0, hd, hm, coneWitnessAssign, Nat.add_sub_cancel, hl2n,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd, Aig.evalLit, u32_lsr1_toNat, u32_and1_bne0]
  cases ng.evalNode ρ (lit.toNat / 2) <;> rcases Nat.mod_two_eq_zero_or_one lit.toNat with h | h <;>
    simp [h]

private theorem dimacsLitOf0_xor1_eval_lit {ng : Aig} {l2n : List (BitVec 32)} {ρ : Nat → Bool}
    {lit : UInt32} {v : Nat}
    (hl2n : l2n[v]?.getD 0#32 = BitVec.ofNat 32 (lit.toNat / 2))
    (hnd : lit.toNat / 2 < 2 ^ 32) :
    (coneWitnessAssign ng l2n ρ (dimacsLitOf0 ((2 * v + lit.toNat % 2) ^^^ 1)).1 ==
      (dimacsLitOf0 ((2 * v + lit.toNat % 2) ^^^ 1)).2) = !(ng.evalLit ρ lit) := by
  have hxor_eq : (2 * v + lit.toNat % 2) ^^^ 1 = 2 * v + (1 - lit.toNat % 2) := by
    rcases Nat.mod_two_eq_zero_or_one lit.toNat with hm | hm
    · simp [hm, nat_two_mul_xor_one]
    · simp [hm, nat_two_mul_add_one_xor_one]
  have hxor_div : (2 * v + (1 - lit.toNat % 2)) / 2 = v := by omega
  have hxor_mod : (2 * v + (1 - lit.toNat % 2)) % 2 = 1 - lit.toNat % 2 := by omega
  simp only [dimacsLitOf0, hxor_eq, hxor_div, hxor_mod, coneWitnessAssign, Nat.add_sub_cancel,
    hl2n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd, Aig.evalLit, u32_lsr1_toNat, u32_and1_bne0]
  cases ng.evalNode ρ (lit.toNat / 2) <;> rcases Nat.mod_two_eq_zero_or_one lit.toNat with h | h <;>
    simp [h]

private theorem clause_sat_of_any_lit {a : Nat → Bool} {ls : List (Literal Nat)}
    (h : ls.any (fun p => a p.1 == p.2) = true) :
    CNF.Clause.Sat a (CNF.Clause.ofLiterals ls) := by
  obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp h
  have hmem : p ∈ CNF.Clause.ofLiterals ls :=
    CNF.Clause.mem_literals_iff.mp (by rw [CNF.Clause.literals_ofLiterals]; exact hp)
  exact CNF.Clause.sat_of_mem_of_eq hmem (beq_iff_eq.mp heq)

private theorem foldl_cnf_sat {a : Nat → Bool} {cls : List (CNF.Clause Nat)} {init : CNF Nat}
    (hinit : CNF.Sat a init) (hcls : ∀ cl ∈ cls, CNF.Clause.Sat a cl) :
    CNF.Sat a (cls.foldl CNF.add init) := by
  induction cls generalizing init with
  | nil => exact hinit
  | cons cl cls ih =>
    simp only [List.foldl_cons]
    exact ih (CNF.sat_add.mpr ⟨hcls cl (by simp), hinit⟩)
      (fun c hc => hcls c (by simp [hc]))

/-! ## 4. Main Soundness Theorem `coneCnf1_unsat_sound` (`m3`) -/

private theorem gateCls_sat {s : CecCtxState} {newW : List (BitVec 64)}
    {n2l l2n cone : List (BitVec 32)} {ng : Aig} {lhs rhs : UInt32} {nCone nv : Nat}
    (haig : NewAigInv s newW ng)
    (hbuf : ConeBufValid s.n_pi.toNat s.new_len.toNat nCone cone)
    (hinv : ConeAssignedInv s newW n2l l2n cone lhs rhs nCone nv)
    (ρ : Nat → Bool) :
    ∀ cl ∈ (List.range nCone).flatMap (fun i =>
      let nd := (cone[i]?.getD 0#32).toNat
      let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
      let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
      let aLoc := (mapLocalLit n2l l0).toNat
      let bLoc := (mapLocalLit n2l l1).toNat
      andGateClauses1 oLoc aLoc bLoc),
      CNF.Clause.Sat (coneWitnessAssign ng l2n ρ) cl := by
  intro cl hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨i, hi_mem, hcl_i⟩
  rw [List.mem_range] at hi_mem
  rcases haig with ⟨hwf, hnpi, hnewlen, hle_cap, hcap_bd, _, hgates⟩
  rcases hinv with ⟨_, _, _, hpm, _, hmap, _, _, _⟩
  have hcn : cecMaxNodesNat = 0x04000000 := rfl
  have hco : cecMaxOutNat = 1048576 := rfl
  have hcap_lt : s.new_cap.toNat < 0xFFFFFFFF := by omega
  have hnv_lt : nv < 0x80000000 := by
    have := hpm.2.2.1; have := hpm.2.2.2; omega
  obtain ⟨nd_bv, l0, l1, hcone_i, hnewW_nd, ⟨vo, hn2l_o, hvo⟩, ⟨va, hn2l_a, hva⟩,
    ⟨vb, hn2l_b, hvb⟩⟩ := hmap i hi_mem
  obtain ⟨nd_buf, hcone_i', hnd_gt, hnd_lt⟩ := hbuf.2.2.1 i hi_mem
  rw [hcone_i] at hcone_i'
  have hnd_eq : nd_bv = nd_buf := Option.some.inj hcone_i'
  subst hnd_eq
  have hdec : decodeGate64 (newW[nd_bv.toNat]?.getD 0#64) = (l0, l1) := by
    rw [hnewW_nd, Option.getD_some, decodeGate64_encodeGate64]
  have hrt_o := conePartialMap_roundtrip hpm hcap_lt hn2l_o hvo
  have hrt_a := conePartialMap_roundtrip hpm hcap_lt hn2l_a hva
  have hrt_b := conePartialMap_roundtrip hpm hcap_lt hn2l_b hvb
  have ho_eq : ((n2l[nd_bv.toNat]?.getD 0#32).toNat) * 2 = 2 * vo.toNat := by
    rw [hn2l_o, Option.getD_some, Nat.mul_comm]
  have ha_eq : (mapLocalLit n2l l0).toNat = 2 * va.toNat + l0.toNat % 2 :=
    mapLocalLit_toNat hn2l_a (by omega)
  have hb_eq : (mapLocalLit n2l l1).toNat = 2 * vb.toNat + l1.toNat % 2 :=
    mapLocalLit_toNat hn2l_b (by omega)
  have hnd_getD : (cone[i]?.getD 0#32).toNat = nd_bv.toNat := by
    rw [hcone_i, Option.getD_some]
  dsimp only at hcl_i
  rw [hnd_getD, hdec, ho_eq, ha_eq, hb_eq] at hcl_i
  obtain ⟨gate, hng_gate, hnewW_gate, _⟩ := hgates nd_bv.toNat (by omega) hnd_lt
  rw [hnewW_nd] at hnewW_gate
  have hgate_eq : encodeGate64 gate.1 gate.2 = encodeGate64 l0 l1 :=
    Option.some.inj hnewW_gate.symm
  have hdec_gate : gate = (l0, l1) := by
    have := congrArg decodeGate64 hgate_eq
    rwa [decodeGate64_encodeGate64, decodeGate64_encodeGate64] at this
  have hidx_lt : nd_bv.toNat - (ng.A + 1) < ng.nodes.size := by omega
  have heval_gate : ng.evalNode ρ nd_bv.toNat = (ng.evalLit ρ l0 && ng.evalLit ρ l1) := by
    have he := Aig.evalNode_gate hwf ρ hidx_lt
    have hnd_add : ng.A + 1 + (nd_bv.toNat - (ng.A + 1)) = nd_bv.toNat := by omega
    rw [hnd_add] at he
    have hg_at : ng.nodes[nd_bv.toNat - (ng.A + 1)]'hidx_lt = (l0, l1) := by
      have := Array.getElem?_eq_getElem hidx_lt
      rw [this] at hng_gate
      exact (Option.some.inj hng_gate).trans hdec_gate
    rw [hg_at] at he
    exact he
  have ho_ev := dimacsLitOf0_eval_node (ng := ng) (ρ := ρ)
    (by rw [hrt_o.1, Option.getD_some]) nd_bv.isLt
  have hon_ev := dimacsLitOf0_xor1_eval_node (ng := ng) (ρ := ρ)
    (by rw [hrt_o.1, Option.getD_some]) nd_bv.isLt
  have ha_ev := dimacsLitOf0_eval_lit (ng := ng) (ρ := ρ)
    (by rw [hrt_a.1, Option.getD_some]) (by omega : l0.toNat / 2 < 2 ^ 32)
  have han_ev := dimacsLitOf0_xor1_eval_lit (ng := ng) (ρ := ρ)
    (by rw [hrt_a.1, Option.getD_some]) (by omega : l0.toNat / 2 < 2 ^ 32)
  have hb_ev := dimacsLitOf0_eval_lit (ng := ng) (ρ := ρ)
    (by rw [hrt_b.1, Option.getD_some]) (by omega : l1.toNat / 2 < 2 ^ 32)
  have hbn_ev := dimacsLitOf0_xor1_eval_lit (ng := ng) (ρ := ρ)
    (by rw [hrt_b.1, Option.getD_some]) (by omega : l1.toNat / 2 < 2 ^ 32)
  rw [heval_gate] at ho_ev hon_ev
  unfold andGateClauses1 at hcl_i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_i
  rcases hcl_i with rfl | rfl | rfl <;> refine clause_sat_of_any_lit ?_ <;>
    simp only [List.any_cons, List.any_nil, Bool.or_false, ho_ev, hon_ev, ha_ev, han_ev,
      hb_ev, hbn_ev] <;>
    cases ng.evalLit ρ l0 <;> cases ng.evalLit ρ l1 <;> decide

private theorem targetCls_sat {s : CecCtxState} {newW : List (BitVec 64)}
    {n2l l2n cone : List (BitVec 32)} {ng : Aig} {lhs rhs : UInt32} {nCone nv : Nat}
    (haig : NewAigInv s newW ng)
    (hinv : ConeAssignedInv s newW n2l l2n cone lhs rhs nCone nv)
    (hlhs : 2 ≤ lhs.toNat)
    (ρ : Nat → Bool) (hne : ng.evalLit ρ lhs ≠ ng.evalLit ρ rhs) :
    ∀ cl ∈ targetClauses1 (mapLocalLit n2l lhs).toNat (mapLocalLit n2l rhs).toNat rhs.toNat,
      CNF.Clause.Sat (coneWitnessAssign ng l2n ρ) cl := by
  intro cl hcl
  rcases haig with ⟨_, _, _, _, hcap_bd, _, _⟩
  rcases hinv with ⟨_, _, _, hpm, _, _, hmap_lhs, hmap_rhs, _⟩
  have hcn : cecMaxNodesNat = 0x04000000 := rfl
  have hco : cecMaxOutNat = 1048576 := rfl
  have hcap_lt : s.new_cap.toNat < 0xFFFFFFFF := by omega
  have hnv_lt : nv < 0x80000000 := by
    have := hpm.2.2.1; have := hpm.2.2.2; omega
  obtain ⟨vt, hn2l_t, hvt⟩ := hmap_lhs hlhs
  have hrt_t := conePartialMap_roundtrip hpm hcap_lt hn2l_t hvt
  have htl_eq : (mapLocalLit n2l lhs).toNat = 2 * vt.toNat + lhs.toNat % 2 :=
    mapLocalLit_toNat hn2l_t (by omega)
  have ht_ev := dimacsLitOf0_eval_lit (ng := ng) (ρ := ρ)
    (by rw [hrt_t.1, Option.getD_some]) (by omega : lhs.toNat / 2 < 2 ^ 32)
  have htn_ev := dimacsLitOf0_xor1_eval_lit (ng := ng) (ρ := ρ)
    (by rw [hrt_t.1, Option.getD_some]) (by omega : lhs.toNat / 2 < 2 ^ 32)
  unfold targetClauses1 at hcl
  by_cases hr1 : rhs.toNat ≤ 1
  · simp only [hr1, ↓reduceIte, List.mem_singleton] at hcl
    subst hcl
    have hrhs_ev : ng.evalLit ρ rhs = (rhs.toNat == 1) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with h0 | h1
      · have : rhs = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
        subst this; simp [Aig.evalLit_zero]
      · have : rhs = 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
        subst this; simp [Aig.evalLit_one]
    refine clause_sat_of_any_lit ?_
    rw [htl_eq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with h0 | h1
    · simp only [h0, Nat.zero_mod, Nat.xor_zero, List.any_cons, List.any_nil, Bool.or_false,
        ht_ev]
      rw [hrhs_ev, h0] at hne
      cases hlv : ng.evalLit ρ lhs <;> simp_all
    · simp only [h1, Nat.one_mod, List.any_cons, List.any_nil, Bool.or_false, htn_ev]
      rw [hrhs_ev, h1] at hne
      cases hlv : ng.evalLit ρ lhs <;> simp_all
  · simp only [hr1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcl
    obtain ⟨vr, hn2l_r, hvr⟩ := hmap_rhs (by omega)
    have hrt_r := conePartialMap_roundtrip hpm hcap_lt hn2l_r hvr
    have hrl_eq : (mapLocalLit n2l rhs).toNat = 2 * vr.toNat + rhs.toNat % 2 :=
      mapLocalLit_toNat hn2l_r (by omega)
    have hr_ev := dimacsLitOf0_eval_lit (ng := ng) (ρ := ρ)
      (by rw [hrt_r.1, Option.getD_some]) (by omega : rhs.toNat / 2 < 2 ^ 32)
    have hrn_ev := dimacsLitOf0_xor1_eval_lit (ng := ng) (ρ := ρ)
      (by rw [hrt_r.1, Option.getD_some]) (by omega : rhs.toNat / 2 < 2 ^ 32)
    rw [htl_eq, hrl_eq] at hcl
    rcases hcl with rfl | rfl <;> refine clause_sat_of_any_lit ?_
    · simp only [List.any_cons, List.any_nil, Bool.or_false, ht_ev, hr_ev]
      cases hlv : ng.evalLit ρ lhs <;> cases hrv : ng.evalLit ρ rhs <;> simp_all
    · simp only [List.any_cons, List.any_nil, Bool.or_false, htn_ev, hrn_ev]
      cases hlv : ng.evalLit ρ lhs <;> cases hrv : ng.evalLit ρ rhs <;> simp_all

/-- Soundness bridge `m3` for `coneCnf1`: unsatisfiability of `coneCnf1` under `NewAigInv`,
`ConeBufValid`, `ConeAssignedInv`, and `2 ≤ lhs.toNat` proves
`ng.evalLit ρ lhs = ng.evalLit ρ rhs`. -/
public theorem coneCnf1_unsat_sound
    {s : CecCtxState} {newW : List (BitVec 64)} {n2l l2n cone : List (BitVec 32)}
    {ng : Aig} {lhs rhs : UInt32} {nCone nv : Nat}
    (haig : NewAigInv s newW ng)
    (hbuf : ConeBufValid s.n_pi.toNat s.new_len.toNat nCone cone)
    (hinv : ConeAssignedInv s newW n2l l2n cone lhs rhs nCone nv)
    (hlhs : 2 ≤ lhs.toNat)
    (hunsat : (coneCnf1 newW n2l cone lhs rhs nCone).Unsat) :
    ∀ ρ : Nat → Bool, ng.evalLit ρ lhs = ng.evalLit ρ rhs := by
  intro ρ
  by_cases heq : ng.evalLit ρ lhs = ng.evalLit ρ rhs
  · exact heq
  · exfalso
    have hsat : CNF.Sat (coneWitnessAssign ng l2n ρ) (coneCnf1 newW n2l cone lhs rhs nCone) := by
      unfold coneCnf1 coneCnfClauses1
      refine foldl_cnf_sat CNF.sat_empty fun cl hcl => ?_
      rcases List.mem_append.mp hcl with hg | ht
      · exact gateCls_sat haig hbuf hinv ρ cl hg
      · exact targetCls_sat haig hinv hlhs ρ heq cl ht
    exact (CNF.unsat_iff_not_sat.mp hunsat (coneWitnessAssign ng l2n ρ)) hsat

/-! ## 5. `coneCnfClauses1` Length & Literal Bounds (for `DimacsBridge` / `KittenBridge`) -/

public theorem coneCnfClauses1_length (newW : List (BitVec 64)) (n2l cone : List (BitVec 32))
    (lhs rhs : UInt32) (nCone : Nat) :
    (coneCnfClauses1 newW n2l cone lhs rhs nCone).length =
      3 * nCone + (if rhs.toNat ≤ 1 then 1 else 2) := by
  unfold coneCnfClauses1 targetClauses1
  rw [List.length_append]
  have hgates : ((List.range nCone).flatMap (fun i =>
      let nd := (cone[i]?.getD 0#32).toNat
      let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
      let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
      let aLoc := (mapLocalLit n2l l0).toNat
      let bLoc := (mapLocalLit n2l l1).toNat
      andGateClauses1 oLoc aLoc bLoc)).length = 3 * nCone := by
    have hsum : ∀ (xs : List Nat) (f : Nat → List (CNF.Clause Nat)),
        (∀ x ∈ xs, (f x).length = 3) → (xs.flatMap f).length = 3 * xs.length := by
      intro xs f hf
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          hf x (by simp), ih (fun y hy => hf y (by simp [hy]))]
        omega
    rw [hsum (List.range nCone) _ (fun _ _ => by simp [andGateClauses1]), List.length_range]
  rw [hgates]
  split <;> simp

private theorem dimacsLitOf0_bounds {loc nv : Nat} (hloc : loc < 2 * nv) :
    1 ≤ (dimacsLitOf0 loc).1 ∧ (dimacsLitOf0 loc).1 ≤ nv := by
  simp only [dimacsLitOf0]; omega

private theorem dimacsLitOf0_xor1_bounds {loc nv : Nat} (hloc : loc < 2 * nv) :
    1 ≤ (dimacsLitOf0 (loc ^^^ 1)).1 ∧ (dimacsLitOf0 (loc ^^^ 1)).1 ≤ nv := by
  have h1 : loc ^^^ 1 < 2 * nv := by
    have hdiv : loc = 2 * (loc / 2) + loc % 2 := by omega
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one loc with hm | hm
    · rw [hm, Nat.add_zero, nat_two_mul_xor_one]; omega
    · rw [hm, nat_two_mul_add_one_xor_one]; omega
  exact dimacsLitOf0_bounds h1

public theorem coneCnfClauses1_lit_bounds
    {s : CecCtxState} {newW : List (BitVec 64)} {n2l l2n cone : List (BitVec 32)}
    {lhs rhs : UInt32} {nCone nv : Nat}
    (hinv : ConeAssignedInv s newW n2l l2n cone lhs rhs nCone nv)
    (hnv_bd : nv < 0x80000000)
    (hlhs : 2 ≤ lhs.toNat) :
    ∀ cl ∈ coneCnfClauses1 newW n2l cone lhs rhs nCone, ∀ l ∈ cl.literals,
      1 ≤ l.1 ∧ l.1 ≤ nv := by
  intro cl hcl l hl
  rcases hinv with ⟨_, _, _, hpm, _, hmap, hmap_lhs, hmap_rhs, _⟩
  unfold coneCnfClauses1 at hcl
  rcases List.mem_append.mp hcl with hg | ht
  · rw [List.mem_flatMap] at hg
    rcases hg with ⟨i, hi_mem, hcl_i⟩
    rw [List.mem_range] at hi_mem
    obtain ⟨nd_bv, l0, l1, hcone_i, hnewW_nd, ⟨vo, hn2l_o, hvo⟩, ⟨va, hn2l_a, hva⟩,
      ⟨vb, hn2l_b, hvb⟩⟩ := hmap i hi_mem
    have hdec : decodeGate64 (newW[nd_bv.toNat]?.getD 0#64) = (l0, l1) := by
      rw [hnewW_nd, Option.getD_some, decodeGate64_encodeGate64]
    have hnd_getD : (cone[i]?.getD 0#32).toNat = nd_bv.toNat := by
      rw [hcone_i, Option.getD_some]
    have ho_eq : ((n2l[nd_bv.toNat]?.getD 0#32).toNat) * 2 = 2 * vo.toNat := by
      rw [hn2l_o, Option.getD_some, Nat.mul_comm]
    have ha_eq : (mapLocalLit n2l l0).toNat = 2 * va.toNat + l0.toNat % 2 :=
      mapLocalLit_toNat hn2l_a (by omega)
    have hb_eq : (mapLocalLit n2l l1).toNat = 2 * vb.toNat + l1.toNat % 2 :=
      mapLocalLit_toNat hn2l_b (by omega)
    dsimp only at hcl_i
    rw [hnd_getD, hdec, ho_eq, ha_eq, hb_eq] at hcl_i
    unfold andGateClauses1 at hcl_i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_i
    rcases hcl_i with rfl | rfl | rfl <;> simp only [CNF.Clause.literals_ofLiterals] at hl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    · rcases hl with rfl | rfl
      · exact dimacsLitOf0_xor1_bounds (by omega)
      · exact dimacsLitOf0_bounds (by omega)
    · rcases hl with rfl | rfl
      · exact dimacsLitOf0_xor1_bounds (by omega)
      · exact dimacsLitOf0_bounds (by omega)
    · rcases hl with rfl | rfl | rfl
      · exact dimacsLitOf0_bounds (by omega)
      · exact dimacsLitOf0_xor1_bounds (by omega)
      · exact dimacsLitOf0_xor1_bounds (by omega)
  · obtain ⟨vt, hn2l_t, hvt⟩ := hmap_lhs hlhs
    have htl_eq : (mapLocalLit n2l lhs).toNat = 2 * vt.toNat + lhs.toNat % 2 :=
      mapLocalLit_toNat hn2l_t (by omega)
    unfold targetClauses1 at ht
    by_cases hr1 : rhs.toNat ≤ 1
    · simp only [hr1, ↓reduceIte, List.mem_singleton] at ht
      subst ht
      simp only [CNF.Clause.literals_ofLiterals, List.mem_singleton] at hl
      subst hl
      rw [htl_eq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with h0 | h1
      · simp only [h0, Nat.zero_mod, Nat.xor_zero]
        exact dimacsLitOf0_bounds (by omega)
      · simp only [h1, Nat.one_mod]
        exact dimacsLitOf0_xor1_bounds (by omega)
    · simp only [hr1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
      obtain ⟨vr, hn2l_r, hvr⟩ := hmap_rhs (by omega)
      have hrl_eq : (mapLocalLit n2l rhs).toNat = 2 * vr.toNat + rhs.toNat % 2 :=
        mapLocalLit_toNat hn2l_r (by omega)
      rw [htl_eq, hrl_eq] at ht
      rcases ht with rfl | rfl <;> simp only [CNF.Clause.literals_ofLiterals] at hl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      · rcases hl with rfl | rfl
        · exact dimacsLitOf0_bounds (by omega)
        · exact dimacsLitOf0_bounds (by omega)
      · rcases hl with rfl | rfl
        · exact dimacsLitOf0_xor1_bounds (by omega)
        · exact dimacsLitOf0_xor1_bounds (by omega)

/-! ## 6. DIMACS Length & Byte-Serialization Equalities -/

section DimacsLengths
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin

private theorem lrat_natToBytes_eq : natToBytes = Dimacs.natToBytes := rfl
private theorem lrat_encodeDimacsClause_eq :
    encodeDimacsClause = Dimacs.encodeDimacsClause := rfl
private theorem lrat_encodeDimacsLit_eq : encodeDimacsLit = Dimacs.encodeDimacsLit := rfl

public theorem decLenNat_eq_natToBytes_length (n : Nat) :
    decLenNat n = (natToBytes n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold decLenNat
    by_cases h10 : n < 10
    · simp only [h10, ↓reduceIte, lrat_natToBytes_eq, Dimacs.natToBytes_lt_10 h10,
        List.length_singleton]
    · simp only [h10, ↓reduceIte, lrat_natToBytes_eq,
        Dimacs.natToBytes_ge_10 (Nat.le_of_not_lt h10), List.length_append, List.length_singleton]
      rw [← lrat_natToBytes_eq, ih (n / 10) (Nat.div_lt_self (by omega) (by decide)), Nat.add_comm]

public theorem litToDimacs_ofNat {loc : Nat} (hloc : loc < 2 ^ 32) :
    litToDimacs (UInt32.ofBitVec (BitVec.ofNat 32 loc)) = dimacsLitOf0 loc := by
  unfold litToDimacs dimacsLitOf0
  have hto : (UInt32.ofBitVec (BitVec.ofNat 32 loc)).toNat = loc := by
    change (BitVec.ofNat 32 loc).toNat = loc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloc]
  have hlsr : (UInt32.ofBitVec (BitVec.ofNat 32 loc) >>> 1).toNat = loc / 2 := by
    rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by decide : 1 < 32), Nat.shiftRight_eq_div_pow, Nat.pow_one, hto]
  have hand : (UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& 1 == 0) = (loc % 2 == 0) := by
    have ha : (UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& (1 : UInt32)).toNat = loc % 2 := by
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, hto]
    rcases Nat.mod_two_eq_zero_or_one loc with hm | hm
    · have hz : UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& (1 : UInt32) = 0 := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& (1 : UInt32)).toNat = 0
        rw [ha, hm]
      rw [hz, hm]; decide
    · have h1 : UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& (1 : UInt32) = 1 := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& (1 : UInt32)).toNat = 1
        rw [ha, hm]
      rw [h1, hm]; decide
  rw [hlsr, hand]

public theorem litBytesNat_eq_encodeDimacsLit_length (loc : Nat) :
    litBytesNat loc = (encodeDimacsLit (dimacsLitOf0 loc)).length := by
  unfold litBytesNat encodeDimacsLit dimacsLitOf0
  rw [decLenNat_eq_natToBytes_length (loc / 2 + 1)]
  rcases Nat.mod_two_eq_zero_or_one loc with hm | hm
  · simp [hm]
  · simp [hm]; omega

public theorem encodeDimacsLit_length_bv_loc (loc : Nat) (hloc : loc < 2 ^ 32) :
    (encodeDimacsLit (litToDimacs (UInt32.ofBitVec (BitVec.ofNat 32 loc)))).length =
      litBytesNat loc := by
  rw [litToDimacs_ofNat hloc, litBytesNat_eq_encodeDimacsLit_length]

public theorem andGateClauses1_encode (o a b : Nat) :
    (andGateClauses1 o a b).flatMap encodeDimacsClause =
      (encodeDimacsLit (dimacsLitOf0 (o ^^^ 1)) ++ encodeDimacsLit (dimacsLitOf0 a) ++
        [asciiZero, asciiNewline]) ++
      (encodeDimacsLit (dimacsLitOf0 (o ^^^ 1)) ++ encodeDimacsLit (dimacsLitOf0 b) ++
        [asciiZero, asciiNewline]) ++
      (encodeDimacsLit (dimacsLitOf0 o) ++ encodeDimacsLit (dimacsLitOf0 (a ^^^ 1)) ++
        encodeDimacsLit (dimacsLitOf0 (b ^^^ 1)) ++ [asciiZero, asciiNewline]) := by
  simp only [andGateClauses1, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lrat_encodeDimacsClause_eq, Dimacs.encodeDimacsClause_ofLiterals,
    ← lrat_encodeDimacsLit_eq, List.append_assoc]

public theorem targetClauses1_encode (tl rl rhs : Nat) :
    (targetClauses1 tl rl rhs).flatMap encodeDimacsClause =
      if rhs ≤ 1 then
        encodeDimacsLit (dimacsLitOf0 (tl ^^^ (rhs % 2))) ++ [asciiZero, asciiNewline]
      else
        (encodeDimacsLit (dimacsLitOf0 tl) ++ encodeDimacsLit (dimacsLitOf0 rl) ++
          [asciiZero, asciiNewline]) ++
        (encodeDimacsLit (dimacsLitOf0 (tl ^^^ 1)) ++ encodeDimacsLit (dimacsLitOf0 (rl ^^^ 1)) ++
          [asciiZero, asciiNewline]) := by
  unfold targetClauses1
  split <;> simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lrat_encodeDimacsClause_eq, Dimacs.encodeDimacsClause_ofLiterals,
    ← lrat_encodeDimacsLit_eq, List.append_assoc]

public theorem coneDimacsHdr_length (nv nc : Nat) :
    (dimacsHeaderPrefix ++ natToBytes nv ++ [asciiSpace] ++
      natToBytes nc ++ [asciiNewline]).length =
      8 + decLenNat nv + decLenNat nc := by
  simp only [List.length_append, List.length_cons, List.length_nil,
    decLenNat_eq_natToBytes_length]
  have hpfx : dimacsHeaderPrefix.length = 6 := rfl
  omega

public theorem coneDimacsLenNat_eq_encode_length
    (newW : List (BitVec 64)) (n2l cone : List (BitVec 32))
    (lhs rhs : UInt32) (nCone nv : Nat) :
    coneDimacsLenNat newW n2l cone lhs rhs nCone nv =
      (dimacsHeaderPrefix ++ natToBytes nv ++ [asciiSpace] ++
        natToBytes (3 * nCone + (if rhs.toNat ≤ 1 then 1 else 2)) ++ [asciiNewline] ++
        (coneCnfClauses1 newW n2l cone lhs rhs nCone).flatMap encodeDimacsClause).length := by
  unfold coneDimacsLenNat coneCnfClauses1
  rw [List.length_append, coneDimacsHdr_length, List.flatMap_append, List.length_append]
  have hgates :
      (List.range nCone).foldl (fun acc i =>
        let nd := (cone[i]?.getD 0#32).toNat
        let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
        let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
        let aLoc := (mapLocalLit n2l l0).toNat
        let bLoc := (mapLocalLit n2l l1).toNat
        acc +
          litBytesNat (oLoc ^^^ 1) + litBytesNat aLoc + 2 +
          litBytesNat (oLoc ^^^ 1) + litBytesNat bLoc + 2 +
          litBytesNat oLoc + litBytesNat (aLoc ^^^ 1) + litBytesNat (bLoc ^^^ 1) + 2) 0 =
      (((List.range nCone).flatMap (fun i =>
        let nd := (cone[i]?.getD 0#32).toNat
        let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
        let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
        let aLoc := (mapLocalLit n2l l0).toNat
        let bLoc := (mapLocalLit n2l l1).toNat
        andGateClauses1 oLoc aLoc bLoc)).flatMap encodeDimacsClause).length := by
    suffices hgen : ∀ (xs : List Nat) (acc : Nat),
        xs.foldl (fun a i =>
          let nd := (cone[i]?.getD 0#32).toNat
          let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
          let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
          let aLoc := (mapLocalLit n2l l0).toNat
          let bLoc := (mapLocalLit n2l l1).toNat
          a +
            litBytesNat (oLoc ^^^ 1) + litBytesNat aLoc + 2 +
            litBytesNat (oLoc ^^^ 1) + litBytesNat bLoc + 2 +
            litBytesNat oLoc + litBytesNat (aLoc ^^^ 1) + litBytesNat (bLoc ^^^ 1) + 2) acc =
        acc + ((xs.flatMap (fun i =>
          let nd := (cone[i]?.getD 0#32).toNat
          let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
          let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
          let aLoc := (mapLocalLit n2l l0).toNat
          let bLoc := (mapLocalLit n2l l1).toNat
          andGateClauses1 oLoc aLoc bLoc)).flatMap encodeDimacsClause).length from by
      simpa using hgen (List.range nCone) 0
    intro xs acc
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.flatMap_cons, List.flatMap_append, List.length_append]
      rw [ih]
      dsimp only
      have hgate_len : ((andGateClauses1
          (((n2l[(cone[x]?.getD 0#32).toNat]?.getD 0#32).toNat) * 2)
          (mapLocalLit n2l
            (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).1).toNat
          (mapLocalLit n2l
            (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).2).toNat).flatMap
            encodeDimacsClause).length =
          litBytesNat ((((n2l[(cone[x]?.getD 0#32).toNat]?.getD 0#32).toNat) * 2) ^^^ 1) +
            litBytesNat (mapLocalLit n2l
              (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).1).toNat + 2 +
          litBytesNat ((((n2l[(cone[x]?.getD 0#32).toNat]?.getD 0#32).toNat) * 2) ^^^ 1) +
            litBytesNat (mapLocalLit n2l
              (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).2).toNat + 2 +
          litBytesNat (((n2l[(cone[x]?.getD 0#32).toNat]?.getD 0#32).toNat) * 2) +
            litBytesNat ((mapLocalLit n2l
              (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).1).toNat ^^^ 1) +
            litBytesNat ((mapLocalLit n2l
              (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).2).toNat ^^^ 1) + 2 := by
        rw [andGateClauses1_encode]
        simp only [List.length_append, List.length_cons, List.length_nil,
          litBytesNat_eq_encodeDimacsLit_length]
        omega
      rw [hgate_len]
      omega
  rw [hgates, targetClauses1_encode]
  by_cases hr1 : rhs.toNat ≤ 1
  · simp only [hr1, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
      litBytesNat_eq_encodeDimacsLit_length]
    omega
  · simp only [hr1, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
      litBytesNat_eq_encodeDimacsLit_length]
    omega

end DimacsLengths

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
