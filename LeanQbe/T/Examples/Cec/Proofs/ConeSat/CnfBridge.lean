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
import LeanQbe.T.Examples.Cec.Seq.AigGrind
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind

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
open LeanQbe.T.Examples.Cec.Seq.AigGrind
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind LeanQbe.T.C0Grind

/-! ## 1. Pure BitVec / Nat / Gate-Encoding Helpers -/

public theorem cecMaxNodes_add_4out_lt :
    cecMaxNodesNat + 4 * cecMaxOutNat < dimacsBound := by
  decide

public theorem cecMaxNodes_add_4out_3mul_lt :
    3 * (cecMaxNodesNat + 4 * cecMaxOutNat) + 2 < dimacsBound := by
  decide

private theorem nat_xor1_eq (n : Nat) : n ^^^ 1 = 2 * (n / 2) + (1 - n % 2) := by
  have hd : (n ^^^ 1) / 2 = n / 2 := by simpa using Nat.xor_div_two_pow (a := n) (b := 1) (n := 1)
  have hm : (n ^^^ 1) % 2 = n % 2 ^^^ 1 := by
    simpa using Nat.xor_mod_two_pow (a := n) (b := 1) (n := 1)
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have : (n ^^^ 1) % 2 = 1 := by rw [h] at hm; exact hm
    omega
  · have : (n ^^^ 1) % 2 = 0 := by rw [h] at hm; exact hm
    omega

public theorem decodeGate64_encodeGate64 (l0 l1 : UInt32) :
    decodeGate64 (encodeGate64 l0 l1) = (l0, l1) := by
  unfold decodeGate64 encodeGate64
  have hlo : ((l0.toBitVec.zeroExtend 64 ||| (l1.toBitVec.zeroExtend 64 <<< 32)).truncate 32) =
      l0.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, hi, show i < 64 by omega, decide_true, Bool.true_and,
      Bool.not_true, Bool.false_and, Bool.or_false]
  have hhi :
      (((l0.toBitVec.zeroExtend 64 ||| (l1.toBitVec.zeroExtend 64 <<< 32)) >>> 32).truncate 32) =
        l1.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : 32 + i < 64 := by omega
    have h2 : ¬ (32 + i < 32) := by omega
    have h0 : l0.toBitVec.getLsbD (32 + i) = false :=
      BitVec.getLsbD_of_ge l0.toBitVec (32 + i) (by omega)
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, h1, h2, h0, show 32 + i - 32 = i by omega,
      show i < 64 by omega, decide_true, decide_false, Bool.true_and, Bool.not_false,
      Bool.and_false, Bool.false_or]
  rw [hlo, hhi, UInt32.ofBitVec_toBitVec, UInt32.ofBitVec_toBitVec]

/-! ## 2. `ConePartialMap` Round-Trip & `mapLocalLit` Properties -/

public theorem conePartialMap_roundtrip {newLen newCap nv : Nat} {n2l l2n : List (BitVec 32)}
    (hpm : ConePartialMap newLen newCap nv n2l l2n)
    (hcap_lt : newCap < 0xFFFFFFFF)
    {nd : Nat} {v : BitVec 32}
    (hn2l : n2l[nd]? = some v) (hv : v.toNat < nv) :
    l2n[v.toNat]? = some (BitVec.ofNat 32 nd) ∧ nd < newLen := by
  rcases hpm with ⟨hn2l_len, _, hnv_le, hlen_le, hl2n_ok, _, hnone⟩
  have hnd_cap : nd < newCap := hn2l_len ▸ (List.getElem?_eq_some_iff.mp hn2l).1
  have hne_none : n2l[nd]? ≠ some cecNone32 := by
    intro heq
    have hvEq : v = cecNone32 := Option.some.inj (hn2l.symm.trans heq)
    have hvn : v.toNat = 0xFFFFFFFF := by rw [hvEq]; rfl
    omega
  obtain ⟨k, hk_lt, hlk⟩ : ∃ k, k < nv ∧ l2n[k]? = some (BitVec.ofNat 32 nd) :=
    Classical.byContradiction fun hno =>
      hne_none (hnone nd hnd_cap fun k hk heq => hno ⟨k, hk, heq⟩)
  obtain ⟨nd', hlk', hnd'_len, hn2l'⟩ := hl2n_ok k hk_lt
  have hndEqBv : BitVec.ofNat 32 nd = nd' := Option.some.inj (hlk.symm.trans hlk')
  have hndEq : nd'.toNat = nd := by
    rw [← hndEqBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hndEq] at hnd'_len hn2l'
  have hvEqK : v = BitVec.ofNat 32 k := Option.some.inj (hn2l.symm.trans hn2l')
  have hvk : v.toNat = k := by
    rw [hvEqK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hvk]
  exact ⟨hlk, hnd'_len⟩

private theorem nat_two_mul_or_mod2 (a b : Nat) : (2 * a) ||| (b % 2) = 2 * a + b % 2 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero, show (2 * a) % 2 = 0 by omega,
      show (2 * a + b % 2) % 2 = b % 2 by omega]
    cases h : decide (b % 2 % 2 = 1) <;>
      rcases Nat.mod_two_eq_zero_or_one b with hm | hm <;> simp [hm] at h ⊢
  | succ k =>
    simp only [Nat.testBit_succ, show b % 2 / 2 = 0 by omega, Nat.zero_testBit,
      Bool.or_false, show (2 * a + b % 2) / 2 = a by omega, show (2 * a) / 2 = a by omega]

public theorem mapLocalLit_toNat {n2l : List (BitVec 32)} {lit : UInt32} {v : BitVec 32}
    (hn2l : n2l[lit.toNat / 2]? = some v) (hv : v.toNat < 0x80000000) :
    (mapLocalLit n2l lit).toNat = 2 * v.toNat + lit.toNat % 2 := by
  unfold mapLocalLit
  rw [hn2l, Option.getD_some]
  change ((v <<< 1#32) ||| (lit.toBitVec &&& 1#32)).toNat = 2 * v.toNat + lit.toNat % 2
  have hsh : (v <<< 1#32).toNat = 2 * v.toNat := by
    change (v <<< (1 : Nat)).toNat = 2 * v.toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have hand : (lit.toBitVec &&& 1#32).toNat = lit.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
    rfl
  rw [BitVec.toNat_or, hsh, hand, nat_two_mul_or_mod2]

/-! ## 3. Canonical 1-Based Witness Assignment & Evaluation Lemmas -/

private def coneWitnessAssign (ng : Aig) (l2n : List (BitVec 32)) (ρ : Nat → Bool) :
    Nat → Bool :=
  fun v => ng.evalNode ρ (l2n[v - 1]?.getD 0#32).toNat

private theorem dimacsLitOf0_eval_node {ng : Aig} {l2n : List (BitVec 32)} {ρ : Nat → Bool}
    {nd : Nat} {v : Nat} (hl2n : l2n[v]?.getD 0#32 = BitVec.ofNat 32 nd)
    (hnd : nd < 2 ^ 32) :
    (coneWitnessAssign ng l2n ρ (dimacsLitOf0 (2 * v)).1 == (dimacsLitOf0 (2 * v)).2) =
      ng.evalNode ρ nd := by
  unfold coneWitnessAssign dimacsLitOf0
  simp only [Nat.mul_div_right v (by decide : 0 < 2), Nat.add_sub_cancel, Nat.mul_mod_right,
    beq_self_eq_true, hl2n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd]
  cases ng.evalNode ρ nd <;> rfl

private theorem dimacsLitOf0_xor1_eval_node {ng : Aig} {l2n : List (BitVec 32)} {ρ : Nat → Bool}
    {nd : Nat} {v : Nat} (hl2n : l2n[v]?.getD 0#32 = BitVec.ofNat 32 nd)
    (hnd : nd < 2 ^ 32) :
    (coneWitnessAssign ng l2n ρ (dimacsLitOf0 ((2 * v) ^^^ 1)).1 ==
      (dimacsLitOf0 ((2 * v) ^^^ 1)).2) = !(ng.evalNode ρ nd) := by
  rw [nat_xor1_eq, Nat.mul_div_right v (by decide : 0 < 2), Nat.mul_mod_right, Nat.sub_zero]
  unfold coneWitnessAssign dimacsLitOf0
  have hd : (2 * v + 1) / 2 = v := by omega
  have hm : (2 * v + 1) % 2 = 1 := by omega
  rw [hd, hm, Nat.add_sub_cancel, hl2n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd]
  cases ng.evalNode ρ nd <;> rfl

private theorem dimacsLitOf0_eval_lit {ng : Aig} {l2n : List (BitVec 32)} {ρ : Nat → Bool}
    {lit : UInt32} {v : Nat}
    (hl2n : l2n[v]?.getD 0#32 = BitVec.ofNat 32 (lit.toNat / 2))
    (hnd : lit.toNat / 2 < 2 ^ 32) :
    (coneWitnessAssign ng l2n ρ (dimacsLitOf0 (2 * v + lit.toNat % 2)).1 ==
      (dimacsLitOf0 (2 * v + lit.toNat % 2)).2) = ng.evalLit ρ lit := by
  unfold coneWitnessAssign dimacsLitOf0 Aig.evalLit
  have hdiv : (2 * v + lit.toNat % 2) / 2 = v := (fun a b : Nat => by omega) v lit.toNat
  have hmod : (2 * v + lit.toNat % 2) % 2 = lit.toNat % 2 := (fun a b : Nat => by omega) v lit.toNat
  have hsh : (lit >>> 1).toNat = lit.toNat / 2 := by
    change (lit.toBitVec >>> (1 : Nat)).toNat = lit.toNat / 2
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]; rfl
  have hbne : (lit &&& 1 != 0) = (lit.toNat % 2 == 1) := u32_and1_bne0 lit
  rw [hdiv, hmod, Nat.add_sub_cancel, hl2n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd, hsh, hbne]
  rcases Nat.mod_two_eq_zero_or_one lit.toNat with h | h <;> rw [h] <;>
    cases ng.evalNode ρ (lit.toNat / 2) <;> rfl

private theorem dimacsLitOf0_xor1_eval_lit {ng : Aig} {l2n : List (BitVec 32)} {ρ : Nat → Bool}
    {lit : UInt32} {v : Nat}
    (hl2n : l2n[v]?.getD 0#32 = BitVec.ofNat 32 (lit.toNat / 2))
    (hnd : lit.toNat / 2 < 2 ^ 32) :
    (coneWitnessAssign ng l2n ρ (dimacsLitOf0 ((2 * v + lit.toNat % 2) ^^^ 1)).1 ==
      (dimacsLitOf0 ((2 * v + lit.toNat % 2) ^^^ 1)).2) = !(ng.evalLit ρ lit) := by
  rw [nat_xor1_eq]
  have hdiv : (2 * v + lit.toNat % 2) / 2 = v := (fun a b : Nat => by omega) v lit.toNat
  have hmod : (2 * v + lit.toNat % 2) % 2 = lit.toNat % 2 := (fun a b : Nat => by omega) v lit.toNat
  rw [hdiv, hmod]
  unfold coneWitnessAssign dimacsLitOf0 Aig.evalLit
  have hdiv2 : (2 * v + (1 - lit.toNat % 2)) / 2 = v := (fun a b : Nat => by omega) v lit.toNat
  have hmod2 : (2 * v + (1 - lit.toNat % 2)) % 2 = 1 - lit.toNat % 2 :=
    (fun a b : Nat => by omega) v lit.toNat
  have hsh : (lit >>> 1).toNat = lit.toNat / 2 := by
    change (lit.toBitVec >>> (1 : Nat)).toNat = lit.toNat / 2
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]; rfl
  have hbne : (lit &&& 1 != 0) = (lit.toNat % 2 == 1) := u32_and1_bne0 lit
  rw [hdiv2, hmod2, Nat.add_sub_cancel, hl2n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd, hsh, hbne]
  rcases Nat.mod_two_eq_zero_or_one lit.toNat with h | h <;> rw [h] <;>
    cases ng.evalNode ρ (lit.toNat / 2) <;> rfl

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
  rw [nat_xor1_eq]; unfold dimacsLitOf0; dsimp only; omega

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
  · rcases List.mem_flatMap.mp hg with ⟨i, hi_mem, hcl_i⟩
    rw [List.mem_range] at hi_mem
    obtain ⟨nd_bv, l0, l1, hcone_i, hnewW_nd, ⟨vo, hn2l_o, hvo⟩, ⟨va, hn2l_a, hva⟩,
      ⟨vb, hn2l_b, hvb⟩⟩ := hmap i hi_mem
    have hdec : decodeGate64 (newW[nd_bv.toNat]?.getD 0#64) = (l0, l1) := by
      rw [hnewW_nd, Option.getD_some, decodeGate64_encodeGate64]
    have hnd_getD : (cone[i]?.getD 0#32).toNat = nd_bv.toNat := by rw [hcone_i, Option.getD_some]
    have ho_eq : ((n2l[nd_bv.toNat]?.getD 0#32).toNat) * 2 = 2 * vo.toNat := by
      rw [hn2l_o, Option.getD_some, Nat.mul_comm]
    have ha_eq := mapLocalLit_toNat hn2l_a (by omega)
    have hb_eq := mapLocalLit_toNat hn2l_b (by omega)
    dsimp only at hcl_i
    rw [hnd_getD, hdec, ho_eq, ha_eq, hb_eq] at hcl_i
    simp only [andGateClauses1, List.mem_cons, List.not_mem_nil, or_false] at hcl_i
    have ho2 : 2 * vo.toNat < 2 * nv := Nat.mul_lt_mul_of_pos_left hvo (by decide)
    have ha2 : 2 * va.toNat + l0.toNat % 2 < 2 * nv :=
      (fun a b c (h : a < b) => by omega) va.toNat nv l0.toNat hva
    have hb2 : 2 * vb.toNat + l1.toNat % 2 < 2 * nv :=
      (fun a b c (h : a < b) => by omega) vb.toNat nv l1.toNat hvb
    rcases hcl_i with rfl | rfl | rfl <;>
      simp only [CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil,
        or_false] at hl <;>
      rcases hl with rfl | rfl | rfl <;>
      first | exact dimacsLitOf0_bounds ho2 | exact dimacsLitOf0_bounds ha2
            | exact dimacsLitOf0_bounds hb2 | exact dimacsLitOf0_xor1_bounds ho2
            | exact dimacsLitOf0_xor1_bounds ha2 | exact dimacsLitOf0_xor1_bounds hb2
  · obtain ⟨vt, hn2l_t, hvt⟩ := hmap_lhs hlhs
    have htl_eq := mapLocalLit_toNat hn2l_t (Nat.lt_trans hvt hnv_bd)
    have ht2 : 2 * vt.toNat + lhs.toNat % 2 < 2 * nv :=
      (fun a b c (h : a < b) => by omega) vt.toNat nv lhs.toNat hvt
    unfold targetClauses1 at ht
    by_cases hr1 : rhs.toNat ≤ 1
    · simp only [hr1, ↓reduceIte, List.mem_singleton] at ht; subst ht
      simp only [CNF.Clause.literals_ofLiterals, List.mem_singleton] at hl; subst hl
      rw [htl_eq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with h0 | h1
      · simp only [h0, Nat.zero_mod, Nat.xor_zero]; exact dimacsLitOf0_bounds ht2
      · simp only [h1, Nat.one_mod]; exact dimacsLitOf0_xor1_bounds ht2
    · obtain ⟨vr, hn2l_r, hvr⟩ := hmap_rhs (by omega)
      have hrl_eq := mapLocalLit_toNat hn2l_r (Nat.lt_trans hvr hnv_bd)
      have hr2 : 2 * vr.toNat + rhs.toNat % 2 < 2 * nv :=
        (fun a b c (h : a < b) => by omega) vr.toNat nv rhs.toNat hvr
      simp only [hr1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, htl_eq, hrl_eq] at ht
      rcases ht with rfl | rfl <;>
        simp only [CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil,
          or_false] at hl <;>
        rcases hl with rfl | rfl <;>
        first | exact dimacsLitOf0_bounds ht2 | exact dimacsLitOf0_bounds hr2
              | exact dimacsLitOf0_xor1_bounds ht2 | exact dimacsLitOf0_xor1_bounds hr2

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
  have hsh : (UInt32.ofBitVec (BitVec.ofNat 32 loc) >>> 1).toNat = loc / 2 := by
    change ((BitVec.ofNat 32 loc) >>> (1 : Nat)).toNat = loc / 2
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloc,
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hand : (UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& 1).toNat = loc % 2 := by
    rw [u32_and1_toNat]; change (BitVec.ofNat 32 loc).toNat % 2 = loc % 2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloc]
  have hbeq : ((UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& 1) == 0) = (loc % 2 == 0) := by
    by_cases h0 : loc % 2 = 0
    · have h1 : UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& 1 = 0 :=
        UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hand.trans h0))
      rw [h1, h0]; rfl
    · have hne : UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& 1 ≠ 0 :=
        fun heq => h0 (hand.symm.trans (congrArg UInt32.toNat heq))
      rw [beq_false_of_ne hne, beq_false_of_ne h0]
  rw [hsh, hbeq]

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
  let gCls (i : Nat) : List (CNF.Clause Nat) :=
    let nd := (cone[i]?.getD 0#32).toNat
    let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
    let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
    let aLoc := (mapLocalLit n2l l0).toNat
    let bLoc := (mapLocalLit n2l l1).toNat
    andGateClauses1 oLoc aLoc bLoc
  have hfold : ∀ (xs : List Nat) (step : Nat → Nat → Nat),
      (∀ a i, step a i = a + ((gCls i).flatMap encodeDimacsClause).length) →
      ∀ acc, xs.foldl step acc = acc + ((xs.flatMap gCls).flatMap encodeDimacsClause).length := by
    intro xs step hsg acc
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.flatMap_cons, List.flatMap_append, List.length_append,
        ih, hsg]; omega
  simp only
  rw [show (List.range nCone).flatMap _ = (List.range nCone).flatMap gCls from rfl,
    hfold (List.range nCone) _ (fun a i => by
      simp only [gCls]
      rcases decodeGate64 (newW[(cone[i]?.getD 0#32).toNat]?.getD 0#64) with ⟨l0, l1⟩
      simp only [andGateClauses1_encode, List.length_append, List.length_cons, List.length_nil,
        litBytesNat_eq_encodeDimacsLit_length]
      omega) 0,
    targetClauses1_encode]
  split <;> simp only [List.length_append, List.length_cons, List.length_nil,
    litBytesNat_eq_encodeDimacsLit_length] <;> omega

end DimacsLengths

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
