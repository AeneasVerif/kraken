module

public import LeanQbe.T.Examples.Cec.Spec.AigStrash.Base
public import LeanQbe.T.Examples.Cec.Model.Strash
import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.AigStrash

open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.AigStrash

public theorem strashHdrPreserved_trans {s0 s1 s2 : CecCtxState}
    (h01 : StrashHdrPreserved s0 s1) (h12 : StrashHdrPreserved s1 s2) :
    StrashHdrPreserved s0 s2 := by
  refine ⟨?_, Nat.le_trans h01.2 h12.2⟩
  have h1 := h01.1
  have h2 := h12.1
  rw [← h1] at h2
  exact h2

public theorem ngExtends_trans {ng0 ng1 ng2 : Bitblast.Ref.Aig}
    (h01 : NgExtends ng0 ng1) (h12 : NgExtends ng1 ng2) :
    NgExtends ng0 ng2 := by
  refine ⟨h12.1.trans h01.1, Nat.le_trans h01.2.1 h12.2.1, ?_⟩
  intro l hl ρ
  have hSz := h01.2.1
  have hl1 : l.toNat / 2 < ng1.A + 1 + ng1.nodes.size := by
    rw [h01.1]
    omega
  rw [h12.2.2 l hl1 ρ, h01.2.2 l hl ρ]

public theorem xor1_ushiftRight1 (x : BitVec 32) :
    (x ^^^ (1 : BitVec 32)) >>> 1 = x >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_xor, h1, Nat.shiftRight_xor_distrib]
  have hz : 1 >>> 1 = 0 := rfl
  rw [hz, Nat.xor_zero]

public theorem xor1_toNat_div2 (x : BitVec 32) :
    (x ^^^ (1 : BitVec 32)).toNat / 2 = x.toNat / 2 := by
  have h := congrArg BitVec.toNat (xor1_ushiftRight1 x)
  simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h

public theorem evalLit_xor1 (ng : Bitblast.Ref.Aig) (ρ : Nat → Bool) (x : BitVec 32) :
    ng.evalLit ρ { toBitVec := x ^^^ (1 : BitVec 32) } = !ng.evalLit ρ { toBitVec := x } := by
  simp only [Bitblast.Ref.Aig.evalLit]
  have hsh : ((x ^^^ (1 : BitVec 32)) >>> 1).toNat = (x >>> 1).toNat := by
    rw [xor1_ushiftRight1]
  have hbit : (((x ^^^ (1 : BitVec 32)) &&& 1#32) != 0#32) = !((x &&& 1#32) != 0#32) := by
    have h1 : (1 : BitVec 32) = 1#32 := rfl
    rw [h1]
    have hDist : ((x ^^^ 1#32) &&& 1#32) = (x &&& 1#32) ^^^ 1#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k
      cases k with
      | zero => simp
      | succ k => simp
    rw [hDist]
    have hLt : (x &&& 1#32).toNat < 2 := by
      have hm : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [BitVec.toNat_and, hm, Nat.and_one_is_mod]
      omega
    by_cases hZ : (x &&& 1#32).toNat = 0
    · have ha : (x &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq hZ
      simp [ha]
    · have hO : (x &&& 1#32).toNat = 1 := by omega
      have ha : (x &&& 1#32) = 1#32 := BitVec.eq_of_toNat_eq hO
      simp [ha]
  change (ng.evalNode ρ ((x ^^^ (1 : BitVec 32)) >>> 1).toNat ^^
      ((x ^^^ (1 : BitVec 32)) &&& 1#32 != 0#32)) =
    !(ng.evalNode ρ (x >>> 1).toNat ^^ (x &&& 1#32 != 0#32))
  rw [hsh, hbit]
  cases ng.evalNode ρ (x >>> 1).toNat <;> cases (x &&& 1#32 != 0#32) <;> rfl

public theorem mkAndPost_ok {ng0 ng : Bitblast.Ref.Aig} {lhs rhs out : BitVec 32}
    (hPost : MkAndPost ng0 ng { toBitVec := lhs } { toBitVec := rhs } { toBitVec := out })
    (hNe : out ≠ cecNone32) :
    ({ toBitVec := out } : UInt32).toNat / 2 < ng.A + 1 + ng.nodes.size ∧
      ∀ ρ, ng.evalLit ρ { toBitVec := out } =
        (ng0.evalLit ρ { toBitVec := lhs } && ng0.evalLit ρ { toBitVec := rhs }) := by
  have hNeN : ({ toBitVec := out } : UInt32).toNat ≠ cecNone32.toNat := by
    intro h
    apply hNe
    apply BitVec.eq_of_toNat_eq
    exact h
  exact hPost.2.2 hNeN

public theorem lt_newLen_of_mkAndPost {s : CecCtxState} {newW : List (BitVec 64)}
    {ht : List (BitVec 32)} {ng ng0 : Bitblast.Ref.Aig} {lhs rhs out : BitVec 32}
    (hInv : StrashInv s newW ht ng)
    (hPost : MkAndPost ng0 ng { toBitVec := lhs } { toBitVec := rhs } { toBitVec := out })
    (hNe : out ≠ cecNone32) :
    (out >>> 1).toNat < s.new_len.toNat := by
  have hLen : s.new_len.toNat = ng.A + 1 + ng.nodes.size := hInv.1.2.2.1
  have hB := (mkAndPost_ok hPost hNe).1
  have hDiv : (out >>> 1).toNat = ({ toBitVec := out } : UInt32).toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

public theorem xor1_ne_cecNone32_of_lt_newLen {s : CecCtxState} {newW : List (BitVec 64)}
    {ht : List (BitVec 32)} {ng : Bitblast.Ref.Aig} {out : BitVec 32}
    (hInv : StrashInv s newW ht ng) (hLt : (out >>> 1).toNat < s.new_len.toNat) :
    (out ^^^ (1 : BitVec 32)) ≠ cecNone32 := by
  have hCap := hInv.1.2.2.2.1
  have hCapB := hInv.1.2.2.2.2.1
  have hMax : cecMaxNodesNat + 4 * cecMaxOutNat < 2 ^ 30 := by decide
  have hSh : ((out ^^^ (1 : BitVec 32)) >>> 1).toNat < 2 ^ 30 := by
    rw [xor1_ushiftRight1]
    omega
  intro hEq
  rw [hEq] at hSh
  have hNone : (cecNone32 >>> 1).toNat = 2 ^ 31 - 1 := by decide
  omega

public theorem decodeLo_encodeGate64 (a b : UInt32) :
    BitVec.setWidth 32 (encodeGate64 a b &&& 4294967295#64) = a.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk64 : k < 64 := by omega
  have hm : (4294967295#64 : BitVec 64).getLsbD k = true := by
    simp only [BitVec.getLsbD_ofNat, hk64, decide_true, Bool.true_and]
    have hN : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
    rw [hN, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, encodeGate64, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, hm, Bool.and_true, hk, hk64, decide_true, Bool.not_true,
    Bool.false_and, Bool.true_and, Bool.or_false]

public theorem decodeHi_encodeGate64 (a b : UInt32) :
    BitVec.setWidth 32 (encodeGate64 a b >>> (32 : Nat)) = b.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk64 : 32 + k < 64 := by omega
  have ha : a.toBitVec.getLsbD (32 + k) = false :=
    BitVec.getLsbD_of_ge a.toBitVec (32 + k) (by omega)
  have hk32 : decide (32 + k < 32) = false := decide_eq_false (by omega)
  have hdk64 : decide (k < 64) = true := decide_eq_true (by omega)
  have hsub : 32 + k - 32 = k := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, encodeGate64,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hk, hk64, hk32, hdk64, hsub, ha,
    decide_true, Bool.not_false, Bool.true_and, Bool.false_or]

public theorem substLit_getElem (sub : List (BitVec 32)) (g : UInt32) {w : BitVec 32}
    (hEq : sub[(g.toBitVec >>> 1).toNat]? = some w) :
    ({ toBitVec := w ^^^ (g.toBitVec &&& 1#32) } : UInt32) =
      Ref.substLit (List.map UInt32.ofBitVec sub).toArray g := by
  have hIdx : (g >>> 1).toNat = (g.toBitVec >>> 1).toNat := rfl
  have hMap : (List.map UInt32.ofBitVec sub)[(g >>> 1).toNat]? =
      some (UInt32.ofBitVec w) := by
    rw [hIdx, List.getElem?_map, hEq]
    rfl
  have hGetD : (List.map UInt32.ofBitVec sub).toArray.getD (g >>> 1).toNat 0 =
      UInt32.ofBitVec w := by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, hMap]
    rfl
  simp only [Ref.substLit, hGetD]
  rfl

public theorem strashInv_set_cur {s : CecCtxState} {newW : List (BitVec 64)}
    {ht : List (BitVec 32)} {ng : Bitblast.Ref.Aig} (h : StrashInv s newW ht ng)
    (c : BitVec 32) : StrashInv { s with cur := c } newW ht ng := h

public theorem substInv_step {sL s1 : CecCtxState} {subL : List (BitVec 32)} {out : BitVec 32}
    (hPres : StrashHdrPreserved sL s1) (hSubst : SubstInv sL subL)
    (hCurLt : sL.cur.toNat < sL.orig_len.toNat) (hMax : sL.orig_len.toNat < cecMaxNodesNat)
    (hOutLt : (out >>> 1).toNat < s1.new_len.toNat) :
    SubstInv { s1 with cur := s1.cur + 1#32 } (subL.set sL.cur.toNat out) := by
  have h1 := hPres.1
  have h2 := hPres.2
  have hCurEq : s1.cur = sL.cur := by rw [← h1]
  have hOrigEq : s1.orig_len = sL.orig_len := by rw [← h1]
  have hPiEq : s1.n_pi = sL.n_pi := by rw [← h1]
  have hPiLe := hSubst.2.1
  have hCeil : cecMaxNodesNat < 2 ^ 32 := by decide
  have hCurAdd : (s1.cur + 1#32).toNat = sL.cur.toNat + 1 := by
    rw [hCurEq, BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hSubCur : sL.cur.toNat < subL.length := by rw [hSubst.1]; exact hCurLt
  have hPiPos : 1 ≤ sL.cur.toNat := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hSubst.1, hOrigEq]
  · rw [hCurAdd, hPiEq]; omega
  · rw [hCurAdd, hOrigEq]; omega
  · rw [List.getElem?_set_ne (by omega)]
    exact hSubst.2.2.2.1
  · intro i hi1 hi2
    rw [hPiEq] at hi2
    rw [List.getElem?_set_ne (by omega)]
    exact hSubst.2.2.2.2.1 i hi1 hi2
  · intro i hi
    rw [hCurAdd] at hi
    by_cases hEq : i = sL.cur.toNat
    · subst hEq
      refine ⟨out, List.getElem?_set_self hSubCur, ?_⟩
      change (out >>> 1).toNat < s1.new_len.toNat
      simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hOutLt
    · rw [List.getElem?_set_ne (Ne.symm hEq)]
      have ⟨v, hv1, hv2⟩ := hSubst.2.2.2.2.2 i (by omega)
      exact ⟨v, hv1, Nat.lt_of_lt_of_le hv2 h2⟩

private theorem array_map_bv32_getD (xs : List (BitVec 32)) {n : Nat} (hn : n < xs.length) :
    (List.map UInt32.ofBitVec xs).toArray.getD n 0 = UInt32.ofBitVec xs[n] := by
  have hLen : n < (List.map UInt32.ofBitVec xs).length := by simpa using hn
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hLen]
  simp

public theorem substOk_step {orig ngL ng1 : Bitblast.Ref.Aig} {subL : List (BitVec 32)}
    {cur : Nat} {gate : UInt32 × UInt32} {lhsNew rhsNew out : BitVec 32}
    (hOkL : Model.SubstOk orig ngL (List.map UInt32.ofBitVec subL).toArray cur)
    (hWf1 : ng1.Wf) (hExt : NgExtends ngL ng1)
    (hCurLt : cur < orig.A + 1 + orig.nodes.size)
    (hMax : orig.A + 1 + orig.nodes.size < cecMaxNodesNat)
    (hGate : orig.nodes[cur - (orig.A + 1)]? = some gate)
    (hB1 : gate.fst.toNat / 2 < cur) (hB2 : gate.snd.toNat / 2 < cur)
    (hLhs : ({ toBitVec := lhsNew } : UInt32) =
      Ref.substLit (List.map UInt32.ofBitVec subL).toArray gate.fst)
    (hRhs : ({ toBitVec := rhsNew } : UInt32) =
      Ref.substLit (List.map UInt32.ofBitVec subL).toArray gate.snd)
    (hMk : MkAndPost ngL ng1 ⟨lhsNew⟩ ⟨rhsNew⟩ ⟨out⟩) (hNe : out ≠ cecNone32) :
    Model.SubstOk orig ng1 (List.map UInt32.ofBitVec (subL.set cur out)).toArray (cur + 1) := by
  have hSubCur : cur < subL.length := by
    have hSz := hOkL.subst_sz
    simp at hSz
    omega
  have hCurGe := hOkL.cur_ge
  have hCeil : cecMaxNodesNat < 2 ^ 30 := by decide
  have h2Cur : 2 * cur < 2 ^ 32 := by omega
  have hMkOk := mkAndPost_ok hMk hNe
  refine ⟨hOkL.orig_wf, hWf1, hExt.1.trans hOkL.atoms_eq, by omega, by omega, ?_, ?_, ?_⟩
  · simpa using hOkL.subst_sz
  · intro n hn
    have hIdx : n < (subL.set cur out).length := by simp; omega
    have hGetD := array_map_bv32_getD (subL.set cur out) hIdx
    by_cases hEq : n = cur
    · subst hEq
      have hSet : (subL.set n out)[n] = out := by simp [List.getElem_set_self]
      rw [hGetD, hSet]
      change ({ toBitVec := out } : UInt32).toNat / 2 < ng1.A + 1 + ng1.nodes.size
      exact hMkOk.1
    · have hLt : n < cur := by omega
      have hSet : (subL.set cur out)[n] = subL[n] := by
        simp [List.getElem_set_ne (Ne.symm hEq)]
      have hOldD := array_map_bv32_getD subL (by omega : n < subL.length)
      rw [hGetD, hSet, ← hOldD]
      have hBd := hOkL.subst_bd n hLt
      rw [← hExt.1] at hBd
      have hSz := hExt.2.1
      omega
  · intro n hn ρ
    have hIdx : n < (subL.set cur out).length := by simp; omega
    have hGetD := array_map_bv32_getD (subL.set cur out) hIdx
    by_cases hEq : n = cur
    · subst hEq
      have hSet : (subL.set n out)[n] = out := by simp [List.getElem_set_self]
      rw [hGetD, hSet]
      have hiLt : n - (orig.A + 1) < orig.nodes.size := by omega
      have hNode : orig.nodes[n - (orig.A + 1)] = gate := by
        have hg := hGate
        rw [Array.getElem?_eq_getElem hiLt, Option.some.injEq] at hg
        exact hg
      have hOrigLhs := Model.substLit_eval hOkL gate.fst
        (by simpa [Nat.shiftRight_eq_div_pow] using hB1) h2Cur ρ
      have hOrigRhs := Model.substLit_eval hOkL gate.snd
        (by simpa [Nat.shiftRight_eq_div_pow] using hB2) h2Cur ρ
      rw [hMkOk.2 ρ, hLhs, hRhs, hOrigLhs, hOrigRhs,
        Model.evalNode_ofNat2_eq h2Cur,
        show n = orig.A + 1 + (n - (orig.A + 1)) by omega,
        Bitblast.Ref.Aig.evalNode_gate hOkL.orig_wf ρ hiLt, hNode]
    · have hLt : n < cur := by omega
      have hSet : (subL.set cur out)[n] = subL[n] := by
        simp [List.getElem_set_ne (Ne.symm hEq)]
      have hOldD := array_map_bv32_getD subL (by omega : n < subL.length)
      rw [hGetD, hSet, ← hOldD]
      have hBd := hOkL.subst_bd n hLt
      have hBdDiv : ((List.map UInt32.ofBitVec subL).toArray.getD n 0).toNat / 2 <
          ngL.A + 1 + ngL.nodes.size := by
        simpa [Nat.shiftRight_eq_div_pow] using hBd
      rw [hExt.2.2 _ hBdDiv ρ, hOkL.subst_ok n hLt ρ]

end LeanQbe.T.Examples.Cec.Proofs.AigStrash
