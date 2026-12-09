module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.Base
public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Proofs.AigStrash.StrashLemmas
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.AigStrash

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Bitblast.Src.Aig

@[expose] public def cecBvHashPairSpec : Spec [i32, i32] [i32] :=
  fun (lhs, rhs, ()) m Q _ => Q (cecHashPairSpecVal lhs rhs, ()) m

public theorem cecBvHashPairSpec_xfree : Spec.XFree cecBvHashPairSpec :=
  fun _ _ _ _ _ h => h

public theorem bv_hash_pair_exact_wp (Γ : Env) :
    ∀ xs m Q X, cecBvHashPairSpec xs m Q X → Func.wp Γ bv_hash_pair_body xs m Q X := by
  rintro ⟨lhs, rhs, ⟨⟩⟩ m Q X hQ
  dsimp only [cecBvHashPairSpec] at hQ
  sym =>
    fsteps

private theorem div2_lt_of_ushift {s : CecCtxState} {ng : Bitblast.Ref.Aig}
    (hLen : s.new_len.toNat = ng.A + 1 + ng.nodes.size)
    {x : BitVec 32} (hx : (x >>> 1).toNat < s.new_len.toNat) :
    ({ toBitVec := x } : UInt32).toNat / 2 < ng.A + 1 + ng.nodes.size := by
  change x.toNat / 2 < ng.A + 1 + ng.nodes.size
  rw [← hLen]
  simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hx

private theorem ht_zero_lt_aig (a b : Nat) : 0 / 2 < a + 1 + b := by omega
private theorem ht_one_lt_aig (a b : Nat) : 1 / 2 < a + 1 + b := by omega
private theorem ht_lt_2p30 {x cap : Nat} (h1 : x < cap)
    (h2 : cap ≤ cecMaxNodesNat + 4 * cecMaxOutNat) : x < 2 ^ 30 := by
  have : cecMaxNodesNat + 4 * cecMaxOutNat < 2 ^ 30 := by decide
  omega
private theorem ht_lt_2p30_le {x len cap : Nat} (h1 : x < len) (h2 : len ≤ cap)
    (h3 : cap ≤ cecMaxNodesNat + 4 * cecMaxOutNat) : x < 2 ^ 30 := by
  have : cecMaxNodesNat + 4 * cecMaxOutNat < 2 ^ 30 := by decide
  omega
private theorem ht_2mul_lt_2p32 {x : Nat} (h : x < 2 ^ 30) : 2 * x < 2 ^ 32 := by omega
private theorem ht_div2_of_shl1 {sh x : Nat} (h : sh = 2 * x) : sh / 2 = x := by omega
private theorem ht_lt_2mul_of_div2 {a n : Nat} (h : a / 2 < n) : a < 2 * n := by omega
private theorem ht_add1_lt_2p32 {x cap : BitVec 32} (h : x.toNat < cap.toNat) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) cap.isLt)
private theorem ht_sub_lt_nodes {ld a sz len : Nat}
    (hpi : a + 1 ≤ ld) (hlt : ld < len) (hlen : len = a + 1 + sz) :
    ld - (a + 1) < sz ∧ ld = a + 1 + (ld - (a + 1)) := by omega
private theorem ht_lt_prev {i n : Nat} (h1 : i < n + 1) (h2 : i ≠ n) : i < n := by omega
private theorem ht_sub_eq_sz {len a sz : Nat} (h : len = a + 1 + sz) : len - (a + 1) = sz := by
  omega
private theorem ht_aig_push_len {len a sz : Nat} (h : len = a + 1 + sz) :
    len + 1 = a + 1 + (sz + 1) := by omega
private theorem ht_nid_gt_npi {npi len a sz : Nat} (h1 : npi = a) (h2 : len = a + 1 + sz) :
    npi < len := by omega
private theorem ht_ne_none_of_lt {x cap : Nat} (h1 : x < cap)
    (h2 : cap ≤ cecMaxNodesNat + 4 * cecMaxOutNat) (h3 : x = 2 ^ 32 - 1) : False := by
  have : cecMaxNodesNat + 4 * cecMaxOutNat < 2 ^ 32 - 1 := by decide
  omega
private theorem ht_lt_2p32_of_lt {x cap : Nat} (h1 : x < cap)
    (h2 : cap ≤ cecMaxNodesNat + 4 * cecMaxOutNat) : x < 2 ^ 32 := by
  have : cecMaxNodesNat + 4 * cecMaxOutNat < 2 ^ 32 := by decide
  omega
private theorem ht_div2_lt_push {sh len a sz : Nat} (h1 : sh = 2 * len) (h2 : len = a + 1 + sz) :
    sh / 2 < a + 1 + (sz + 1) := by omega

public theorem mkAndPost_trivial_zero_l {s : CecCtxState} {newW : List (BitVec 64)}
    {ht : List (BitVec 32)} {ng : Bitblast.Ref.Aig} {rhs : BitVec 32}
    (hInv : StrashInv s newW ht ng) (hR : (rhs >>> 1).toNat < s.new_len.toNat) :
    MkAndPost ng ng ⟨0#32⟩ ⟨rhs⟩ ⟨0#32⟩ := by
  have hLen := hInv.1.2.2.1
  have hZ : ({ toBitVec := 0#32 } : UInt32).toNat / 2 < ng.A + 1 + ng.nodes.size :=
    ht_zero_lt_aig _ _
  refine ⟨hZ, div2_lt_of_ushift hLen hR, fun _ => ⟨hZ, fun ρ => ?_⟩⟩
  change ng.evalLit ρ 0 = (ng.evalLit ρ 0 && ng.evalLit ρ ⟨rhs⟩)
  simp [Bitblast.Ref.Aig.evalLit_zero]

public theorem mkAndPost_trivial_zero_r {s : CecCtxState} {newW : List (BitVec 64)}
    {ht : List (BitVec 32)} {ng : Bitblast.Ref.Aig} {lhs : BitVec 32}
    (hInv : StrashInv s newW ht ng) (hL : (lhs >>> 1).toNat < s.new_len.toNat) :
    MkAndPost ng ng ⟨lhs⟩ ⟨0#32⟩ ⟨0#32⟩ := by
  have hLen := hInv.1.2.2.1
  have hZ : ({ toBitVec := 0#32 } : UInt32).toNat / 2 < ng.A + 1 + ng.nodes.size :=
    ht_zero_lt_aig _ _
  refine ⟨div2_lt_of_ushift hLen hL, hZ, fun _ => ⟨hZ, fun ρ => ?_⟩⟩
  change ng.evalLit ρ 0 = (ng.evalLit ρ ⟨lhs⟩ && ng.evalLit ρ 0)
  simp [Bitblast.Ref.Aig.evalLit_zero]

public theorem mkAndPost_trivial_one_l {s : CecCtxState} {newW : List (BitVec 64)}
    {ht : List (BitVec 32)} {ng : Bitblast.Ref.Aig} {rhs : BitVec 32}
    (hInv : StrashInv s newW ht ng) (hR : (rhs >>> 1).toNat < s.new_len.toNat) :
    MkAndPost ng ng ⟨1#32⟩ ⟨rhs⟩ ⟨rhs⟩ := by
  have hLen := hInv.1.2.2.1
  have hO : ({ toBitVec := 1#32 } : UInt32).toNat / 2 < ng.A + 1 + ng.nodes.size :=
    ht_one_lt_aig _ _
  have hR' := div2_lt_of_ushift hLen hR
  refine ⟨hO, hR', fun _ => ⟨hR', fun ρ => ?_⟩⟩
  change ng.evalLit ρ ⟨rhs⟩ = (ng.evalLit ρ 1 && ng.evalLit ρ ⟨rhs⟩)
  simp [Bitblast.Ref.Aig.evalLit_one]

public theorem mkAndPost_trivial_one_r {s : CecCtxState} {newW : List (BitVec 64)}
    {ht : List (BitVec 32)} {ng : Bitblast.Ref.Aig} {lhs : BitVec 32}
    (hInv : StrashInv s newW ht ng) (hL : (lhs >>> 1).toNat < s.new_len.toNat) :
    MkAndPost ng ng ⟨lhs⟩ ⟨1#32⟩ ⟨lhs⟩ := by
  have hLen := hInv.1.2.2.1
  have hO : ({ toBitVec := 1#32 } : UInt32).toNat / 2 < ng.A + 1 + ng.nodes.size :=
    ht_one_lt_aig _ _
  have hL' := div2_lt_of_ushift hLen hL
  refine ⟨hL', hO, fun _ => ⟨hL', fun ρ => ?_⟩⟩
  change ng.evalLit ρ ⟨lhs⟩ = (ng.evalLit ρ ⟨lhs⟩ && ng.evalLit ρ 1)
  simp [Bitblast.Ref.Aig.evalLit_one]

public theorem mkAndPost_trivial_same {s : CecCtxState} {newW : List (BitVec 64)}
    {ht : List (BitVec 32)} {ng : Bitblast.Ref.Aig} {lhs : BitVec 32}
    (hInv : StrashInv s newW ht ng) (hL : (lhs >>> 1).toNat < s.new_len.toNat) :
    MkAndPost ng ng ⟨lhs⟩ ⟨lhs⟩ ⟨lhs⟩ := by
  have hL' := div2_lt_of_ushift hInv.1.2.2.1 hL
  refine ⟨hL', hL', fun _ => ⟨hL', fun ρ => by simp⟩⟩

public theorem mkAndPost_trivial_compl {s : CecCtxState} {newW : List (BitVec 64)}
    {ht : List (BitVec 32)} {ng : Bitblast.Ref.Aig} {rhs : BitVec 32}
    (hInv : StrashInv s newW ht ng) (hR : (rhs >>> 1).toNat < s.new_len.toNat) :
    MkAndPost ng ng ⟨rhs ^^^ 1#32⟩ ⟨rhs⟩ ⟨0#32⟩ := by
  have hLen := hInv.1.2.2.1
  have hR' := div2_lt_of_ushift hLen hR
  have hZ : ({ toBitVec := 0#32 } : UInt32).toNat / 2 < ng.A + 1 + ng.nodes.size :=
    ht_zero_lt_aig _ _
  have hC : ({ toBitVec := rhs ^^^ 1#32 } : UInt32).toNat / 2 < ng.A + 1 + ng.nodes.size := by
    change (rhs ^^^ 1#32).toNat / 2 < ng.A + 1 + ng.nodes.size
    rw [show (1#32 : BitVec 32) = (1 : BitVec 32) from rfl, xor1_toNat_div2]
    exact hR'
  refine ⟨hC, hR', fun _ => ⟨hZ, fun ρ => ?_⟩⟩
  change ng.evalLit ρ 0 = (ng.evalLit ρ ⟨rhs ^^^ 1#32⟩ && ng.evalLit ρ ⟨rhs⟩)
  rw [Bitblast.Ref.Aig.evalLit_zero, show (1#32 : BitVec 32) = (1 : BitVec 32) from rfl,
    evalLit_xor1]
  simp

public theorem bv32_ge2_of_ne01 {x : BitVec 32} (h0 : x ≠ 0#32) (h1 : x ≠ 1#32) :
    2 ≤ x.toNat := by
  by_cases h : 2 ≤ x.toNat
  · exact h
  · have hCases : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases hCases with hx0 | hx1
    · exact False.elim (h0 (BitVec.eq_of_toNat_eq hx0))
    · exact False.elim (h1 (BitVec.eq_of_toNat_eq hx1))

public theorem xor1_ne_comm {a b : BitVec 32} (h : a ≠ b ^^^ 1#32) : b ≠ a ^^^ 1#32 := by
  intro hb
  apply h
  rw [hb, BitVec.xor_assoc, show (1#32 : BitVec 32) ^^^ 1#32 = 0#32 by decide, BitVec.xor_zero]

public theorem and_pow2_sub_one_toNat (x cap : BitVec 32) (hk : ∃ k, cap.toNat = 2 ^ k)
    (hPos : 0 < cap.toNat) : (x &&& (cap - 1#32)).toNat = x.toNat % cap.toNat := by
  rcases hk with ⟨k, hCap⟩
  have hSub : (cap - 1#32).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub_of_le
      (BitVec.le_def.mpr (by rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega)),
      hCap, show (1#32 : BitVec 32).toNat = 1 from rfl]
  rw [BitVec.toNat_and, hSub, hCap, Nat.and_two_pow_sub_one_eq_mod]

public theorem probe_slot_step {start slot cap probe : BitVec 32}
    (hk : ∃ k, cap.toNat = 2 ^ k) (h16 : 16 ≤ cap.toNat) (hCap : cap.toNat ≤ 268435456)
    (hProbe : probe.toNat < cap.toNat)
    (hMod : (start.toNat + probe.toNat) % cap.toNat = slot.toNat) :
    ((slot + 1#32) &&& (cap - 1#32)).toNat =
      (start.toNat + (probe.toNat + 1)) % cap.toNat ∧
      (probe + 1#32).toNat = probe.toNat + 1 := by
  have hSlotLt : slot.toNat < cap.toNat := by rw [← hMod]; exact Nat.mod_lt _ (by omega)
  have hSlotAdd : (slot + 1#32).toNat = slot.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hProbeAdd : (probe + 1#32).toNat = probe.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, hProbeAdd⟩
  rw [and_pow2_sub_one_toNat _ _ hk (by omega), hSlotAdd, ← hMod, Nat.mod_add_mod, Nat.add_assoc]

public theorem decodeGate64_encode (a b : UInt32) :
    decodeGate64 (encodeGate64 a b) = (a, b) := by
  have hFst : BitVec.truncate 32 (encodeGate64 a b) = a.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk64 : k < 64 := by omega
    simp only [BitVec.getLsbD_setWidth, encodeGate64, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, hk, hk64, decide_true, Bool.not_true, Bool.false_and,
      Bool.true_and, Bool.or_false]
  have hSnd : BitVec.truncate 32 (encodeGate64 a b >>> 32) = b.toBitVec :=
    decodeHi_encodeGate64 a b
  exact Prod.ext (UInt32.eq_of_toBitVec_eq hFst) (UInt32.eq_of_toBitVec_eq hSnd)

public theorem mul2_eq_shl1 (x : BitVec 32) : x * 2#32 = x <<< 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [show (x <<< 1#32) = (x <<< (1 : Nat)) from rfl, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    show (2#32 : BitVec 32).toNat = 2 from rfl, Nat.shiftLeft_eq, Nat.pow_one]

public theorem shl1_toNat_eq {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (x <<< 1#32).toNat = 2 * x.toNat ∧ (x <<< 1#32) ≠ cecNone32 := by
  have hTo : (x <<< 1#32).toNat = 2 * x.toNat := by
    rw [show (x <<< 1#32) = (x <<< (1 : Nat)) from rfl, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨hTo, ?_⟩
  intro hEq
  rw [hEq] at hTo
  have hNone : cecNone32.toNat = 2 ^ 32 - 1 := by decide
  omega

public theorem mkAndPost_hit {s : CecCtxState} {newW : List (BitVec 64)} {ht : List (BitVec 32)}
    {ng : Bitblast.Ref.Aig} {a b lhs rhs ld : BitVec 32}
    (hInv : StrashInv s newW ht ng)
    (hNpi : s.n_pi.toNat < ld.toNat) (hLt : ld.toNat < s.new_len.toNat)
    (hWord : newW[ld.toNat]? = some (encodeGate64 ⟨a⟩ ⟨b⟩))
    (hLhs : (lhs >>> 1).toNat < s.new_len.toNat) (hRhs : (rhs >>> 1).toNat < s.new_len.toNat)
    (hEv : ∀ ρ, (ng.evalLit ρ ⟨a⟩ && ng.evalLit ρ ⟨b⟩) =
      (ng.evalLit ρ ⟨lhs⟩ && ng.evalLit ρ ⟨rhs⟩)) :
    (ld <<< 1#32) ≠ cecNone32 ∧ MkAndPost ng ng ⟨lhs⟩ ⟨rhs⟩ ⟨ld <<< 1#32⟩ := by
  rcases hInv.1 with ⟨hWf, hNpiEq, hLen, hCap, hCapB, _, hGates⟩
  have hPi : ng.A + 1 ≤ ld.toNat := Nat.succ_le_of_lt (hNpiEq ▸ hNpi)
  have hLd30 : ld.toNat < 2 ^ 30 := ht_lt_2p30_le hLt hCap hCapB
  have ⟨hSh, hNe⟩ := shl1_toNat_eq hLd30
  have ⟨gate, hGate, hGateW, _, _⟩ := hGates ld.toNat hPi hLt
  rw [hWord, Option.some.injEq] at hGateW
  have hDec := congrArg decodeGate64 hGateW
  rw [decodeGate64_encode, decodeGate64_encode] at hDec
  have hA : gate.fst = ⟨a⟩ := congrArg Prod.fst hDec.symm
  have hB : gate.snd = ⟨b⟩ := congrArg Prod.snd hDec.symm
  refine ⟨hNe, div2_lt_of_ushift hLen hLhs, div2_lt_of_ushift hLen hRhs, fun _ => ?_⟩
  have hLdDiv : ({ toBitVec := ld <<< 1#32 } : UInt32).toNat / 2 = ld.toNat :=
    ht_div2_of_shl1 hSh
  refine ⟨hLdDiv.symm ▸ (hLen ▸ hLt), fun ρ => ?_⟩
  have ⟨hiLt, hSum⟩ := ht_sub_lt_nodes hPi hLt hLen
  have hNode : ng.nodes[ld.toNat - (ng.A + 1)] = gate := by
    have hg := hGate
    rw [Array.getElem?_eq_getElem hiLt, Option.some.injEq] at hg
    exact hg
  have h2Ld : 2 * ld.toNat < 2 ^ 32 := ht_2mul_lt_2p32 hLd30
  have hLitEq : ({ toBitVec := ld <<< 1#32 } : UInt32) = UInt32.ofNat (2 * ld.toNat) := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (ld <<< 1#32).toNat = (2 * ld.toNat) % 2 ^ 32
    rw [hSh, Nat.mod_eq_of_lt h2Ld]
  rw [hLitEq, Model.evalNode_ofNat2_eq h2Ld, hSum,
    Bitblast.Ref.Aig.evalNode_gate hWf ρ hiLt, hNode, hA, hB, hEv ρ]

public theorem aig_le_push (ng : Bitblast.Ref.Aig) (e : UInt32 × UInt32) :
    ng ≤ { ng with nodes := ng.nodes.push e } := by
  refine ⟨rfl, by simp, fun i hi => ?_⟩
  rw [Array.getElem?_push_lt hi]

public theorem ngExtends_push {ng : Bitblast.Ref.Aig} (a b : BitVec 32)
    (_hLen : ng.A + 1 + ng.nodes.size < 2 ^ 30) :
    NgExtends ng { ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) } := by
  refine ⟨rfl, by simp, fun l hl ρ => ?_⟩
  exact Bitblast.Ref.Aig.evalLit_extend (aig_le_push ng (⟨a⟩, ⟨b⟩)) (ht_lt_2mul_of_div2 hl)

public theorem newAigInv_push {s : CecCtxState} {newW : List (BitVec 64)} {ng : Bitblast.Ref.Aig}
    {a b : BitVec 32} (hNew : NewAigInv s newW ng) (hLtCap : s.new_len.toNat < s.new_cap.toNat)
    (ha2 : 2 ≤ a.toNat) (hb2 : 2 ≤ b.toNat) (hab : a.toNat ≤ b.toNat)
    (haLen : (a >>> 1).toNat < s.new_len.toNat) (hbLen : (b >>> 1).toNat < s.new_len.toNat) :
    NewAigInv { s with new_len := s.new_len + 1#32 }
      (newW.set s.new_len.toNat (encodeGate64 ⟨a⟩ ⟨b⟩))
      { ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) } := by
  rcases hNew with ⟨hWf0, hNpiEq, hSz, hLeCap, hCapB, hNewWLen, hGates⟩
  have hAdd : (s.new_len + 1#32).toNat = s.new_len.toNat + 1 := ht_add1_lt_2p32 hLtCap
  have haDiv : a.toNat / 2 < s.new_len.toNat := by
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using haLen
  have hbDiv : b.toNat / 2 < s.new_len.toNat := by
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hbLen
  have hWf : ({ ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) } : Bitblast.Ref.Aig).Wf := by
    intro i hi
    simp only [Array.size_push] at hi
    by_cases hEq : i = ng.nodes.size
    · subst hEq
      simp only [Array.getElem_push_eq]
      change (a.toNat >>> 1) < ng.A + 1 + ng.nodes.size ∧
        (b.toNat >>> 1) < ng.A + 1 + ng.nodes.size
      simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      exact ⟨hSz ▸ haDiv, hSz ▸ hbDiv⟩
    · have hi' : i < ng.nodes.size := ht_lt_prev hi hEq
      simp only [Array.getElem_push_lt hi']
      exact hWf0 i hi'
  refine ⟨hWf, hNpiEq, ?_, ?_, hCapB, by simp [hNewWLen], ?_⟩
  · rw [hAdd, Array.size_push]; exact ht_aig_push_len hSz
  · rw [hAdd]; exact Nat.succ_le_of_lt hLtCap
  · intro i hi1 hi2
    rw [hAdd] at hi2
    dsimp only at hi1 hi2 ⊢
    by_cases hEq : i = s.new_len.toNat
    · subst hEq
      rw [ht_sub_eq_sz hSz, Array.getElem?_push_size]
      refine ⟨(⟨a⟩, ⟨b⟩), rfl, List.getElem?_set_self (hNewWLen.symm ▸ hLtCap),
        ha2, hb2, hab, haDiv, hbDiv⟩
    · have hiLt : i < s.new_len.toNat := ht_lt_prev hi2 hEq
      have hIdx : i - (ng.A + 1) < ng.nodes.size := (ht_sub_lt_nodes hi1 hiLt hSz).1
      have ⟨gate, hG1, hG2, hG3, hG4, hG5, hG6, hG7⟩ := hGates i hi1 hiLt
      rw [Array.getElem?_push_lt hIdx, List.getElem?_set_ne (Ne.symm hEq)]
      rw [Array.getElem?_eq_getElem hIdx] at hG1
      exact ⟨gate, hG1, hG2, hG3, hG4, hG5, hG6, hG7⟩

private theorem probe_step_ne_slot {start t probe cap : Nat} (hCap : 0 < cap)
    (ht : t < probe) (hp : probe < cap) :
    (start + t) % cap ≠ (start + probe) % cap := by
  intro hEq
  have hdPos : 0 < probe - t := by omega
  have hdLt : probe - t < cap := by omega
  have h1 : (start + probe) % cap = ((start + t) % cap + (probe - t)) % cap := by
    rw [show start + probe = start + t + (probe - t) by omega,
      Nat.add_mod (start + t) (probe - t) cap, Nat.mod_eq_of_lt hdLt]
  rw [hEq] at h1
  have hxLt : (start + probe) % cap < cap := Nat.mod_lt _ hCap
  generalize (start + probe) % cap = x at h1 hxLt
  by_cases hSum : x + (probe - t) < cap
  · rw [Nat.mod_eq_of_lt hSum] at h1
    omega
  · have hGe : cap ≤ x + (probe - t) := by omega
    have hLt2 : x + (probe - t) - cap < cap := by omega
    rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt hLt2] at h1
    omega

public theorem htInv_insert {s : CecCtxState} {newW : List (BitVec 64)} {ht : List (BitVec 32)}
    {ng : Bitblast.Ref.Aig} {a b slot probe : BitVec 32}
    (hNew : NewAigInv s newW ng) (hHt : HtInv s newW ht)
    (hLtCap : s.new_len.toNat < s.new_cap.toNat) (hSlotLt : slot.toNat < s.ht_cap.toNat)
    (hEmpty : ht[slot.toNat]? = some cecNone32) (hProbeLt : probe.toNat < s.ht_cap.toNat)
    (hMod : ((cecHashPairSpecVal a b).toNat % s.ht_cap.toNat + probe.toNat) % s.ht_cap.toNat =
      slot.toNat)
    (hChain : ∀ t < probe.toNat, ∃ e,
      ht[((cecHashPairSpecVal a b).toNat % s.ht_cap.toNat + t) % s.ht_cap.toNat]? = some e ∧
        e ≠ cecNone32) :
    HtInv { s with new_len := s.new_len + 1#32 }
      (newW.set s.new_len.toNat (encodeGate64 ⟨a⟩ ⟨b⟩))
      (ht.set slot.toNat s.new_len) := by
  rcases hNew with ⟨_, hNpiEq, hLenEq, _, hCapB, hNewWLen, _⟩
  rcases hHt with ⟨hHtLen, hCap16, hCapMax, hCapPow, hDouble, hSlotSpec, hUniq, hSurj, hProbeInv⟩
  have hNoneToNat : cecNone32.toNat = 2 ^ 32 - 1 := by decide
  have hAdd : (s.new_len + 1#32).toNat = s.new_len.toNat + 1 := ht_add1_lt_2p32 hLtCap
  have hNidGt : s.n_pi.toNat < s.new_len.toNat := ht_nid_gt_npi hNpiEq hLenEq
  have hNidNeNone : s.new_len ≠ cecNone32 := fun hEq =>
    ht_ne_none_of_lt hLtCap hCapB ((congrArg BitVec.toNat hEq).trans hNoneToNat)
  have hSlotHtLen : slot.toNat < ht.length := hHtLen.symm ▸ hSlotLt
  have hCapPos : 0 < s.ht_cap.toNat := Nat.lt_of_lt_of_le (by decide) hCap16
  refine ⟨by simp [hHtLen], hCap16, hCapMax, hCapPow, hDouble, ?_, ?_, ?_, ?_⟩
  · intro sl hsl
    by_cases hEq : sl = slot.toNat
    · subst hEq
      rw [List.getElem?_set_self hSlotHtLen]
      exact Or.inr ⟨hNidGt, hAdd.symm ▸ Nat.lt_succ_self _⟩
    · rw [List.getElem?_set_ne (Ne.symm hEq)]
      have hm := hSlotSpec sl hsl
      cases hGet : ht[sl]? with
      | none => rw [hGet] at hm; exact False.elim hm
      | some idx =>
        rw [hGet] at hm
        rcases hm with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, hAdd.symm ▸ Nat.lt_succ_of_lt h2⟩
  · intro i j hi hj hne idx hGi hNon
    by_cases hiS : i = slot.toNat
    · subst hiS
      rw [List.getElem?_set_self hSlotHtLen, Option.some.injEq] at hGi
      subst hGi
      rw [List.getElem?_set_ne hne]
      intro hGj
      have hm := hSlotSpec j hj
      rw [hGj] at hm
      rcases hm with hEqNone | ⟨_, hLtOld⟩
      · exact hNidNeNone hEqNone
      · exact Nat.lt_irrefl _ hLtOld
    · by_cases hjS : j = slot.toNat
      · subst hjS
        rw [List.getElem?_set_ne (Ne.symm hiS)] at hGi
        rw [List.getElem?_set_self hSlotHtLen]
        intro hEq
        rw [Option.some.injEq] at hEq
        have hm := hSlotSpec i hi
        rw [hGi] at hm
        rcases hm with hEqNone | ⟨_, hLtOld⟩
        · exact hNon hEqNone
        · rw [← hEq] at hLtOld
          exact Nat.lt_irrefl _ hLtOld
      · rw [List.getElem?_set_ne (Ne.symm hiS)] at hGi
        rw [List.getElem?_set_ne (Ne.symm hjS)]
        exact hUniq i j hi hj hne idx hGi hNon
  · intro nid hnid1 hnid2
    rw [hAdd] at hnid2
    by_cases hEq : nid = s.new_len.toNat
    · subst hEq
      refine ⟨slot.toNat, hSlotLt, ?_⟩
      rw [List.getElem?_set_self hSlotHtLen,
        show BitVec.ofNat 32 s.new_len.toNat = s.new_len from BitVec.eq_of_toNat_eq (by simp)]
    · have hnidLt : nid < s.new_len.toNat := ht_lt_prev hnid2 hEq
      have ⟨sl, hsl, hSlGet⟩ := hSurj nid hnid1 hnidLt
      have hNeSl : slot.toNat ≠ sl := by
        intro hSEq
        subst hSEq
        rw [hEmpty, Option.some.injEq] at hSlGet
        have h1 := congrArg BitVec.toNat hSlGet
        rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (ht_lt_2p32_of_lt (Nat.lt_trans hnidLt hLtCap) hCapB),
          hNoneToNat] at h1
        exact ht_ne_none_of_lt (Nat.lt_trans hnidLt hLtCap) hCapB h1.symm
      refine ⟨sl, hsl, ?_⟩
      rw [List.getElem?_set_ne hNeSl]
      exact hSlGet
  · intro sl idx hsl hGet hNon
    by_cases hEq : sl = slot.toNat
    · subst hEq
      rw [List.getElem?_set_self hSlotHtLen, Option.some.injEq] at hGet
      subst hGet
      refine ⟨encodeGate64 ⟨a⟩ ⟨b⟩,
        List.getElem?_set_self (hNewWLen.symm ▸ hLtCap), ?_⟩
      rw [decodeGate64_encode]
      refine ⟨probe.toNat, hProbeLt, hMod, fun t ht_lt => ?_⟩
      have hNeT : ((cecHashPairSpecVal a b).toNat % s.ht_cap.toNat + t) % s.ht_cap.toNat ≠
          slot.toNat := by
        rw [← hMod]
        exact probe_step_ne_slot (start := (cecHashPairSpecVal a b).toNat % s.ht_cap.toNat)
          hCapPos ht_lt hProbeLt
      rw [List.getElem?_set_ne hNeT.symm]
      exact hChain t ht_lt
    · rw [List.getElem?_set_ne (Ne.symm hEq)] at hGet
      have hm := hSlotSpec sl hsl
      rw [hGet] at hm
      rcases hm with hBad | ⟨_, hIdxLt⟩
      · exact absurd hBad hNon
      have ⟨w, hw, hwRest⟩ := hProbeInv sl idx hsl hGet hNon
      refine ⟨w, ?_, ?_⟩
      · rw [List.getElem?_set_ne (Nat.ne_of_gt hIdxLt)]; exact hw
      · dsimp only [decodeGate64] at hwRest ⊢
        rcases hwRest with ⟨steps, hStLt, hStMod, hStChain⟩
        refine ⟨steps, hStLt, hStMod, fun t ht_lt => ?_⟩
        have ⟨e, heGet, heNon⟩ := hStChain t ht_lt
        have hNeT : slot.toNat ≠ ((cecHashPairSpecVal
            ({ toBitVec := BitVec.truncate 32 w } : UInt32).toBitVec
            ({ toBitVec := BitVec.truncate 32 (w >>> 32) } : UInt32).toBitVec).toNat %
            s.ht_cap.toNat + t) % s.ht_cap.toNat := by
          intro hSEq
          rw [← hSEq, hEmpty, Option.some.injEq] at heGet
          exact heNon heGet.symm
        rw [List.getElem?_set_ne hNeT]
        exact ⟨e, heGet, heNon⟩

public theorem mkAndPost_push {s : CecCtxState} {newW : List (BitVec 64)} {ng : Bitblast.Ref.Aig}
    {a b lhs rhs : BitVec 32} (hNew : NewAigInv s newW ng)
    (hLtCap : s.new_len.toNat < s.new_cap.toNat)
    (hLhs : (lhs >>> 1).toNat < s.new_len.toNat) (hRhs : (rhs >>> 1).toNat < s.new_len.toNat)
    (haLen : (a >>> 1).toNat < s.new_len.toNat) (hbLen : (b >>> 1).toNat < s.new_len.toNat)
    (hEv : ∀ ρ, (ng.evalLit ρ ⟨a⟩ && ng.evalLit ρ ⟨b⟩) =
      (ng.evalLit ρ ⟨lhs⟩ && ng.evalLit ρ ⟨rhs⟩)) :
    (s.new_len <<< 1#32) ≠ cecNone32 ∧
      MkAndPost ng { ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) }
        ⟨lhs⟩ ⟨rhs⟩ ⟨s.new_len <<< 1#32⟩ := by
  rcases hNew with ⟨hWf0, _, hLen, _, hCapB, _, _⟩
  have hLen30 : s.new_len.toNat < 2 ^ 30 := ht_lt_2p30 hLtCap hCapB
  have ⟨hSh, hNe⟩ := shl1_toNat_eq hLen30
  have haDiv0 : a.toNat / 2 < s.new_len.toNat := by
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using haLen
  have hbDiv0 : b.toNat / 2 < s.new_len.toNat := by
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hbLen
  refine ⟨hNe, div2_lt_of_ushift hLen hLhs, div2_lt_of_ushift hLen hRhs, fun _ => ?_⟩
  have hWf' : ({ ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) } : Bitblast.Ref.Aig).Wf := by
    intro i hi
    simp only [Array.size_push] at hi
    by_cases hEq : i = ng.nodes.size
    · subst hEq
      simp only [Array.getElem_push_eq]
      change (a.toNat >>> 1) < ng.A + 1 + ng.nodes.size ∧
        (b.toNat >>> 1) < ng.A + 1 + ng.nodes.size
      simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      exact ⟨hLen ▸ haDiv0, hLen ▸ hbDiv0⟩
    · have hi' : i < ng.nodes.size := ht_lt_prev hi hEq
      simp only [Array.getElem_push_lt hi']
      exact hWf0 i hi'
  have h2Len : 2 * s.new_len.toNat < 2 ^ 32 := ht_2mul_lt_2p32 hLen30
  have hLitEq : ({ toBitVec := s.new_len <<< 1#32 } : UInt32) =
      UInt32.ofNat (2 * s.new_len.toNat) := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (s.new_len <<< 1#32).toNat = (2 * s.new_len.toNat) % 2 ^ 32
    rw [hSh, Nat.mod_eq_of_lt h2Len]
  have hDiv : ({ toBitVec := s.new_len <<< 1#32 } : UInt32).toNat / 2 <
      ({ ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) } : Bitblast.Ref.Aig).A + 1 +
        ({ ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) } : Bitblast.Ref.Aig).nodes.size := by
    simp only [Array.size_push]
    exact ht_div2_lt_push hSh hLen
  refine ⟨hDiv, fun ρ => ?_⟩
  have hNode :
      ({ ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) } : Bitblast.Ref.Aig).nodes[ng.nodes.size] =
      (⟨a⟩, ⟨b⟩) := Array.getElem_push_eq
  have hiLt : ng.nodes.size <
      ({ ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) } : Bitblast.Ref.Aig).nodes.size := by simp
  have hExt := aig_le_push ng (⟨a⟩, ⟨b⟩)
  have haDiv : ({ toBitVec := a } : UInt32).toNat < 2 * (ng.A + 1 + ng.nodes.size) :=
    ht_lt_2mul_of_div2 (hLen ▸ haDiv0)
  have hbDiv : ({ toBitVec := b } : UInt32).toNat < 2 * (ng.A + 1 + ng.nodes.size) :=
    ht_lt_2mul_of_div2 (hLen ▸ hbDiv0)
  rw [hLitEq, Model.evalNode_ofNat2_eq h2Len, hLen,
    Bitblast.Ref.Aig.evalNode_gate hWf' ρ hiLt, hNode,
    Bitblast.Ref.Aig.evalLit_extend hExt haDiv,
    Bitblast.Ref.Aig.evalLit_extend hExt hbDiv, hEv ρ]

end LeanQbe.T.Examples.Cec.Proofs.AigStrash