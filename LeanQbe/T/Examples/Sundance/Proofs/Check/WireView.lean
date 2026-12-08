/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireCert
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.StateLens
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared FrameCalc Wire Views & Group Combinators (`Sundance/Proofs/Check/WireView.lean`)

Reusable `<= std3` WP proof helpers shared across `Rules`, `SubCcLfk`, `SubBvpLrat`, and
`sundance_check_bytes`:
- Beta-reduced `wp_join_grp`, `wp_join_grp_mem`, `wp_ret_bool_grp` (zero `Blocks.get` WHNF).
- Bit-field extraction lemmas (`rd32Bv64_and_65535_toNat`, `rd32Bv64_shr16_toNat`,
  `rd32Bv64_shr8_toNat`, `rd32Bv64_and_255_toNat`, `u16_eq_of_toNat`, `u32_eq_of_toNat`).
- `ProbWireView` and `CertWireView` bundling decoded wire offsets, bounds, and record lookups.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Proofs.Lib

@[expose] public section

/-- Decoded `PROB` wire layout, header counts, section bounds, and element lookup equations. -/
structure ProbWireView (probBytes : List UInt8) (prob : SundanceProb) : Prop where
  hdr_eq : probHdrFromBs probBytes = prob.hdr
  len_lt : probBytes.length < 2 ^ 60
  len_64 : 64 ≤ probBytes.length
  nNodes_lt : prob.nodes.size < 2 ^ 32
  nSorts_eq : (rd32Bs probBytes 8).toNat = prob.sorts.size
  nSyms_eq : (rd32Bs probBytes 12).toNat = prob.syms.size
  nNodes_eq : (rd32Bs probBytes 16).toNat = prob.nodes.size
  nPool_eq : (rd32Bs probBytes 20).toNat = prob.pool.size
  nLit_eq : (rd32Bs probBytes 24).toNat = prob.lits.size
  nAsserts_eq : (rd32Bs probBytes 28).toNat = prob.asserts.size
  nDt_eq : (rd32Bs probBytes 36).toNat = prob.dtRaw.size
  sort_bound : prob.hdr.layout.sortOff + 16 * prob.sorts.size ≤ probBytes.length
  sym_bound : prob.hdr.layout.symOff + 16 * prob.syms.size ≤ probBytes.length
  node_bound : prob.hdr.layout.nodeOff + 16 * prob.nodes.size ≤ probBytes.length
  pool_bound : prob.hdr.layout.poolOff + 4 * prob.pool.size ≤ probBytes.length
  lit_bound : prob.hdr.layout.litOff + 8 * prob.lits.size ≤ probBytes.length
  assert_bound : prob.hdr.layout.assertOff + 4 * prob.asserts.size ≤ probBytes.length
  dt_bound : prob.hdr.layout.dtOff + 4 * prob.dtRaw.size ≤ probBytes.length
  sort_get : ∀ s < prob.sorts.size, ∃ sr, prob.sorts[s]? = some sr ∧
    sr.kind.toUInt32 = rd32Bs probBytes (prob.hdr.layout.sortOff + 16 * s + 4) ∧
    sr.a = rd32Bs probBytes (prob.hdr.layout.sortOff + 16 * s + 8)
  sym_get : ∀ s < prob.syms.size, ∃ sym, prob.syms[s]? = some sym ∧
    sym.kind.toUInt8 = (rd32Bs probBytes (prob.hdr.layout.symOff + 16 * s + 4)).toUInt8 ∧
    sym.arity = rd32Bs probBytes (prob.hdr.layout.symOff + 16 * s + 4) >>> 8 ∧
    sym.retSort = rd32Bs probBytes (prob.hdr.layout.symOff + 16 * s + 8) ∧
    sym.argPoolOff = rd32Bs probBytes (prob.hdr.layout.symOff + 16 * s + 12)
  node_get : ∀ id < prob.nodes.size, ∃ nd, prob.nodes[id]? = some nd ∧
    nd.a0 = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id) ∧
    nd.a1 = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id + 4) ∧
    nd.op = (rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id + 8)).toUInt16 ∧
    nd.ar.toUInt16 = (rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id + 8) >>> 16).toUInt16 ∧
    nd.sortId = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id + 12)
  pool_get : ∀ p < prob.pool.size,
    prob.pool[p]? = some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * p))
  lit_get : ∀ l < prob.lits.size,
    prob.lits[l]? = some (rd64Bs probBytes (prob.hdr.layout.litOff + 8 * l))
  assert_get : ∀ a < prob.asserts.size,
    prob.asserts[a]? = some (rd32Bs probBytes (prob.hdr.layout.assertOff + 4 * a))
  dt_get : ∀ d < prob.dtRaw.size,
    prob.dtRaw[d]? = some (rd32Bs probBytes (prob.hdr.layout.dtOff + 4 * d))

/-- Decoded `CERT` wire layout, header counts, and section bounds. -/
structure CertWireView (certBytes : List UInt8) (cert : SundanceCert) : Prop where
  hdr_eq : certHdrFromBs certBytes = cert.hdr
  len_lt : certBytes.length < 2 ^ 60
  len_64 : 64 ≤ certBytes.length
  nSteps_eq : (rd32Bs certBytes 28).toNat = cert.steps.size
  stepWords_eq : (rd32Bs certBytes 32).toNat = cert.hdr.stepWords.toNat
  auxBytes_eq : (rd32Bs certBytes 44).toNat = cert.hdr.auxBytes.toNat
  step_bound : cert.hdr.layout.stepOff + 4 * cert.hdr.stepWords.toNat ≤ certBytes.length
  aux_bound : cert.hdr.layout.auxOff + cert.hdr.auxBytes.toNat ≤ certBytes.length
  step_le_aux : cert.hdr.layout.stepOff + 4 * cert.hdr.stepWords.toNat ≤ cert.hdr.layout.auxOff
  steps_size_lt : cert.steps.size < 2 ^ 30

end -- @[expose] public section

public section

/-- Beta-reduced single-block `wp_join_group` (avoids `Blocks.get` WHNF blowup). -/
theorem wp_join_grp {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hBody : ∀ xs m', P xs m' → wp Γ Q X (body xs) m')
    (hEntry : ∀ (J : Cont ts), (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m :=
  wp_join_group P (fun _ xs m' h => hBody xs m' h) hEntry

/-- Memory-preserving single-block `wp_join_group` (avoids `Blocks.get` WHNF blowup). -/
theorem wp_join_grp_mem {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hBody : ∀ xs, P xs → wp Γ Q X (body xs) m)
    (hEntry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m :=
  wp_join_group (fun xs m' => m' = m ∧ P xs) (fun _ xs _m' ⟨hm', hP⟩ => hm' ▸ hBody xs hP)
    (fun J hJ => hEntry J (fun xs hP => hJ xs m ⟨rfl, hP⟩))

/-- Zero-cost combinator for C0 ternary `return (...) ? a : b;` compiled as a 1-block `.group`. -/
theorem wp_ret_val_grp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hEntry : ∀ (J : Cont [i64]), (∀ v, Q (v, ()) m → J (v, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil) entry) m :=
  wp_join_grp_mem (fun (v, ()) => Q (v, ()) m) (fun (_, ()) hv => hv)
    (fun J hJ => hEntry J (fun v hv => hJ (v, ()) hv))

theorem u16_eq_of_toNat {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_ofNat_toNat {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem bv64_and_u32_toNat (x : BitVec 64) :
    (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

theorem bv64_shr32_toNat (x : BitVec 64) :
    (x >>> (32 : BitVec 64)).toNat = x.toNat / 2 ^ 32 := by
  change (x >>> (32 : Nat)).toNat = x.toNat / 2 ^ 32
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv64_pack32_toNat {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| (b <<< (32 : BitVec 64))).toNat % 2 ^ 32 = a.toNat ∧
    (a ||| (b <<< (32 : BitVec 64))).toNat / 2 ^ 32 = b.toNat := by
  have hor : (a ||| (b <<< (32 : BitVec 64))).toNat = 2 ^ 32 * b.toNat + a.toNat := by
    change (a ||| (b <<< (32 : Nat))).toNat = 2 ^ 32 * b.toNat + a.toNat
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b.toNat * 2 ^ 32 < 2 ^ 64)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add (b_lt := ha), Nat.testBit_mul_two_pow]
    by_cases hi : i < 32
    · simp [hi, show ¬ 32 ≤ i by omega]
    · have hle : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      simp [hi, show 32 ≤ i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hle)]
  rw [hor]
  exact ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha],
    by rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt ha, Nat.add_zero]⟩

theorem rd32Bv64_and_65535_toNat (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off &&& 65535#64).toNat = (rd32Bs bs off).toUInt16.toNat := by
  rw [BitVec.toNat_and, rd32Bv64_toNat]
  change (rd32Bs bs off).toNat &&& (2 ^ 16 - 1) = (rd32Bs bs off).toNat % 2 ^ 16
  exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem rd32Bv64_and_255_toNat (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off &&& 255#64).toNat = (rd32Bs bs off).toUInt8.toNat := by
  rw [BitVec.toNat_and, rd32Bv64_toNat]
  change (rd32Bs bs off).toNat &&& (2 ^ 8 - 1) = (rd32Bs bs off).toNat % 2 ^ 8
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem rd32Bv64_shr16_toNat (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off >>> (16 : BitVec 64)).toNat = ((rd32Bs bs off) >>> 16).toUInt16.toNat := by
  have hlt : (rd32Bs bs off).toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  change (rd32Bv64 bs off >>> (16 : Nat)).toNat = _
  rw [BitVec.toNat_ushiftRight, rd32Bv64_toNat,
      Nat.shiftRight_eq_div_pow, UInt32.toNat_toUInt16, UInt32.toNat_shiftRight]
  have h1 : (rd32Bs bs off).toNat >>> ((16 : UInt32).toNat % 32) =
      (rd32Bs bs off).toNat / 2 ^ 16 := by
    rw [show (16 : UInt32).toNat % 32 = 16 by decide, Nat.shiftRight_eq_div_pow]
  rw [h1, Nat.mod_eq_of_lt (by omega)]

theorem rd32Bv64_shr8_toNat (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off >>> (8 : BitVec 64)).toNat = ((rd32Bs bs off) >>> 8).toNat := by
  change (rd32Bv64 bs off >>> (8 : Nat)).toNat = _
  rw [BitVec.toNat_ushiftRight, rd32Bv64_toNat,
      Nat.shiftRight_eq_div_pow, UInt32.toNat_shiftRight]
  rw [show (8 : UInt32).toNat % 32 = 8 by decide, Nat.shiftRight_eq_div_pow]

theorem sortKind_of_toNat {k : SortKind} {n : Nat} (h : k.toUInt32.toNat = n) :
    (n = 0 → k = .bool) ∧ (n = 1 → k = .int) ∧ (n = 2 → k = .real) ∧
    (n = 3 → k = .bv) ∧ (n = 9 → k = .dt) := by
  cases k <;> simp [SortKind.toUInt32] at h <;> subst h <;> decide

theorem arityCode_of_toNat {a : ArityCode} {n : Nat} (h : a.toUInt16.toNat = n) :
    (n = 0 → a = .inline0) ∧ (n = 1 → a = .inline1) ∧ (n = 2 → a = .inline2) ∧
    (n = 3 → a = .pooled) ∧ (n = 4 → a = .literal) ∧ (n = 5 → a = .symRef) ∧
    (n = 6 → a = .symApp) := by
  cases a <;> simp [ArityCode.toUInt16] at h <;> subst h <;> decide

theorem arityCode_eq_inline1 {a : ArityCode} (h : a.toUInt16.toNat = 1) : a = .inline1 :=
  (arityCode_of_toNat h).2.1 rfl

theorem arityCode_eq_inline2 {a : ArityCode} (h : a.toUInt16.toNat = 2) : a = .inline2 :=
  (arityCode_of_toNat h).2.2.1 rfl

theorem arityCode_eq_pooled {a : ArityCode} (h : a.toUInt16.toNat = 3) : a = .pooled :=
  (arityCode_of_toNat h).2.2.2.1 rfl

theorem arityCode_eq_symRef {a : ArityCode} (h : a.toUInt16.toNat = 5) : a = .symRef :=
  (arityCode_of_toNat h).2.2.2.2.2.1 rfl

theorem arityCode_eq_symApp {a : ArityCode} (h : a.toUInt16.toNat = 6) : a = .symApp :=
  (arityCode_of_toNat h).2.2.2.2.2.2 rfl

theorem arityCode_eq_inline1_of_shr16 {a : ArityCode} {w : BitVec 64}
    (har : (w >>> (16 : BitVec 64)).toNat = a.toUInt16.toNat)
    (hc : w >>> (16 : BitVec 64) = 1) : a = .inline1 :=
  arityCode_eq_inline1 (by rw [← har, hc]; rfl)

theorem arityCode_eq_inline2_of_shr16 {a : ArityCode} {w : BitVec 64}
    (har : (w >>> (16 : BitVec 64)).toNat = a.toUInt16.toNat)
    (hc : w >>> (16 : BitVec 64) = 2) : a = .inline2 :=
  arityCode_eq_inline2 (by rw [← har, hc]; rfl)

theorem arityCode_eq_pooled_of_shr16 {a : ArityCode} {w : BitVec 64}
    (har : (w >>> (16 : BitVec 64)).toNat = a.toUInt16.toNat)
    (hc : w >>> (16 : BitVec 64) = 3) : a = .pooled :=
  arityCode_eq_pooled (by rw [← har, hc]; rfl)

theorem arityCode_eq_symRef_of_shr16 {a : ArityCode} {w : BitVec 64}
    (har : (w >>> (16 : BitVec 64)).toNat = a.toUInt16.toNat)
    (hc : w >>> (16 : BitVec 64) = 5) : a = .symRef :=
  arityCode_eq_symRef (by rw [← har, hc]; rfl)

theorem arityCode_eq_symApp_of_shr16 {a : ArityCode} {w : BitVec 64}
    (har : (w >>> (16 : BitVec 64)).toNat = a.toUInt16.toNat)
    (hc : w >>> (16 : BitVec 64) = 6) : a = .symApp :=
  arityCode_eq_symApp (by rw [← har, hc]; rfl)

theorem sortKind_eq_bool {k : SortKind} (h : k.toUInt32.toNat = 0) : k = .bool :=
  (sortKind_of_toNat h).1 rfl

theorem sortKind_eq_int {k : SortKind} (h : k.toUInt32.toNat = 1) : k = .int :=
  (sortKind_of_toNat h).2.1 rfl

theorem sortKind_eq_bv {k : SortKind} (h : k.toUInt32.toNat = 3) : k = .bv :=
  (sortKind_of_toNat h).2.2.2.1 rfl

theorem sortKind_eq_dt {k : SortKind} (h : k.toUInt32.toNat = 9) : k = .dt :=
  (sortKind_of_toNat h).2.2.2.2 rfl

theorem symKind_of_toNat {k : SymKind} {n : Nat} (h : k.toUInt8.toNat = n) :
    (n = 1 ↔ k = .varSym) := by
  cases k <;> simp [SymKind.toUInt8] at h <;> subst h <;> decide

theorem ProbWireView.node_sortId {probBytes : List UInt8} {prob : SundanceProb}
    (hv : ProbWireView probBytes prob) (id : Nat) (hid : id < prob.nodes.size) :
    ∃ nd, prob.nodes[id]? = some nd ∧
      nd.sortId = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id + 12) := by
  obtain ⟨nd, hnd, _, _, _, _, hsid⟩ := hv.node_get id hid
  exact ⟨nd, hnd, hsid⟩

theorem ProbWireView.of_decode {probBytes : List UInt8} {prob : SundanceProb}
    (hprob : decodeProbBytes? probBytes = some prob) : ProbWireView probBytes prob := by
  have he := decodeProbBytes?_elim hprob
  have hpbLt : prob.hdr.probBytes.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hso := decodeSortRecs?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsy := decodeSymRecs?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hno := decodeNodeRecs?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpo := decodeU32Array?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hli := decodeU64Array?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have has := decodeU32Array?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdt := decodeU32Array?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hns : prob.sorts.size = prob.hdr.nSorts.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hny : prob.syms.size = prob.hdr.nSyms.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnn : prob.nodes.size = prob.hdr.nNodes.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp : prob.pool.size = prob.hdr.nPool.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnl : prob.lits.size = prob.hdr.nLit.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hna : prob.asserts.size = prob.hdr.nAsserts.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnd : prob.dtRaw.size = prob.hdr.nDt.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhdr : probHdrFromBs probBytes = prob.hdr := by
    obtain ⟨hdrWs, hhw, hhd⟩ := probHeader_ofWords?_of_bs probBytes he.2.2.2.1
    unfold decodeProbBytes? at hprob
    simp only [Option.bind_eq_bind, hhw, Option.bind_some, hhd] at hprob
    split at hprob; · cases hprob
    split at hprob; · cases hprob
    split at hprob; · cases hprob
    cases h1 : decodeSortRecs? probBytes _ _ <;> rw [h1] at hprob; · cases hprob
    simp only [Option.bind_some] at hprob
    cases h2 : decodeSymRecs? probBytes _ _ <;> rw [h2] at hprob; · cases hprob
    simp only [Option.bind_some] at hprob
    cases h3 : decodeNodeRecs? probBytes _ _ <;> rw [h3] at hprob; · cases hprob
    simp only [Option.bind_some] at hprob
    cases h4 : decodeU32Array? probBytes _ _ <;> rw [h4] at hprob; · cases hprob
    simp only [Option.bind_some] at hprob
    cases h5 : decodeU64Array? probBytes _ _ <;> rw [h5] at hprob; · cases hprob
    simp only [Option.bind_some] at hprob
    cases h6 : decodeU32Array? probBytes _ _ <;> rw [h6] at hprob; · cases hprob
    simp only [Option.bind_some] at hprob
    cases h7 : decodeU32Array? probBytes _ _ <;> rw [h7] at hprob; · cases hprob
    simp only [Option.bind_some] at hprob
    cases h8 : decodeU32Array? probBytes _ _ <;> rw [h8] at hprob; · cases hprob
    simp only [Option.bind_some] at hprob
    cases h9 : decodeDtTable? _ <;> rw [h9] at hprob; · cases hprob
    simp only [Option.bind_some, Option.some.injEq] at hprob
    subst hprob; rfl
  have hnnLt : prob.nodes.size < 2 ^ 32 := by
    rw [hnn]; exact UInt32.toNat_lt_size _
  refine ⟨hhdr, by omega, he.2.2.2.1, hnnLt,
    by rw [he.2.2.2.2.1, hns], by rw [he.2.2.2.2.2.1, hny],
    by rw [he.2.2.2.2.2.2.1, hnn], by rw [he.2.2.2.2.2.2.2.1, hnp],
    by rw [he.2.2.2.2.2.2.2.2.1, hnl], by rw [he.2.2.2.2.2.2.2.2.2.1, hna],
    by rw [he.2.2.2.2.2.2.2.2.2.2.2.1, hnd],
    by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun s hs => ?_, fun s hs => ?_, fun id hid => ?_,
    fun p hp => hpo.2.2 p (by omega), fun l hl => hli.2.2 l (by omega),
    fun a ha => has.2.2 a (by omega), fun d hd => hdt.2.2 d (by omega)⟩
  · obtain ⟨sr, h1, _, h2, h3, _⟩ := hso.2.2 s (by omega)
    exact ⟨sr, h1, h2, h3⟩
  · obtain ⟨sym, h1, _, h2, h3, h4, h5⟩ := hsy.2.2 s (by omega)
    exact ⟨sym, h1, h2, h3, h4, h5⟩
  · exact hno.2.2 id (by omega)

theorem CertWireView.of_decode {certBytes : List UInt8} {cert : SundanceCert}
    (hcert : decodeCertBytes? certBytes = some cert) : CertWireView certBytes cert := by
  have he := decodeCertBytes?_elim hcert
  have h64 : 64 ≤ certBytes.length := he.2.2.1
  have hhdr : certHdrFromBs certBytes = cert.hdr := by
    obtain ⟨hdrWs, hhw, hhd⟩ := certHeader_ofWords?_of_bs certBytes h64
    unfold decodeCertBytes? at hcert
    simp only [Option.bind_eq_bind, hhw, Option.bind_some, hhd] at hcert
    split at hcert; · cases hcert
    split at hcert; · cases hcert
    cases h1 : decodeSortRecs? certBytes _ _ <;> rw [h1] at hcert; · cases hcert
    simp only [Option.bind_some] at hcert
    cases h2 : decodeSymRecs? certBytes _ _ <;> rw [h2] at hcert; · cases hcert
    simp only [Option.bind_some] at hcert
    cases h3 : decodeNodeRecs? certBytes _ _ <;> rw [h3] at hcert; · cases hcert
    simp only [Option.bind_some] at hcert
    cases h4 : decodeU32Array? certBytes _ _ <;> rw [h4] at hcert; · cases hcert
    simp only [Option.bind_some] at hcert
    cases h5 : decodeU64Array? certBytes _ _ <;> rw [h5] at hcert; · cases hcert
    simp only [Option.bind_some] at hcert
    cases h6 : decodeU32Array? certBytes _ _ <;> rw [h6] at hcert; · cases hcert
    simp only [Option.bind_some] at hcert
    cases h7 : decodeSteps? _ _ <;> rw [h7] at hcert; · cases hcert
    simp only [Option.bind_some, Option.some.injEq] at hcert
    subst hcert; rfl
  have hlenEq : certBytes.length = cert.hdr.layout.totalBytes := he.2.1
  obtain ⟨_, _, _, _, _, _, hstepAux, hauxTot⟩ := certLayout_bounds cert.hdr
  have hlt32 : ∀ x : UInt32, x.toNat < 2 ^ 32 := UInt32.toNat_lt_size
  have hlen60 : certBytes.length < 2 ^ 60 := by
    have := hlt32 cert.hdr.nSortsX; have := hlt32 cert.hdr.nSymsX
    have := hlt32 cert.hdr.nNodesX; have := hlt32 cert.hdr.nPoolX
    have := hlt32 cert.hdr.nLitX; have := hlt32 cert.hdr.stepWords
    have := hlt32 cert.hdr.auxBytes
    rw [hlenEq]
    dsimp only [CertHeader.layout, certHeaderBytes, recordBytes]
    let x1 := Cpc.Wire.align8 (64 + cert.hdr.nSortsX.toNat * 16)
    let x2 := Cpc.Wire.align8 (x1 + cert.hdr.nSymsX.toNat * 16)
    let x3 := Cpc.Wire.align8 (x2 + cert.hdr.nNodesX.toNat * 16)
    let x4 := Cpc.Wire.align8 (x3 + cert.hdr.nPoolX.toNat * 4)
    let x5 := Cpc.Wire.align8 (x4 + cert.hdr.nLitX.toNat * 8)
    let x6 := Cpc.Wire.align8 (x5 + cert.hdr.stepWords.toNat * 4)
    have := Cpc.Wire.align8_lt (64 + cert.hdr.nSortsX.toNat * 16)
    have := Cpc.Wire.align8_lt (x1 + cert.hdr.nSymsX.toNat * 16)
    have := Cpc.Wire.align8_lt (x2 + cert.hdr.nNodesX.toNat * 16)
    have := Cpc.Wire.align8_lt (x3 + cert.hdr.nPoolX.toNat * 4)
    have := Cpc.Wire.align8_lt (x4 + cert.hdr.nLitX.toNat * 8)
    have := Cpc.Wire.align8_lt (x5 + cert.hdr.stepWords.toNat * 4)
    have := Cpc.Wire.align8_lt (x6 + cert.hdr.auxBytes.toNat)
    change Cpc.Wire.align8 (x6 + cert.hdr.auxBytes.toNat) < 2 ^ 60
    omega
  have hns : cert.steps.size = cert.hdr.nSteps.toNat ∧
      4 * cert.steps.size ≤ cert.hdr.stepWords.toNat := by
    obtain ⟨stepWs, hsw, hst⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hswSz := (decodeU32Array?_elim hsw).2.1
    have hgen : ∀ k pos acc r, decodeStepsAux stepWs k pos acc = some r →
        r.size = acc.length + k ∧ pos + 4 * k ≤ stepWs.size := by
      intro k; induction k with
      | zero =>
        intro _ _ _ hr; unfold decodeStepsAux at hr
        split at hr
        · cases hr; rename_i hEq; simp at hEq; exact ⟨by simp, by omega⟩
        · cases hr
      | succ k ih =>
        intro _ _ _ hr; unfold decodeStepsAux at hr
        split at hr
        · dsimp only at hr; split at hr
          · have ⟨h1, h2⟩ := ih _ _ _ hr
            exact ⟨by simp at h1; omega, by omega⟩
          · cases hr
        · cases hr
    have ⟨h1, h2⟩ := hgen cert.hdr.nSteps.toNat 0 [] cert.steps hst
    exact ⟨by simpa using h1, by rw [hswSz] at h2; simp at h1; omega⟩
  have hstLt : cert.steps.size < 2 ^ 30 := by
    have := hlt32 cert.hdr.stepWords; omega
  refine ⟨hhdr, hlen60, h64, ?_, ?_, ?_, by omega, by omega, by omega, hstLt⟩
  · have : (rd32Bs certBytes 28) = (certHdrFromBs certBytes).nSteps := rfl
    rw [this, hhdr, hns.1]
  · have : (rd32Bs certBytes 32) = (certHdrFromBs certBytes).stepWords := rfl
    rw [this, hhdr]
  · have : (rd32Bs certBytes 44) = (certHdrFromBs certBytes).auxBytes := rfl
    rw [this, hhdr]

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
