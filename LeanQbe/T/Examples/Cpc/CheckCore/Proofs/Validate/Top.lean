/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Framing
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.SortSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeOpsBvTable
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Steps
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Init.Omega

/-!
# Top-Level Validator Entry WP Proofs (`Cpc.Proofs.Validate.Top`)

Proves `<= std3` (`set_option framecalc.check true`, `0` `maxHeartbeats` bumps) WP soundness for
the 4 top-level validator functions of `cpcValidateMod`:
- `cpc_validate_prob` (#33)
- `cpc_validate_cert_core` (#34)
- `cpc_validate_cert` (#35)
- `cpc_validate_dag` (#42)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Offset & `DagView.Wf` Bridge Helpers -/

private theorem ld_ph_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (hs : (ph.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m)
    (ha : a.val = base + BitVec.ofNat 64 off := by rfl) (hb : off + 4 ≤ 64 := by decide) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ph.toBytes_length hb hs hk

private theorem ld_ch_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hs : (ch.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m)
    (ha : a.val = base + BitVec.ofNat 64 off := by rfl) (hb : off + 4 ≤ 64 := by decide) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ch.toBytes_length hb hs hk

private theorem r_eq_one_of_zero64_false {r : BitVec 64}
    (hr01 : r = 0#64 ∨ r = 1#64)
    (hf : (Arg.var (t := .bool) ((r == 0#64 : Bool), ()).fst).val = false) : r = 1#64 := by
  rcases hr01 with rfl | rfl
  · dsimp only [Arg.val] at hf; simp at hf
  · rfl

private theorem bv64_table_offs (nS nSy nN : BitVec 32) :
    let sortE : BitVec 64 := 64#64
    let symE : BitVec 64 := sortE + (BitVec.setWidth 64 nS <<< (4 : Nat))
    let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 nSy <<< (4 : Nat))
    let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 nN <<< (4 : Nat))
    symE = BitVec.ofNat 64 (64 + 16 * nS.toNat) ∧
    nodeE = BitVec.ofNat 64 (64 + 16 * (nS.toNat + nSy.toNat)) ∧
    poolE = BitVec.ofNat 64 (64 + 16 * (nS.toNat + nSy.toNat + nN.toNat)) := by
  dsimp only
  have hS : nS.toNat < 2 ^ 32 := nS.isLt
  have hSy : nSy.toNat < 2 ^ 32 := nSy.isLt
  have hN : nN.toNat < 2 ^ 32 := nN.isLt
  have hsh (x : BitVec 32) :
      BitVec.setWidth 64 x <<< (4 : Nat) = BitVec.ofNat 64 (16 * x.toNat) := by
    rw [← show BitVec.setWidth 64 x <<< 4#64 = BitVec.setWidth 64 x <<< (4 : Nat) from
      BitVec.shiftLeft_eq']
    exact bv32_sw64_shl4_eq x
  rw [hsh nS, hsh nSy, hsh nN]
  have h1 : 64#64 + BitVec.ofNat 64 (16 * nS.toNat) = BitVec.ofNat 64 (64 + 16 * nS.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl,
      bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have h2 : BitVec.ofNat 64 (64 + 16 * nS.toNat) + BitVec.ofNat 64 (16 * nSy.toNat) =
      BitVec.ofNat 64 (64 + 16 * (nS.toNat + nSy.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h3 :
      BitVec.ofNat 64 (64 + 16 * (nS.toNat + nSy.toNat)) + BitVec.ofNat 64 (16 * nN.toNat) =
        BitVec.ofNat 64 (64 + 16 * (nS.toNat + nSy.toNat + nN.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [h1]
  refine ⟨rfl, h2, ?_⟩
  rw [h2, h3]

private theorem prob_all_offs_bv {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := probHdrAt in0
    let lay := ph.toWire.layout
    let symE : BitVec 64 := 64#64 + (BitVec.setWidth 64 ph.n_sorts <<< (4 : Nat))
    let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 ph.n_syms <<< (4 : Nat))
    let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 ph.n_nodes <<< (4 : Nat))
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ph.n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    let assertE : BitVec 64 := litE + (BitVec.setWidth 64 ph.n_lit <<< (3 : Nat))
    let lemmaE : BitVec 64 :=
      ((assertE + (BitVec.setWidth 64 ph.n_asserts <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    64#64 = BitVec.ofNat 64 lay.sortOff ∧
    symE = BitVec.ofNat 64 lay.symOff ∧
    poolE = BitVec.ofNat 64 lay.poolOff ∧
    assertE = BitVec.ofNat 64 lay.assertOff ∧
    lemmaE = BitVec.ofNat 64 lay.lemmaOff := by
  dsimp only
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  rcases hpb with ⟨hsort, hsym, _, hpool, _, _, hlit, hass, _, _, hlem, _, _, _, _⟩
  rcases bv64_table_offs (probHdrAt in0).n_sorts (probHdrAt in0).n_syms (probHdrAt in0).n_nodes with
    ⟨hsymB, _, hpoolB⟩
  have hnS : (probHdrAt in0).toWire.nSorts.toNat = (probHdrAt in0).n_sorts.toNat := rfl
  have hnSy : (probHdrAt in0).toWire.nSyms.toNat = (probHdrAt in0).n_syms.toNat := rfl
  have hnN : (probHdrAt in0).toWire.nNodes.toNat = (probHdrAt in0).n_nodes.toNat := rfl
  have hnP : (probHdrAt in0).toWire.nPool.toNat = (probHdrAt in0).n_pool.toNat := rfl
  have hnL : (probHdrAt in0).toWire.nLit.toNat = (probHdrAt in0).n_lit.toNat := rfl
  have hnA : (probHdrAt in0).toWire.nAsserts.toNat = (probHdrAt in0).n_asserts.toNat := rfl
  have hpBnd : (probHdrAt in0).toWire.layout.poolOff < 2 ^ 38 := by
    have := (probHdrAt in0).n_sorts.isLt; have := (probHdrAt in0).n_syms.isLt
    have := (probHdrAt in0).n_nodes.isLt; omega
  have hlitB : (((BitVec.ofNat 64 (probHdrAt in0).toWire.layout.poolOff +
      (BitVec.setWidth 64 (probHdrAt in0).n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff := by
    have h1 := bv64_align8_add_shl2 (off := (probHdrAt in0).toWire.layout.poolOff)
      (n := (probHdrAt in0).n_pool) (by omega)
    rwa [← hnP, ← hlit] at h1
  have hlBnd : (probHdrAt in0).toWire.layout.litOff < 2 ^ 39 := by
    have := (probHdrAt in0).n_pool.isLt; rw [hlit]; unfold Wire.align8; omega
  have haBnd : (probHdrAt in0).toWire.layout.assertOff < 2 ^ 39 + 2 ^ 36 := by
    have := (probHdrAt in0).n_lit.isLt; omega
  have hassB : BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff +
      (BitVec.setWidth 64 (probHdrAt in0).n_lit <<< (3 : Nat)) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.assertOff := by
    change BitVec.ofNat 64 _ + (BitVec.setWidth 64 (probHdrAt in0).n_lit <<< 3#64) = _
    have := (probHdrAt in0).n_lit.isLt
    rw [bv32_sw64_shl3_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
      hass, bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hnL]
  have hlemB : (((BitVec.ofNat 64 (probHdrAt in0).toWire.layout.assertOff +
      (BitVec.setWidth 64 (probHdrAt in0).n_asserts <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.lemmaOff := by
    have h1 := bv64_align8_add_shl2 (off := (probHdrAt in0).toWire.layout.assertOff)
      (n := (probHdrAt in0).n_asserts) (by omega)
    rwa [← hnA, ← hlem] at h1
  have hsymEq : 64 + 16 * (probHdrAt in0).n_sorts.toNat =
      (probHdrAt in0).toWire.layout.symOff := by omega
  have hpoolEq : 64 + 16 * ((probHdrAt in0).n_sorts.toNat + (probHdrAt in0).n_syms.toNat +
      (probHdrAt in0).n_nodes.toNat) = (probHdrAt in0).toWire.layout.poolOff := by omega
  rw [hpoolB, hsymB, hsymEq, hpoolEq, hlitB, hassB, hlemB, hsort]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem dagView_wf_of_tables_and_steps {p : Prob} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hvt : ({ prob := p, cert := c } : DagView).validateTables? =
      some (allSorts, allSyms, allNodes))
    (hsteps : validateCertStepsLoop p c allNodes 0 #[] [] c.steps.toList = true) :
    ({ prob := p, cert := c } : DagView).Wf := by
  unfold DagView.Wf DagWf checkDagWf
  unfold DagView.validateTables? at hvt
  dsimp only [Option.bind, Bind.bind] at hvt ⊢
  cases hcf : c.wellFramedB
  · simp [hcf] at hvt
  · rw [hcf] at hvt
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvt ⊢
    cases hvp : validateProbTables? p with
    | none => simp [hvp] at hvt
    | some pT =>
      rcases pT with ⟨pS, pSy, pN⟩
      rw [hvp] at hvt; dsimp only at hvt
      cases hs : resolveSortTable? c.sortsX.toList pS with
      | none => simp [hs] at hvt
      | some aS =>
        rw [hs] at hvt; dsimp only at hvt
        cases hsy : resolveSymTable? c.poolX aS c.symsX.toList pSy with
        | none => simp [hsy] at hvt
        | some aSy =>
          rw [hsy] at hvt; dsimp only at hvt
          cases hn : validateNodeTable? c.poolX c.litsX aS aSy c.nodesX.toList pN with
          | none => simp [hn] at hvt
          | some aN =>
            rw [hn] at hvt; dsimp only at hvt
            rcases Prod.mk.inj (Option.some.inj hvt) with ⟨rfl, hrest⟩
            rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
            simpa [hs, hsy, hn] using hsteps

/-! ## 2. `cpc_validate_prob` (#33) & `cpc_validate_cert_core` (#34) WP Proofs -/

public theorem cpc_validate_prob_wp (Γ : Env)
    (hHdr : Γ.Has "cpc_prob_hdr_ok" cpcProbHdrOkSpec)
    (hSort : Γ.Has "cpc_check_sort_table" cpcCheckSortTableSpec)
    (hSym : Γ.Has "cpc_check_sym_table" cpcCheckSymTableSpec)
    (hNode : Γ.Has "cpc_check_node_table" cpcCheckNodeTableSpec)
    (hBool : Γ.Has "cpc_check_bool_ids" cpcCheckBoolIdsSpec) :
    ∀ xs m Q X, cpcValidateProbSpec xs m Q X →
      Func.wp Γ cpc_validate_prob_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, ⟨⟩⟩ m Q X ⟨in0, R, hin0Len, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  unfold Func.wp cpc_validate_prob_body
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hHdr
  refine ⟨in0, R, hin0Len, hm, fun rH hrH01 hrHOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrH1 => ?_)
  rcases hrHOk (r_eq_one_of_zero64_false hrH01 hrH1) with ⟨hin0Fit, hpf, hdt0⟩
  clear hrH01 hrHOk hrH1
  have hmPh := bytes_focus_probHdr hpf.1 (by omega) hm
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  rcases prob_all_offs_bv hpf with ⟨hsortB, hsymB, hpoolB, hassB, hlemB⟩
  have hdagF : RawDagFramed false in0Ptr in0 in0Ptr [] :=
    ⟨hpf, hin0Fit, by simp only [Bool.false_eq_true, ↓reduceIte]; trivial⟩
  have hpfCopy := hpf
  unfold RawProbFramed at hpfCopy
  generalize hphEq : probHdrAt in0 = ph at hmPh hpb hsortB hsymB hpoolB hassB hlemB hpfCopy
  rcases hpb with ⟨hsort, hsym, hnode, hpool, hpool4, _, hlit, hass, hass4, _,
    hlem, hlem4, _, _, htotLe⟩
  rcases hpfCopy with ⟨_, _, _, hnSMax, hnSyMax, hnNMax, htotEqPb, _, _, _, _⟩
  have hpbW32 : ph.toWire.probBytes.toNat < 2 ^ 32 := ph.toWire.probBytes.toBitVec.isLt
  have hnSEq : ph.n_sorts.toNat = ph.toWire.nSorts.toNat := rfl
  have hnSyEq : ph.n_syms.toNat = ph.toWire.nSyms.toNat := rfl
  have hnNEq : ph.n_nodes.toNat = ph.toWire.nNodes.toNat := rfl
  have hnPEq : ph.n_pool.toNat = ph.toWire.nPool.toNat := rfl
  have hnAEq : ph.n_asserts.toNat = ph.toWire.nAsserts.toNat := rfl
  have hnLEq : ph.n_lemmas.toNat = ph.toWire.nLemmas.toNat := rfl
  -- 1. `cpc_check_sort_table`
  repeat (
    (try c0_hstraight)
    (first
      | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
      | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_))
  try c0_hstraight; dsimp only [Val, i64, i32]
  (try simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl])
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSort
  refine ⟨in0Ptr, in0, ph.toWire.layout.sortOff, R, by rw [hsortB], hin0Fit,
    by change 0 + ph.n_sorts.toNat < _; rw [Nat.zero_add, hnSEq]; exact hnSMax,
    by omega, hm, fun rS hrS01 hrSOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrS1 => ?_)
  have hSortOk : RawSortTableOk in0 (probHdrAt in0).toWire.layout.sortOff
      (probHdrAt in0).toWire.nSorts.toNat 0 := by
    rw [hphEq, ← hnSEq]; exact hrSOk (r_eq_one_of_zero64_false hrS01 hrS1)
  clear hrS01 hrSOk hrS1
  -- 2. `cpc_check_sym_table`
  repeat (
    (try c0_hstraight)
    (first
      | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
      | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_))
  try c0_hstraight; dsimp only [Val, i64, i32]
  (try simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl])
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSym
  refine ⟨in0Ptr, in0, ph.toWire.layout.symOff, ph.toWire.layout.poolOff / 4, R,
    by rw [hsymB], by rw [hpoolB]; congr 1; congr 1; omega, hin0Fit,
    by change 0 + ph.n_syms.toNat < _; rw [Nat.zero_add, hnSyEq]; exact hnSyMax,
    by omega, by omega, hm,
    fun rSy hrSy01 hrSyOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrSy1 => ?_)
  have hSymOk : RawSymTableOk in0 (probHdrAt in0).toWire.layout.symOff
      (probHdrAt in0).toWire.nSyms.toNat 0 (probHdrAt in0).toWire.nSorts.toNat
      ((probHdrAt in0).toWire.layout.poolOff / 4) (probHdrAt in0).toWire.nPool.toNat := by
    rw [hphEq, ← hnSyEq, ← hnSEq, ← hnPEq]
    exact hrSyOk (r_eq_one_of_zero64_false hrSy01 hrSy1)
  clear hrSy01 hrSyOk hrSy1
  -- 3. `cpc_check_node_table`
  repeat (
    (try c0_hstraight)
    (first
      | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
      | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_))
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNode
  refine ⟨in0, [], R, hdagF, hSortOk, hSymOk, by simp [hphEq, hnNEq], hm,
    fun rN hrN01 hrNOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrN1 => ?_)
  have hNodeOk : RawNodePrefixOk false in0 [] (probHdrAt in0).toWire.nNodes.toNat := by
    rw [hphEq, ← hnNEq]; simpa using hrNOk (r_eq_one_of_zero64_false hrN01 hrN1)
  clear hrN01 hrNOk hrN1
  have hNodeSorts : ∀ i < (probHdrAt in0).toWire.nNodes.toNat,
      (rawNodeRec in0 [] i).sort_id.toNat < (probHdrAt in0).toWire.nSorts.toNat := by
    intro i hi; have h1 := hNodeOk i hi; simpa [RawNodePrefixOk, rawSortBound] using h1.1
  -- 4. `cpc_check_bool_ids` on `asserts`
  repeat (
    (try c0_hstraight)
    (first
      | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
      | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_))
  try c0_hstraight; dsimp only [Val, i64, i32]
  (try simp only [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl])
  (try simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl])
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBool
  have hnAMax : ph.n_asserts.toNat < noneId.toNat := by
    simpa [noneId] using show ph.n_asserts.toNat < 4294967295 by omega
  refine ⟨in0, ph.toWire.layout.assertOff / 4, R, hdagF, hNodeSorts,
    by rw [hphEq, hnNEq], by rw [hassB]; congr 1; congr 1; omega,
    hnAMax, by omega, hm, fun rA hrA01 hrAOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrA1 => ?_)
  have hAssOk : RawBoolIdsOk in0 ((probHdrAt in0).toWire.layout.assertOff / 4)
      (probHdrAt in0).toWire.nAsserts.toNat (probHdrAt in0).toWire.nNodes.toNat := by
    rw [hphEq, ← hnAEq, ← hnNEq]; exact hrAOk (r_eq_one_of_zero64_false hrA01 hrA1)
  clear hrA01 hrAOk hrA1
  -- 5. `cpc_check_bool_ids` on `lemmas`
  repeat (
    (try c0_hstraight)
    (first
      | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
      | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_))
  try c0_hstraight; dsimp only [Val, i64, i32]
  (try simp only [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl])
  (try simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl])
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBool
  have hnLMax : ph.n_lemmas.toNat < noneId.toNat := by
    simpa [noneId] using show ph.n_lemmas.toNat < 4294967295 by omega
  refine ⟨in0, ph.toWire.layout.lemmaOff / 4, R, hdagF, hNodeSorts,
    by rw [hphEq, hnNEq], by rw [hlemB]; congr 1; congr 1; omega,
    hnLMax, by omega, hm, fun rL hrL01 hrLOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrL1 => ?_)
  have hLemOk : RawBoolIdsOk in0 ((probHdrAt in0).toWire.layout.lemmaOff / 4)
      (probHdrAt in0).toWire.nLemmas.toNat (probHdrAt in0).toWire.nNodes.toNat := by
    rw [hphEq, ← hnLEq, ← hnNEq]; exact hrLOk (r_eq_one_of_zero64_false hrL01 hrL1)
  c0_hfast_nogrp_nobound
  have hvProb : RawProbValid in0 := ⟨hpf, hSortOk, hSymOk, hNodeOk, hAssOk, hLemOk, hdt0⟩
  exact hQ 1#64 m (Or.inr rfl) hm (fun _ => ⟨hin0Fit, hvProb, probValid_bridge hvProb⟩)

public theorem cpc_validate_cert_core_wp (Γ : Env)
    (hHdr : Γ.Has "cpc_cert_hdr_ok" cpcCertHdrOkSpec)
    (hSort : Γ.Has "cpc_check_sort_table" cpcCheckSortTableSpec)
    (hSym : Γ.Has "cpc_check_sym_table" cpcCheckSymTableSpec)
    (hNode : Γ.Has "cpc_check_node_table" cpcCheckNodeTableSpec) :
    ∀ xs m Q X, cpcValidateCertCoreSpec xs m Q X →
      Func.wp Γ cpc_validate_cert_core_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, _, hcertLen, hin0Fit, hvProb, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hmCertFront : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := sep_cast hm (by ac_rfl)
  unfold Func.wp cpc_validate_cert_core_body
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hHdr
  refine ⟨cert, _, hcertLen, hmCertFront, fun rH hrH01 hrHOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrH1 => ?_)
  rcases hrHOk (r_eq_one_of_zero64_false hrH01 hrH1) with ⟨hcertFit, hcf⟩
  clear hrH01 hrHOk hrH1
  rcases hvProb with ⟨hpf, hPSort, hPSym, hPNode, hPAss, hPLem, hdt0⟩
  have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ (bytes certPtr cert ⋆ R))) m :=
    bytes_focus_probHdr hpf.1 (by omega) (sep_cast hm (by ac_rfl))
  have hmCh : (bytes certPtr (certHdrAt cert).toBytes ⋆
      (bytes (certPtr + 64#64) (cert.drop 64) ⋆ (bytes in0Ptr in0 ⋆ R))) m :=
    bytes_focus_certHdr hcf.1 (by omega) hmCertFront
  have hcb := certLayout_bounds hcf; dsimp only at hcb
  generalize hphEq : probHdrAt in0 = ph at hmPh
  generalize hchEq : certHdrAt cert = ch at hmCh hcb
  rcases hcb with ⟨hsortX, hsymX, hnodeX, hpoolX, hpoolX4, hpoolXLe, hlitX, hstepX, _,
    hstepXLe, _, hauxX, hauxLe, htotC⟩
  have hcNS : ch.n_sorts_x.toNat = ch.toWire.nSortsX.toNat := rfl
  have hcNSy : ch.n_syms_x.toNat = ch.toWire.nSymsX.toNat := rfl
  have hcNN : ch.n_nodes_x.toNat = ch.toWire.nNodesX.toNat := rfl
  have hcNP : ch.n_pool_x.toNat = ch.toWire.nPoolX.toNat := rfl
  have hpNS : ph.n_sorts.toNat = (probHdrAt in0).toWire.nSorts.toNat := by rw [hphEq]; rfl
  have hpNSy : ph.n_syms.toNat = (probHdrAt in0).toWire.nSyms.toNat := by rw [hphEq]; rfl
  have hpNN : ph.n_nodes.toNat = (probHdrAt in0).toWire.nNodes.toNat := by rw [hphEq]; rfl
  -- 3 total-count `< CPC_NONE_ID` checks
  try c0_hstraight
  refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_; try c0_hstraight
  refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun htotSB => ?_)
  try c0_hstraight
  refine ld_ph_off 12 hmPh ph.slice_n_syms ?_; try c0_hstraight
  refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun htotSyB => ?_)
  try c0_hstraight
  refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_; try c0_hstraight
  refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun htotNB => ?_)
  have hsumLt {a b : BitVec 32}
      (hf : (Arg.var (t := .bool)
        ((BitVec.ule 0xFFFFFFFF#64 (BitVec.setWidth 64 a + BitVec.setWidth 64 b) : Bool),
          ()).fst).val = false) :
      a.toNat + b.toNat < noneId.toNat := by
    dsimp only [Arg.val] at hf
    have ha := a.isLt; have hb := b.isLt
    have hadd : (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
      rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
        bv32_setWidth64_toNat, bv32_setWidth64_toNat]
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le, hadd] at hf
    simpa [noneId] using hf
  have htotSBnd : (probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat <
      noneId.toNat := by rw [hchEq, ← hpNS, ← hcNS]; exact hsumLt htotSB
  have htotSyBnd : (probHdrAt in0).toWire.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat <
      noneId.toNat := by rw [hchEq, ← hpNSy, ← hcNSy]; exact hsumLt htotSyB
  have htotNBnd : (probHdrAt in0).toWire.nNodes.toNat + (certHdrAt cert).toWire.nNodesX.toNat <
      noneId.toNat := by rw [hchEq, ← hpNN, ← hcNN]; exact hsumLt htotNB
  clear htotSB htotSyB htotNB
  have hdagT : RawDagFramed true in0Ptr in0 certPtr cert :=
    ⟨hpf, hin0Fit, by simp only [↓reduceIte]; exact ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩⟩
  rcases bv64_table_offs ch.n_sorts_x ch.n_syms_x ch.n_nodes_x with ⟨hsymXB, _, hpoolXB⟩
  have hsymXPtr : (certPtr + 64#64) + (BitVec.setWidth 64 ch.n_sorts_x <<< (4 : Nat)) =
      certPtr + BitVec.ofNat 64 ch.toWire.layout.symXOff := by
    rw [BitVec.add_assoc, hsymXB]; congr 1; congr 1; omega
  have hpoolXPtr : ((certPtr + 64#64) + (BitVec.setWidth 64 ch.n_sorts_x <<< (4 : Nat)) +
      (BitVec.setWidth 64 ch.n_syms_x <<< (4 : Nat))) +
      (BitVec.setWidth 64 ch.n_nodes_x <<< (4 : Nat)) =
      certPtr + BitVec.ofNat 64 ch.toWire.layout.poolXOff := by
    rw [BitVec.add_assoc certPtr, BitVec.add_assoc certPtr, BitVec.add_assoc certPtr, hpoolXB]
    congr 1; congr 1; omega
  -- 1. `cpc_check_sort_table(sort_x_base, ch->n_sorts_x, ph->n_sorts)`
  repeat (
    (try c0_hstraight)
    (first
      | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
      | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_
      | refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_
      | refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_
      | refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_
      | refine ld_ch_off 20 hmCh ch.slice_n_pool_x ?_))
  try c0_hstraight; (try dsimp only [Val, i64, i32])
  (try simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl])
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSort
  refine ⟨certPtr, cert, ch.toWire.layout.sortXOff, _, by rw [hsortX], hcertFit,
    by rw [hpNS, hcNS, ← hchEq]; exact htotSBnd, by omega, hmCertFront,
    fun rS hrS01 hrSOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrS1 => ?_)
  have hSortXOk : RawSortTableOk cert (certHdrAt cert).toWire.layout.sortXOff
      (certHdrAt cert).toWire.nSortsX.toNat (probHdrAt in0).toWire.nSorts.toNat := by
    rw [hchEq, ← hcNS, ← hpNS]; exact hrSOk (r_eq_one_of_zero64_false hrS01 hrS1)
  clear hrS01 hrSOk hrS1
  -- 2. `cpc_check_sym_table`
  repeat (
    (try c0_hstraight)
    (first
      | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
      | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_
      | refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_
      | refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_
      | refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_
      | refine ld_ch_off 20 hmCh ch.slice_n_pool_x ?_))
  try c0_hstraight; (try dsimp only [Val, i64, i32])
  (try simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl])
  have htotSNat : (ph.n_sorts + ch.n_sorts_x).toNat =
      (probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat := by
    have hlt32 : ph.n_sorts.toNat + ch.n_sorts_x.toNat < 2 ^ 32 := by
      have h1 := htotSBnd; rw [← hpNS, hchEq, ← hcNS] at h1
      exact Nat.lt_trans h1 (by decide)
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt32, hpNS, hcNS, hchEq]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSym
  refine ⟨certPtr, cert, ch.toWire.layout.symXOff, ch.toWire.layout.poolXOff / 4, _,
    hsymXPtr, by rw [hpoolXPtr]; congr 1; congr 1; omega, hcertFit,
    by rw [hpNSy, hcNSy, ← hchEq]; exact htotSyBnd, by omega, by omega,
    hmCertFront, fun rSy hrSy01 hrSyOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrSy1 => ?_)
  have hSymXOk : RawSymTableOk cert (certHdrAt cert).toWire.layout.symXOff
      (certHdrAt cert).toWire.nSymsX.toNat (probHdrAt in0).toWire.nSyms.toNat
      ((probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat)
      ((certHdrAt cert).toWire.layout.poolXOff / 4) (certHdrAt cert).toWire.nPoolX.toNat := by
    have h1 := hrSyOk (r_eq_one_of_zero64_false hrSy01 hrSy1)
    rw [htotSNat, hpNSy, hcNSy, hcNP, ← hchEq] at h1
    exact h1
  clear hrSy01 hrSyOk hrSy1
  -- 3. `cpc_check_node_table(in0_ptr, cert_ptr, 1u, ch->n_nodes_x)`
  repeat (
    (try c0_hstraight)
    (first
      | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
      | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_
      | refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_
      | refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_
      | refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_
      | refine ld_ch_off 20 hmCh ch.slice_n_pool_x ?_))
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNode
  refine ⟨in0, cert, R, hdagT, hPSort, hPSym,
    ⟨by rw [hchEq]; exact hcNN, hPNode, hSortXOk, hSymXOk⟩, hm,
    fun rN hrN01 hrNOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrN1 => ?_)
  have hNodeXOk : RawNodePrefixOk true in0 cert (certHdrAt cert).toWire.nNodesX.toNat := by
    rw [hchEq, ← hcNN]; simpa using hrNOk (r_eq_one_of_zero64_false hrN01 hrN1)
  c0_hfast_nogrp_nobound
  have hvCert : RawCertTablesValid in0 cert :=
    ⟨⟨hpf, hPSort, hPSym, hPNode, hPAss, hPLem, hdt0⟩, hcf, htotSBnd, htotSyBnd, htotNBnd,
     hSortXOk, hSymXOk, hNodeXOk⟩
  rcases certTablesValid_bridge hvCert with
    ⟨p, rom, c, aS, aSy, aN, hsp, hdc, hpwf, hvt, hsb, hqf, _, _⟩
  exact hQ 1#64 m (Or.inr rfl) hm
    (fun _ => ⟨hcertFit, hvCert, p, rom, c, aS, aSy, aN, hsp, hdc, hpwf, hvt, hsb, hqf⟩)

/-! ## 3. `cpc_validate_cert` (#35) & `cpc_validate_dag` (#42) WP Proofs -/

public theorem cpc_validate_cert_wp (Γ : Env)
    (hProb : Γ.Has "cpc_validate_prob" cpcValidateProbSpec)
    (hCore : Γ.Has "cpc_validate_cert_core" cpcValidateCertCoreSpec) :
    ∀ xs m Q X, cpcValidateCertSpec xs m Q X →
      Func.wp Γ cpc_validate_cert_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hin0Len, hcertLen, hm, hQ⟩
  unfold Func.wp cpc_validate_cert_body
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hProb
  refine ⟨in0, bytes certPtr cert ⋆ R, hin0Len, sep_cast hm (by ac_rfl),
    fun rP m1 hrP01 hm1 hrPOk => ?_⟩; c0_hstraight
  have hm1' : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m1 := sep_cast hm1 (by ac_rfl)
  refine wp_jnz_split'
    (fun _ => by
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m1 (Or.inl rfl) hm1' (fun h => absurd h (by decide)))
    (fun hrP1 => ?_)
  rcases hrPOk (r_eq_one_of_zero64_false hrP01 hrP1) with ⟨hin0Fit, hvProb, _⟩
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCore
  refine ⟨in0, cert, R, hin0Len, hcertLen, hin0Fit, hvProb, hm1',
    fun rC m2 hrC01 hm2 hrCOk => ?_⟩
  c0_hfast_nogrp_nobound
  refine hQ rC m2 hrC01 hm2 fun h1 => ?_
  rcases hrCOk h1 with ⟨_, _, p, rom, c, _, _, _, hsp, hdc, hpwf, hvt, hsb, hqf⟩
  exact ⟨p, rom, c, hsp, hdc, hpwf, by rw [hvt]; rfl, hsb, hqf⟩

public theorem cpc_validate_dag_wp (Γ : Env)
    (hProb : Γ.Has "cpc_validate_prob" cpcValidateProbSpec)
    (hCore : Γ.Has "cpc_validate_cert_core" cpcValidateCertCoreSpec)
    (hCarve : Γ.Has "cpc_carve_work" cpcCarveWorkSpec)
    (hSteps : Γ.Has "cpc_validate_steps" cpcValidateStepsSpec) :
    ∀ xs m Q X, cpcValidateDagSpec xs m Q X →
      Func.wp Γ cpc_validate_dag_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hin0Len, hcertLen, hm, hQ⟩
  unfold Func.wp cpc_validate_dag_body
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hProb
  refine ⟨in0, bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R, hin0Len,
    sep_cast hm (by ac_rfl), fun rP m1 hrP01 hm1 hrPOk => ?_⟩; c0_hstraight
  have hm1' : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R) m1 :=
    sep_cast hm1 (by ac_rfl)
  refine wp_jnz_split'
    (fun _ => by
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m1 (Or.inl rfl) (fun _ => hm1') (fun h => absurd h (by decide)))
    (fun hrP1 => ?_)
  rcases hrPOk (r_eq_one_of_zero64_false hrP01 hrP1) with ⟨hin0Fit, hvProb, _⟩
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCore
  refine ⟨in0, cert, region workPtr workLen.toNat ⋆ R, hin0Len, hcertLen, hin0Fit, hvProb,
    sep_cast hm1' (by ac_rfl), fun rC m2 hrC01 hm2 hrCOk => ?_⟩; c0_hstraight
  have hm2' : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R) m2 :=
    sep_cast hm2 (by ac_rfl)
  refine wp_jnz_split'
    (fun _ => by
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m2 (Or.inl rfl) (fun _ => hm2') (fun h => absurd h (by decide)))
    (fun hrC1 => ?_)
  rcases hrCOk (r_eq_one_of_zero64_false hrC01 hrC1) with
    ⟨hcertFit, hvCert, p, rom, c, aS, aSy, aN, hsp, hdc, hpwf, hvt, hsb, hqf⟩
  have hdagT : RawDagFramed true in0Ptr in0 certPtr cert :=
    ⟨hvCert.1.1, hin0Fit, by simp only [↓reduceIte]; exact
      ⟨hvCert.2.1, hcertFit, hvCert.2.2.1, hvCert.2.2.2.1, hvCert.2.2.2.2.1⟩⟩
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCarve
  refine ⟨in0, cert, p, rom, c, R, hin0Len, hcertLen, hdagT, hsp, hdc, hm2',
    fun rW m3 hrW01 hW0 hW1 => ?_⟩; c0_hstraight
  refine wp_jnz_split'
    (fun hzB => by
      have hz : rW = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hzB; exact hzB)
      rw [hW0 hz]; c0_hfast_nogrp_nobound
      exact hQ 0#64 m2 (Or.inl rfl) (fun _ => hm2') (fun h => absurd h (by decide)))
    (fun hnzB => ?_)
  have hmReady3 := hW1 (r_eq_one_of_zero64_false hrW01 hnzB)
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSteps
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    aS, aSy, aN, R, hdagT, hvCert, hsp, hdc, hvt, hmReady3,
    fun rS m4 hrS01 hS0 hS1 => ?_⟩; c0_hstraight
  refine wp_jnz_split'
    (fun hzB => by
      have hz : rS = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hzB; exact hzB)
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m4 (Or.inl rfl) (fun _ => hS0 hz) (fun h => absurd h (by decide)))
    (fun hnzB => ?_)
  rcases hS1 (r_eq_one_of_zero64_false hrS01 hnzB) with ⟨hstepsOk, hmReady4⟩
  c0_hfast_nogrp_nobound
  have hdwf := dagView_wf_of_tables_and_steps hvt hstepsOk
  exact hQ 1#64 m4 (Or.inr rfl) (fun h => absurd h (by decide))
    (fun _ => ⟨p, rom, c, hsp, hdc, hpwf, hdwf, ⟨hdwf, hsb⟩, hqf, ⟨hdagT, hvCert⟩, hmReady4⟩)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
